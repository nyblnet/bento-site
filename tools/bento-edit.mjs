#!/usr/bin/env node
// bento-edit v1.3.2: edit a saved bento/slides file outside Bento (MIT; source: scripts/bento-edit.ts)

// scripts/bento-edit.ts
import { readFileSync, realpathSync, writeFileSync } from "node:fs";
import { pathToFileURL } from "node:url";
import { randomBytes } from "node:crypto";

// kernel/src/net.ts
var HOST_NET = "__bentoHostNet";
var LOOPBACK = /^(?:127\.\d{1,3}\.\d{1,3}\.\d{1,3}|localhost|\[::1\])$/;
function readHostRelay() {
  try {
    const d = Object.getOwnPropertyDescriptor(globalThis, HOST_NET);
    if (!d || !("value" in d) || d.writable || d.configurable) return null;
    const v = d.value;
    if (!v || typeof v !== "object" || !Object.isFrozen(v)) return null;
    const proto = Object.getPrototypeOf(v);
    if (proto !== Object.prototype && proto !== null) return null;
    const keys = Reflect.ownKeys(v);
    if (keys.length !== 2 || !keys.includes("v") || !keys.includes("relay")) return null;
    const vd = Object.getOwnPropertyDescriptor(v, "v");
    const rd = Object.getOwnPropertyDescriptor(v, "relay");
    if (!vd || !("value" in vd) || vd.value !== 1 || !rd || !("value" in rd)) return null;
    const r = rd.value;
    if (typeof r !== "string") return null;
    const u = new URL(r);
    if (u.protocol !== "wss:" && !(u.protocol === "ws:" && LOOPBACK.test(u.hostname))) return null;
    if (u.username || u.password || `${u.protocol}//${u.host}` !== r) return null;
    if (!/^[a-z0-9.\-[\]:]+$/.test(u.host)) return null;
    return r;
  } catch {
    return null;
  }
}
var declaredRelay = readHostRelay();

// kernel/src/save.ts
var DATA_BLOCK_ID = "bento-doc";
var SCRIPT_CLOSE = "</script>";
var DOC_BLOCK_ID_ATTR = ` id="${DATA_BLOCK_ID}"`;
function embeddedDocBlock(html) {
  const at = html.indexOf(DOC_BLOCK_ID_ATTR);
  if (at < 0) return null;
  const start = html.indexOf(">", at + DOC_BLOCK_ID_ATTR.length);
  if (start < 0) return null;
  const end = html.indexOf(SCRIPT_CLOSE, start + 1);
  if (end < 0) return null;
  return html.slice(start + 1, end).replace(/\r\n/g, "\n").trim();
}
var PREVIEW_ATTR = "data-bento-preview";
var PREVIEW_REMOVER = `(function(){var a=document.querySelectorAll('[${PREVIEW_ATTR}]');for(var i=a.length;i--;){var n=a[i];if(n.parentNode)n.parentNode.removeChild(n)}})()`;
function docText(doc) {
  const { assets, ...rest } = doc;
  const head = JSON.stringify(rest);
  if (assets === void 0) return head;
  return `${head.slice(0, -1)}${head === "{}" ? "" : ","}
"assets":${JSON.stringify(assets)}}`;
}
var BODY_INFO = new TextEncoder().encode("bento/body.v1");
var fileHandle = null;
var diskStamp = null;
var diskConflict = false;
var heldChain = Promise.resolve();
var stampOf = (f) => {
  const x = f;
  return x && typeof x.lastModified === "number" && typeof x.size === "number" ? { lastModified: x.lastModified, size: x.size } : null;
};
function holdHandle(handle, file) {
  fileHandle = handle;
  diskConflict = false;
  diskStamp = handle && file !== void 0 ? stampOf(file) : null;
}
var bootBlock = (() => {
  try {
    if (typeof document === "undefined" || typeof document.getElementById !== "function") return null;
    const el = document.getElementById(DATA_BLOCK_ID);
    return el ? (el.textContent ?? "").replace(/\r\n/g, "\n").trim() : null;
  } catch {
    return null;
  }
})();
function consumeLaunchQueue() {
  const w = globalThis;
  const lq = w.launchQueue;
  if (!lq || typeof lq.setConsumer !== "function") return;
  const blockEl = document.getElementById(DATA_BLOCK_ID);
  const booted = blockEl ? (blockEl.textContent ?? "").replace(/\r\n/g, "\n").trim() : null;
  try {
    lq.setConsumer(async (params) => {
      const handle = params?.files?.[0];
      if (!handle || booted === null || typeof handle.getFile !== "function") return;
      try {
        const file = await handle.getFile();
        const text = await file.text();
        if (!hasFileHandle() && embeddedDocBlock(text) === booted) holdHandle(handle, file);
      } catch {
      }
    });
  } catch {
  }
}
if (typeof window !== "undefined") consumeLaunchQueue();
var hasFileHandle = () => fileHandle !== null;

// kernel/src/docfields.ts
var FROM_LIVE = ["docId", "collab", "readonly", "template"];
var COLLAB_READER_KEEP = ["room", "key", "owner", "writerPub", "on", "v"];
var COLLAB_INVITE_KEEP = [...COLLAB_READER_KEEP, "sync"];

// kernel/src/sync/crdt.ts
var APPLY_UNKNOWN_DOC_KEYS = true;
var shape = (parents, children, text = "html", maps = [], classes, syncHistory = []) => {
  const skipDoc = /* @__PURE__ */ new Set([parents, "modified", "collab", "format", "version", "policy", "revisions", "trail", "docId", "readonly", "template"]);
  for (const k of syncHistory) {
    if (skipDoc.has(k)) {
      throw new Error(`DocShape.syncHistory names "${k}", which is in the never-synced set (skipDoc); a floor field can never be shared, whatever its class`);
    }
    if (!classes || classes[k] !== "history") {
      throw new Error(`DocShape.syncHistory names "${k}", which is ${classes ? `classed ${classes[k] ?? "nothing"}` : "bound with no class map"}; only history-class keys may sync this way`);
    }
  }
  const out = { parents, children, text, skipDoc, maps: /* @__PURE__ */ new Set(["assets", "blobs", ...maps]), syncHistory: new Set(syncHistory) };
  return classes ? { ...out, classes } : out;
};
var P = (S, d) => d[S.parents];
var NO_CHILDREN = Object.freeze([]);
var C = (S, p) => S.children === null ? NO_CHILDREN : p[S.children];
var setC = (S, p, v) => {
  if (S.children === null) return;
  p[S.children] = v;
};
var DOC_NODE = "@doc";
var SYNC_V = 2;
var BLOB_INLINE_MAX = 64 * 1024;
var SEP = "";
var PROTO_NAMES = /* @__PURE__ */ new Set(["__proto__", "constructor", "prototype"]);
var protoName = (s) => typeof s === "string" && s.split(/[.\u001f ]/).some((p) => PROTO_NAMES.has(p));
function hasProtoKey(x, depth = 0) {
  if (x === null || typeof x !== "object") return false;
  if (depth > 64) return true;
  if (Array.isArray(x)) {
    for (const el of x) if (hasProtoKey(el, depth + 1)) return true;
    const keys = Object.keys(x);
    if (keys.length !== x.length)
      for (const k of keys) {
        if (/^(0|[1-9]\d*)$/.test(k)) continue;
        if (protoName(k) || hasProtoKey(x[k], depth + 1)) return true;
      }
    return false;
  }
  for (const k of Object.keys(x)) {
    if (protoName(k)) return true;
    if (hasProtoKey(x[k], depth + 1)) return true;
  }
  return false;
}
function protoOp(op) {
  const o = op;
  if ([o.k, o.el, o.sl, o.id].some(protoName)) return true;
  if (Array.isArray(o.cas) && o.cas.some(protoName)) return true;
  return hasProtoKey(op);
}
var elKey = (sl, el) => sl + SEP + el;
var keySlide = (key) => key.slice(0, key.indexOf(SEP));
var keyEl = (key) => key.slice(key.indexOf(SEP) + 1);
var isObj = (x) => !!x && typeof x === "object" && !Array.isArray(x);
var isStr = (x) => typeof x === "string";
var isOp = (op) => isObj(op) && isStr(op.a) && Number.isSafeInteger(op.s) && op.s > 0;
var isClock = (l) => l === null || Number.isFinite(l) && l >= 0 && l <= 2 ** 53;
var isStamp = (r) => Array.isArray(r) && isClock(r[0]) && isStr(r[1]);
var CLOCK_FREE = 2 ** 52;
var CLOCK_REACH = 2 ** 24;
var CLOCK_STEP = 2 ** 20;
var strs = (x) => x == null || Array.isArray(x) && x.every(isStr);
var keyable = (e) => isObj(e) && (e.id === null || typeof e.id !== "object");
var keyOf = (kind, key, p) => isStr(key) && (kind === "slide" ? key !== DOC_NODE && !key.includes(SEP) : kind === "element" && key.includes(SEP) && (p === void 0 || p === keySlide(key)));
var pick = (m, ok) => Object.fromEntries(Object.entries(m ?? {}).filter(([k, v]) => ok(k, v)));
var dbg = (id, msg) => {
  const g = globalThis;
  if (g.__dbgEl && g.__dbgEl === id) console.log(`      [dbg ${g.__dbgTag ?? ""} ${msg}]`);
};
var DIGITS = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz";
var D = (c) => DIGITS.indexOf(c);
function keyBetween(a, b) {
  let out = "";
  for (let i = 0; ; i++) {
    const da = i < a.length ? D(a[i]) : 0;
    const db = i < b.length ? D(b[i]) : 62;
    if (da === db) {
      out += DIGITS[da];
      continue;
    }
    if (db - da > 1) return out + DIGITS[Math.floor((da + db) / 2)];
    out += DIGITS[da];
    for (let j = i + 1; ; j++) {
      const ta = j < a.length ? D(a[j]) : 0;
      if (62 - ta > 1) return out + DIGITS[Math.floor((ta + 62) / 2)];
      out += DIGITS[ta];
    }
  }
}
function spreadKey(i, n) {
  let v = (i + 1) / (n + 1);
  let out = "";
  const need = Math.max(2, Math.ceil(Math.log(n + 2) / Math.log(62)) + 1);
  for (let k = 0; k < need; k++) {
    v *= 62;
    const d = Math.min(61, Math.floor(v));
    out += DIGITS[d];
    v -= d;
  }
  while (out.length > 1 && out.endsWith("0")) out = out.slice(0, -1);
  return out === "0" ? "1" : out;
}
var newer = (l, a, r) => !r || l > r[0] || l === r[0] && a > r[1];
var regNewer = (x, y) => newer(x[0], x[1], y);
var clone = (v) => v === void 0 ? v : JSON.parse(JSON.stringify(v));
var SyncEngine = class {
  actor;
  lamport = 0;
  /** per-actor max contiguous sequence applied */
  vv = {};
  seq = 0;
  regs = {};
  pos = {};
  births = {};
  tombs = {};
  txt = {};
  /** dead-window set values, replayed if the node resurrects */
  stash = {};
  /** live nodes whose winning parent is dead/absent — data parked here */
  limbo = {};
  // Both are keyed by REMOTE strings (node ids, actor ids) and never serialized,
  // so they are null-prototype: `??=` on a key like "constructor" must find
  // nothing, not Object.prototype.constructor. Defence in depth behind the
  // intake guards (applyOne / applyEffect).
  /** ops targeting nodes we haven't seen yet, keyed by node id */
  pending = /* @__PURE__ */ Object.create(null);
  /** out-of-order ops per actor awaiting their gap to fill */
  gap = /* @__PURE__ */ Object.create(null);
  /** The document shape. NO DEFAULT, deliberately: a default is how a spaces
   *  call site silently gets slides' shape and corrupts a room that then has
   *  no way to be repaired in the field. */
  S;
  constructor(actor, shape2) {
    if (!shape2.text) throw new Error("DocShape.text is required \u2014 build it with shape()");
    if (!shape2.maps) throw new Error("DocShape.maps is required \u2014 build it with shape()");
    this.actor = actor;
    this.S = shape2;
  }
  // --- the doc-level sender rule (see DocShape.classes) ----------------------
  /** May THIS peer emit doc-level key `k` (a top-level field, or a map's field
   *  name) on any path it mints? Content-class keys and per-key maps only; never
   *  a skipDoc key, a known non-content key, or an UNKNOWN key. */
  outboundDocKey(k) {
    if (this.S.skipDoc.has(k)) return false;
    if (this.S.maps.has(k)) return true;
    if (this.S.syncHistory.has(k)) return true;
    return !this.S.classes || this.S.classes[k] === "content";
  }
  /** Must THIS peer ignore an incoming value for doc-level key `k` (already
   *  resolved through docField)? Always for skipDoc — the never-synced set:
   *  capability, identity, file modes, history, volatile/encoding fields — so a
   *  remote peer or a local page on the channel can't replace the room keys,
   *  rewrite docId, or flip readonly/template in a victim's open deck (which the
   *  next save would write to the file). Also for a key an adopted class map
   *  knows as non-content; for an unknown key, per APPLY_UNKNOWN_DOC_KEYS. With
   *  no class map this is exactly the shipped skipDoc refusal. */
  ignoreInboundDocKey(k) {
    if (this.S.skipDoc.has(k)) return true;
    if (this.S.maps.has(k) || !this.S.classes) return false;
    if (this.S.syncHistory.has(k)) return false;
    const c = this.S.classes[k];
    if (c === void 0) return !APPLY_UNKNOWN_DOC_KEYS;
    return c !== "content";
  }
  /** The top-level field a doc-level register/op key addresses: `assets.x` →
   *  `assets` for a per-key map, else the key itself. */
  docField(k) {
    return this.mapKey(k)?.[0] ?? k;
  }
  /** `regs` with every doc-level register this peer may not emit removed —
   *  the stamped / snapshot form of the state. Key order is preserved. */
  outboundRegs() {
    const out = {};
    for (const [rk, r] of Object.entries(this.regs)) {
      if (rk.startsWith(`${DOC_NODE} `) && !this.outboundDocKey(this.docField(rk.slice(DOC_NODE.length + 1)))) continue;
      out[rk] = r;
    }
    return out;
  }
  /** A shallow copy of `doc` holding only the top-level keys this peer may emit
   *  (plus the structural container), for a snapshot frame: the doc rides beside
   *  the state, so a value the state no longer carries must not travel either. */
  outboundDoc(doc) {
    const src = doc;
    const out = {};
    for (const k of Object.keys(src)) if (k === this.S.parents || this.outboundDocKey(k)) out[k] = src[k];
    return out;
  }
  /** actors with buffered out-of-order ops → catch-up should be requested */
  get gappedActors() {
    return Object.keys(this.gap).filter((a) => this.gap[a].length);
  }
  /** what is missing, as text: it changes whenever a gap opens, grows, moves or closes */
  get gapKey() {
    return this.gappedActors.map((a) => `${a} ${this.vv[a] ?? 0} ${this.gap[a].length}`).join();
  }
  /** dead iff the latest delete out-stamps the latest insert */
  dead(id) {
    const t = this.tombs[id];
    if (!t) return false;
    const b = this.births[id];
    return !b || !regNewer(b, t);
  }
  /**
   * The state, as it is stamped into a saved file.
   *
   * `opts.text: false` OMITS the token history — see the note on
   * SyncStateJSON.txt. The default is unchanged and always will be: every
   * bento/slides file in the field was written with `txt` present, and
   * scripts/test-sync-equiv.ts compares these bytes against the engine as
   * shipped.
   *
   * `text: false` is REFUSED without `unsafeOmitTextHistory: true`. Omitting the
   * history silently loses edits to different blocks on a snapshot reunion (the
   * note on SyncStateJSON.txt has the mechanism); no shipping stamp path may use
   * it, so a lean stamp must be an explicit, acknowledged act — the rigs that
   * measure the lean shape pass the flag. This is the wall that stops a future
   * size optimisation from wiring `stampInto` to a silent data loss.
   *
   * KEY ORDER IS PART OF THE FORMAT. `txt` is emitted in its original position
   * rather than appended, so a state WITH text is byte-identical whichever
   * call site produced it.
   */
  toJSON(opts = {}) {
    if (opts.text === false && !opts.unsafeOmitTextHistory)
      throw new Error(
        "SyncState.toJSON({ text: false }) omits per-node token history, which silently LOSES edits to different blocks when a copy is reunited by snapshot (mergeSnapshot) \u2014 see the SyncStateJSON.txt note and docs/DECISIONS.md 2026-09-17. No shipping stamp path may use it; a rig that intends the lean shape passes { text: false, unsafeOmitTextHistory: true }."
      );
    return {
      v: SYNC_V,
      lamport: this.lamport,
      vv: this.vv,
      // the sender rule: a stamped/snapshot state never carries a doc-level
      // register this peer may not emit (non-content, skipDoc, or unknown)
      regs: this.outboundRegs(),
      pos: this.pos,
      births: this.births,
      tombs: this.tombs,
      ...opts.text === false ? {} : { txt: this.txt },
      stash: this.stash,
      limbo: this.limbo
    };
  }
  /**
   * `new this(actor)`, not `new SyncState(actor)`.
   *
   * The literal construction meant a SUBCLASS could not be produced through
   * fromJSON — it silently handed back the base class. That is why
   * scripts/test-sync-equiv.ts re-points prototypes to build its mutants, a
   * harness liberty its own comment flags; with this, a mutant (and every
   * app binding) restores as itself.
   */
  static fromJSON(actor, j) {
    const s = new this(actor);
    if (j.v !== SYNC_V) return s;
    s.lamport = j.lamport;
    s.vv = j.vv ?? {};
    s.seq = s.vv[actor] ?? 0;
    s.regs = {};
    for (const [rk, r] of Object.entries(j.regs ?? {})) {
      if (rk.startsWith(`${DOC_NODE} `) && s.ignoreInboundDocKey(s.docField(rk.slice(DOC_NODE.length + 1)))) continue;
      s.regs[rk] = r;
    }
    s.pos = j.pos ?? {};
    s.births = j.births ?? {};
    s.tombs = j.tombs ?? {};
    s.txt = j.txt ?? {};
    s.stash = j.stash ?? {};
    s.limbo = j.limbo ?? {};
    return s;
  }
  // --- local op minting ----------------------------------------------------
  stamp() {
    this.lamport++;
    this.seq++;
    this.vv[this.actor] = this.seq;
    return { a: this.actor, s: this.seq, l: this.lamport };
  }
  /**
   * Adopt a document that has never synced: assign deterministic pos entries
   * from current array order (both replicas of the same file derive the same
   * keys) with the null register [0,''] that loses to every real op.
   */
  adopt(doc) {
    const ns = P(this.S, doc).length;
    P(this.S, doc).forEach((sl, i) => {
      if (!this.pos[sl.id]) this.pos[sl.id] = { p: DOC_NODE, o: spreadKey(i, ns), r: [0, ""] };
      const ne = C(this.S, sl).length;
      C(this.S, sl).forEach((el, j) => {
        const k = elKey(sl.id, el.id);
        if (!this.pos[k]) this.pos[k] = { p: sl.id, o: spreadKey(j, ne), r: [0, ""] };
      });
    });
  }
  // --- diffing (local mutations → ops) ------------------------------------
  /**
   * Structural diff between two document snapshots → ops, updating our own
   * registers as it mints (own ops are "pre-applied"; apply() skips them).
   */
  diff(before, after, opts = {}) {
    const from = this.seq;
    try {
      return this.mint(before, after, opts);
    } catch (err) {
      this.vv[this.actor] = this.seq = from;
      throw err;
    }
  }
  mint(before, after, opts) {
    const ops = [];
    this.seededInDiff.length = 0;
    const push = (o) => {
      ops.push(o);
      return o;
    };
    const b = before;
    const a = after;
    for (const k of /* @__PURE__ */ new Set([...Object.keys(b), ...Object.keys(a)])) {
      if (!this.outboundDocKey(k)) continue;
      if (this.S.maps.has(k)) {
        const ba = b[k] ?? {};
        const aa = a[k] ?? {};
        for (const ak of /* @__PURE__ */ new Set([...Object.keys(ba), ...Object.keys(aa)])) {
          if (JSON.stringify(ba[ak]) === JSON.stringify(aa[ak])) continue;
          if (k === "assets" && typeof aa[ak] === "string" && aa[ak].length > BLOB_INLINE_MAX) continue;
          const o2 = push({ ...this.stamp(), op: "set", k: `${k}.${ak}`, v: clone(aa[ak]) });
          this.regs[`${DOC_NODE} ${k}.${ak}`] = [o2.l, o2.a];
        }
        continue;
      }
      if (JSON.stringify(b[k]) === JSON.stringify(a[k])) continue;
      const o = push({ ...this.stamp(), op: "set", k, v: clone(a[k]) });
      this.regs[`${DOC_NODE} ${k}`] = [o.l, o.a];
    }
    const bSlides = new Map(P(this.S, before).map((s) => [s.id, s]));
    const aSlides = new Map(P(this.S, after).map((s) => [s.id, s]));
    const bEls = /* @__PURE__ */ new Map();
    const aEls = /* @__PURE__ */ new Map();
    P(this.S, before).forEach((s) => C(this.S, s).forEach((el) => bEls.set(elKey(s.id, el.id), { sl: s.id, el })));
    P(this.S, after).forEach((s) => C(this.S, s).forEach((el) => aEls.set(elKey(s.id, el.id), { sl: s.id, el })));
    for (const [id, sl] of bSlides) {
      if (aSlides.has(id)) continue;
      const cas = C(this.S, sl).map((e) => elKey(id, e.id)).filter((k) => !aEls.has(k));
      const o = push({ ...this.stamp(), op: "del", kind: "slide", id, cas });
      this.tombs[id] = [o.l, o.a];
      this.stashNode(sl, id);
      cas.forEach((ek) => {
        this.tombs[ek] = [o.l, o.a];
        const node = C(this.S, sl).find((e) => elKey(id, e.id) === ek);
        if (node) this.stashNode(node, ek);
        delete this.limbo[ek];
        delete this.txt[ek];
      });
    }
    const afterIds = P(this.S, after).map((s) => s.id);
    for (let i = 0; i < afterIds.length; i++) {
      const id = afterIds[i];
      if (bSlides.has(id)) continue;
      const sl = aSlides.get(id);
      const ord = this.keyAround(DOC_NODE, afterIds, i);
      const o = push({ ...this.stamp(), op: "ins", kind: "slide", id, ord, node: clone(sl) });
      this.births[id] = [o.l, o.a];
      this.pos[id] = { p: DOC_NODE, o: ord, r: [o.l, o.a] };
      delete this.txt[id];
      delete this.stash[id];
      const ne = C(this.S, sl).length;
      C(this.S, sl).forEach((el, j) => {
        const k = elKey(id, el.id);
        this.births[k] = [o.l, o.a];
        this.pos[k] = { p: id, o: spreadKey(j, ne), r: [o.l, o.a] };
        delete this.txt[k];
        delete this.stash[k];
      });
    }
    for (const [id, sl] of aSlides) {
      const prev = bSlides.get(id);
      if (!prev || prev === sl) continue;
      const bp = prev;
      const ap = sl;
      for (const k of /* @__PURE__ */ new Set([...Object.keys(bp), ...Object.keys(ap)])) {
        if (k === this.S.children || k === "id") continue;
        if (JSON.stringify(bp[k]) === JSON.stringify(ap[k])) continue;
        if (k === this.S.text && opts.text && typeof bp[k] === "string" && typeof ap[k] === "string") {
          const t = this.diffText(id, bp[k], ap[k]);
          if (t) {
            push(t);
            continue;
          }
        }
        const o = push({ ...this.stamp(), op: "set", sl: id, k, v: clone(ap[k]) });
        this.regs[`${id} ${k}`] = [o.l, o.a];
        if (k === this.S.text) delete this.txt[id];
      }
    }
    this.diffOrder(afterIds, DOC_NODE, "slide", push);
    for (const [id, rec] of bEls) {
      if (aEls.has(id)) continue;
      if (this.tombs[id] && this.dead(id)) continue;
      const o = push({ ...this.stamp(), op: "del", kind: "element", id });
      this.tombs[id] = [o.l, o.a];
      this.stashNode(rec.el, id);
      delete this.limbo[id];
      delete this.txt[id];
    }
    for (const [id, { sl, el }] of aEls) {
      const prev = bEls.get(id);
      if (!prev) {
        if (this.births[id] && !this.dead(id) && this.pos[id]?.p === sl) continue;
        const sib = C(this.S, aSlides.get(sl)).map((e) => elKey(sl, e.id));
        const ord = this.keyAround(sl, sib, sib.indexOf(id));
        const o = push({ ...this.stamp(), op: "ins", kind: "element", id, sl, ord, node: clone(el) });
        this.births[id] = [o.l, o.a];
        this.pos[id] = { p: sl, o: ord, r: [o.l, o.a] };
        delete this.txt[id];
        delete this.stash[id];
        continue;
      }
      if (prev.el !== el || JSON.stringify(prev.el) !== JSON.stringify(el)) {
        const bp = prev.el;
        const ap = el;
        for (const k of /* @__PURE__ */ new Set([...Object.keys(bp), ...Object.keys(ap)])) {
          if (k === "id") continue;
          if (JSON.stringify(bp[k]) === JSON.stringify(ap[k])) continue;
          if (k === this.S.text && opts.text && typeof bp[this.S.text] === "string" && typeof ap[this.S.text] === "string") {
            const t = this.diffText(id, bp[this.S.text], ap[this.S.text]);
            if (t) {
              push(t);
              continue;
            }
          }
          const o = push({ ...this.stamp(), op: "set", sl, el: id, k, v: clone(ap[k]) });
          this.regs[`${id} ${k}`] = [o.l, o.a];
          if (k === this.S.text) delete this.txt[id];
        }
      }
    }
    for (const [id, sl] of aSlides) {
      if (!bSlides.has(id)) continue;
      this.diffOrder(C(this.S, sl).map((e) => elKey(id, e.id)), id, "element", push);
    }
    for (const el of this.seededInDiff) this.drainPending(after, el);
    this.seededInDiff.length = 0;
    return ops;
  }
  seededInDiff = [];
  /** ord key for position i within the id list `ids` under parent `p`. */
  keyAround(p, ids, i) {
    const ordOf = (id) => id && this.pos[id] && this.pos[id].p === p ? this.pos[id].o : void 0;
    let lo = "";
    for (let k = i - 1; k >= 0; k--) {
      const o = ordOf(ids[k]);
      if (o) {
        lo = o;
        break;
      }
    }
    let hi = "";
    for (let k = i + 1; k < ids.length; k++) {
      const o = ordOf(ids[k]);
      if (o && (!lo || o > lo)) {
        hi = o;
        break;
      }
    }
    return keyBetween(lo, hi);
  }
  /**
   * Emit ord ops for ids whose relative order changed: keep a longest
   * increasing run (by current pos key) untouched, re-key the rest.
   */
  diffOrder(ids, parent, kind, push) {
    if (ids.some((id) => !this.pos[id])) return;
    const keys = ids.map((id) => this.pos[id].o + " " + id);
    const keep = new Set(longestIncreasing(keys));
    for (let i = 0; i < ids.length; i++) {
      if (keep.has(i) && this.pos[ids[i]].p === parent) continue;
      const id = ids[i];
      let lo = "";
      for (let k = i - 1; k >= 0; k--) {
        const e = this.pos[ids[k]];
        if (e && e.p === parent) {
          lo = e.o;
          break;
        }
      }
      let hi = "";
      for (let k = i + 1; k < ids.length; k++) {
        if (!keep.has(k)) continue;
        const e = this.pos[ids[k]];
        if (e && e.p === parent && e.o > lo) {
          hi = e.o;
          break;
        }
      }
      const ord = keyBetween(lo, hi);
      const o = push({
        ...this.stamp(),
        op: "ord",
        kind,
        id,
        ord,
        ...kind === "element" ? { sl: parent } : {}
      });
      this.pos[id] = { p: parent, o: ord, r: [o.l, o.a] };
    }
  }
  // --- text RGA (M3) -------------------------------------------------------
  /** local html edit → txt op (or null → caller falls back to set-html) */
  diffText(el, oldHtml, newHtml) {
    const had = !!this.txt[el];
    let st = this.txt[el];
    if (!st) {
      const sd = [
        Math.max(this.regs[`${el} ${this.S.text}`]?.[0] ?? 0, this.births[el]?.[0] ?? 0),
        contentHash(oldHtml)
      ];
      st = this.txt[el] = { sd, toks: seedTokens(sd, oldHtml) };
      this.seededInDiff.push(el);
    }
    if (materialize(st) !== oldHtml) {
      delete this.txt[el];
      return null;
    }
    const vis = st.toks.filter((t) => !t.d);
    const oldT = vis.map((t) => t.t);
    const newT = tokenize(newHtml);
    let p = 0;
    while (p < oldT.length && p < newT.length && oldT[p] === newT[p]) p++;
    let sOld = oldT.length;
    let sNew = newT.length;
    while (sOld > p && sNew > p && oldT[sOld - 1] === newT[sNew - 1]) {
      sOld--;
      sNew--;
    }
    const del = vis.slice(p, sOld).map((t) => t.id);
    const insToks = newT.slice(p, sNew);
    const op = {
      a: this.actor,
      s: this.seq + 1,
      l: ++this.lamport,
      // its tokens use the clock, so it moves now
      op: "txt",
      el,
      sd: st.sd,
      ...had ? {} : { base: oldHtml },
      ...del.length ? { del } : {},
      ...insToks.length ? { ins: [{ at: p > 0 ? vis[p - 1].id : "^", toks: insToks }] } : {}
    };
    applyTxtToState(st, op);
    if (materialize(st) !== newHtml) {
      delete this.txt[el];
      return null;
    }
    this.vv[this.actor] = ++this.seq;
    return op;
  }
  // --- applying remote ops -------------------------------------------------
  apply(doc, ops) {
    const res = { changed: false, structure: false };
    for (const op of ops) this.applyOne(doc, op, res);
    if (res.structure) this.rematerialize(doc);
    return res;
  }
  /** A value the engine itself reads: a node's identity, a parent's child
   *  list, or a per-key map that is not an object. No honest peer sets one. */
  structural(node, k, v) {
    if (node === DOC_NODE) return this.S.maps.has(k) && v != null && typeof v !== "object";
    return k === "id" || k === this.S.children && !node.includes(SEP);
  }
  goodNode(kind, key, node) {
    if (!keyOf(kind, key) || !keyable(node)) return false;
    const n = node;
    if (kind === "element") return this.S.children !== null && key === elKey(keySlide(key), n.id);
    return key === n.id && Array.isArray(C(this.S, n)) && C(this.S, n).every(keyable);
  }
  /** Is this op shaped so that applying it cannot break sync? Ordinary
   *  property values and stamp contents are not judged. */
  goodOp(op) {
    switch (op.op) {
      case "set": {
        const node = op.el ?? op.sl ?? DOC_NODE;
        return isStr(node) && isStr(op.k) && !this.structural(node, op.k, op.v);
      }
      case "ins":
        return isStr(op.ord) && this.goodNode(op.kind, op.id, op.node) && (op.kind === "slide" || keyOf(op.kind, op.id, op.sl ?? null));
      case "del":
        return keyOf(op.kind, op.id) && strs(op.cas) && (op.cas ?? []).every((k) => k.startsWith(op.id + SEP));
      case "ord":
        return isStr(op.ord) && keyOf(op.kind, op.id, op.sl);
      case "txt":
        return isStr(op.el) && isStamp(op.sd) && (op.base === void 0 || isStr(op.base)) && strs(op.del) && (op.ins == null || Array.isArray(op.ins) && op.ins.every((g) => isObj(g) && Array.isArray(g.toks) && strs(g.toks)));
    }
    return true;
  }
  /** A snapshot without the items that would break sync: a refused node takes
   *  its own records with it. Null when there is no parent list to read. */
  goodSnapshot(rdoc, st) {
    const all = isObj(rdoc) && P(this.S, rdoc);
    if (!Array.isArray(all)) return null;
    const slides = [];
    const held = /* @__PURE__ */ new Set();
    for (const s of all) {
      const kids = isObj(s) && C(this.S, s);
      if (!Array.isArray(kids)) continue;
      const copy = { ...s };
      setC(this.S, copy, kids.filter(keyable));
      if (!this.goodNode("slide", s.id, copy)) continue;
      slides.push(copy);
      held.add(s.id);
      for (const e of C(this.S, copy)) held.add(elKey(s.id, e.id));
    }
    const bad = /* @__PURE__ */ new Set();
    for (const s of all) if (isObj(s) && !held.has(s.id)) bad.add(s.id);
    const limbo = pick(st.limbo, (k, el) => this.goodNode("element", k, el) && !bad.has(keySlide(k)) || (!held.has(k) && bad.add(k), false));
    bad.delete(DOC_NODE);
    const ok = (id) => !bad.has(id) && !(id.includes(SEP) && bad.has(keySlide(id)));
    return [{ ...rdoc, [this.S.parents]: slides }, {
      ...st,
      limbo,
      // leaves our own sequence room to go on from a claimed one
      vv: pick(st.vv, (_, s) => Number.isSafeInteger(s) && s >= 0 && s <= 2 ** 52),
      // the document is not a node: it is never reborn
      births: pick(st.births, (id, r) => isStamp(r) && id !== DOC_NODE && ok(id)),
      tombs: pick(st.tombs, (id, r) => isStamp(r) && ok(id)),
      pos: pick(st.pos, (id, e) => isObj(e) && isStamp(e.r) && isStr(e.o) && ok(id) && (id.includes(SEP) ? e.p === keySlide(id) : e.p === DOC_NODE)),
      regs: pick(st.regs, (rk, r) => {
        const [node, k] = [rk.slice(0, rk.indexOf(" ")), rk.slice(rk.indexOf(" ") + 1)];
        return isStamp(r) && ok(node) && !this.structural(node, k, rdoc[k]);
      }),
      txt: pick(st.txt, (id, t) => ok(id) && isObj(t) && isStamp(t.sd) && strs(t.pd) && Array.isArray(t.toks) && t.toks.every((x) => isObj(x) && isStr(x.id) && isStr(x.t)))
    }];
  }
  applyOne(doc, op, res) {
    if (!isOp(op)) return;
    if (op.a === this.actor) return;
    if (protoName(op.a)) return;
    const seen = this.vv[op.a] ?? 0;
    if (op.s <= seen) return;
    if (op.s > seen + 1) {
      const g2 = this.gap[op.a] ??= [];
      if (!g2.some((o) => o.s === op.s)) {
        g2.push(op);
        g2.sort((x, y) => x.s - y.s);
      }
      return;
    }
    this.vv[op.a] = op.s;
    this.applyEffect(doc, op, res);
    const g = this.gap[op.a];
    while (g && g.length && g[0].s === this.vv[op.a] + 1) {
      const next = g.shift();
      this.vv[op.a] = next.s;
      this.applyEffect(doc, next, res);
    }
  }
  /** Move our clock up to a peer's accepted stamp (see CLOCK_FREE). */
  witness(l) {
    const from = Math.max(this.lamport, CLOCK_FREE);
    if (l > this.lamport) this.lamport = l <= from + CLOCK_REACH ? l : from + CLOCK_STEP;
  }
  applyEffect(doc, op, res) {
    if (protoOp(op)) {
      dbg(String(op.el ?? "?"), `${op.op} DROP prototype-shaped name`);
      return;
    }
    if (!isClock(op.l) || !this.goodOp(op)) return;
    const scope = op;
    const elementScoped = scope.kind === "element" || (op.op === "txt" ? String(scope.el).includes(SEP) : scope.el !== void 0);
    if (this.S.children === null && elementScoped) {
      dbg(scope.el ?? scope.id ?? "?", `${op.op} DROP no element layer in this shape`);
      return;
    }
    this.witness(op.l);
    switch (op.op) {
      case "set":
        this.applySet(doc, op, res);
        break;
      case "ins":
        this.applyIns(doc, op, res);
        break;
      case "del":
        this.applyDel(doc, op, res);
        break;
      case "ord":
        this.applyOrd(doc, op, res);
        break;
      case "txt":
        this.applyTxt(doc, op, res);
        break;
    }
  }
  findSlide(doc, id) {
    return P(this.S, doc).find((s) => s.id === id);
  }
  /** composite-key lookup: an element node only ever lives on its key's
   * slide (or in limbo) — the same bare id on other slides is other nodes */
  findEl(doc, key) {
    const s = this.findSlide(doc, keySlide(key));
    const bare = keyEl(key);
    return (s ? C(this.S, s) : void 0)?.find((e) => e.id === bare) ?? this.limbo[key];
  }
  /**
   * Split a doc-level property key into (map, entry) if it addresses a
   * declared map — `assets.logo` → ['assets','logo'].
   *
   * Matched against the SHAPE rather than by looking for a dot: an ordinary
   * property whose name happens to contain one must not be mistaken for a map
   * entry and quietly written into a sub-object.
   */
  mapKey(k) {
    const i = k.indexOf(".");
    if (i <= 0) return void 0;
    const field = k.slice(0, i);
    return this.S.maps.has(field) ? [field, k.slice(i + 1)] : void 0;
  }
  /** either level: composite keys carry SEP, parent ids never do */
  findNode(doc, id) {
    return id.includes(SEP) ? this.findEl(doc, id) : this.findSlide(doc, id);
  }
  applySet(doc, op, res) {
    const nodeId = op.el ?? op.sl ?? DOC_NODE;
    if (nodeId === DOC_NODE && this.ignoreInboundDocKey(this.docField(op.k))) return;
    const rk = `${nodeId} ${op.k}`;
    if (!newer(op.l, op.a, this.regs[rk])) return;
    const birth = nodeId !== DOC_NODE ? this.births[nodeId] : void 0;
    if (birth && !newer(op.l, op.a, birth)) {
      dbg(nodeId, `set ${op.k}@${op.l},${op.a} GATED by birth ${JSON.stringify(birth)}`);
      this.regs[rk] = [op.l, op.a];
      return;
    }
    if (nodeId !== DOC_NODE && this.dead(nodeId)) {
      dbg(nodeId, `set ${op.k}@${op.l},${op.a} DEAD-STASH`);
      this.regs[rk] = [op.l, op.a];
      (this.stash[nodeId] ??= {})[op.k] = op.v === void 0 ? { r: [op.l, op.a] } : { v: clone(op.v), r: [op.l, op.a] };
      return;
    }
    if (nodeId === DOC_NODE) {
      this.regs[rk] = [op.l, op.a];
      const dot = this.mapKey(op.k);
      if (dot) {
        const [field, ak] = dot;
        const map = doc[field] ??= {};
        if (op.v === void 0) delete map[ak];
        else map[ak] = clone(op.v);
      } else {
        const d = doc;
        if (op.v === void 0) delete d[op.k];
        else d[op.k] = clone(op.v);
      }
      res.changed = true;
      res.structure = true;
      return;
    }
    const target = op.el ? this.findEl(doc, op.el) : this.findSlide(doc, op.sl);
    if (!target) {
      dbg(nodeId, `set ${op.k}@${op.l},${op.a} PEND no-target`);
      (this.pending[nodeId] ??= []).push(op);
      return;
    }
    dbg(nodeId, `set ${op.k}@${op.l},${op.a} APPLY ${String(JSON.stringify(op.v)).slice(0, 40)}`);
    if (nodeId !== DOC_NODE && op.k === this.S.text) {
      const gen = this.txt[nodeId];
      if (gen && cmpReg([op.l, op.a], gen.sd) < 0) {
        this.regs[rk] = [op.l, op.a];
        return;
      }
      dbg(nodeId, `set-text@${op.l},${op.a} RESET kills gen`);
      delete this.txt[nodeId];
    }
    this.regs[rk] = [op.l, op.a];
    if (op.v === void 0) delete target[op.k];
    else target[op.k] = clone(op.v);
    res.changed = true;
    if (!op.el) res.structure = true;
  }
  applyIns(doc, op, res) {
    const stamp = [op.l, op.a];
    if (op.kind === "slide") {
      const src = op.node;
      this.insertSlideLevel(doc, op.id, op.ord, src, stamp, res);
      const ne = C(this.S, src).length;
      C(this.S, src).forEach((e, j) => this.insertElement(doc, elKey(op.id, e.id), op.id, spreadKey(j, ne), e, stamp, res));
      this.drainPending(doc, op.id);
      C(this.S, src).forEach((e) => this.drainPending(doc, elKey(op.id, e.id)));
    } else {
      this.insertElement(doc, op.id, op.sl, op.ord, op.node, stamp, res);
      this.drainPending(doc, op.id);
    }
  }
  insertSlideLevel(doc, id, ord, src, stamp, res) {
    const birth = this.births[id];
    if (birth && !newer(stamp[0], stamp[1], birth)) return;
    this.births[id] = stamp;
    if (!this.pos[id] || regNewer(stamp, this.pos[id].r)) this.pos[id] = { p: DOC_NODE, o: ord, r: stamp };
    if (this.txt[id] && this.txt[id].sd[0] < stamp[0]) {
      dbg(id, `slide-ins@${stamp[0]},${stamp[1]} voids gen`);
      delete this.txt[id];
    }
    res.changed = true;
    res.structure = true;
    if (this.dead(id)) return;
    const existing = this.findSlide(doc, id);
    if (existing) {
      this.assignNode(existing, src, id, stamp, this.S.children === null ? ["id"] : ["id", this.S.children]);
    } else {
      const sl = clone(src);
      setC(this.S, sl, []);
      P(this.S, doc).push(sl);
      this.replayStash(sl, id, stamp);
    }
  }
  insertElement(doc, id, parent, ord, node, stamp, res) {
    const birth = this.births[id];
    dbg(id, `insertElement stamp=${JSON.stringify(stamp)} birth=${JSON.stringify(birth)} accepted=${!birth || newer(stamp[0], stamp[1], birth)}`);
    if (birth && !newer(stamp[0], stamp[1], birth)) return;
    this.births[id] = stamp;
    if (!this.pos[id] || regNewer(stamp, this.pos[id].r)) this.pos[id] = { p: parent, o: ord, r: stamp };
    if (this.txt[id] && this.txt[id].sd[0] < stamp[0]) {
      dbg(id, `el-ins@${stamp[0]},${stamp[1]} voids gen`);
      delete this.txt[id];
    }
    res.changed = true;
    res.structure = true;
    if (this.dead(id)) return;
    const existing = this.findEl(doc, id);
    let live;
    if (existing) {
      this.assignNode(existing, node, id, stamp, ["id"]);
      live = existing;
    } else {
      const el = clone(node);
      const p = this.pos[id].p;
      const sl = this.findSlide(doc, p);
      if (sl && !this.dead(p)) C(this.S, sl).push(el);
      else this.limbo[id] = el;
      this.replayStash(el, id, stamp);
      live = el;
    }
    const g = this.txt[id];
    if (g && this.S.text in live) live[this.S.text] = materialize(g);
  }
  /**
   * Whole-node assignment from an ins payload: every property whose register
   * is OLDER than the (re)birth takes the payload's value; properties with
   * newer registers keep the set-winner (value present locally, or parked in
   * the stash). Runs identically on every replica — including ones where the
   * node never died — which is what makes resurrection convergent.
   */
  assignNode(node, payload, id, birth, skip) {
    for (const k of /* @__PURE__ */ new Set([...Object.keys(node), ...Object.keys(payload)])) {
      if (skip.includes(k)) continue;
      if (k === this.S.text && this.txt[id]) {
        if (this.txt[id].sd[0] < birth[0]) {
          delete this.txt[id];
          if (payload[k] === void 0) delete node[k];
          else node[k] = clone(payload[k]);
        }
        continue;
      }
      const r = this.regs[`${id} ${k}`];
      if (r && regNewer(r, birth)) {
        dbg(id, `assign ${k} KEEP (reg ${JSON.stringify(r)} > birth ${JSON.stringify(birth)})`);
        continue;
      }
      dbg(id, `assign ${k} := ${String(JSON.stringify(payload[k])).slice(0, 40)}`);
      if (payload[k] === void 0) delete node[k];
      else node[k] = clone(payload[k]);
    }
    this.replayStash(node, id, birth);
  }
  /**
   * Park a to-be-removed node's registered property values: a register newer
   * than an eventual rebirth must win over the rebirth payload, so its value
   * has to survive the removal (replayStash decides at rebirth time).
   */
  stashNode(node, id) {
    const pref = `${id} `;
    for (const rk of Object.keys(this.regs)) {
      if (!rk.startsWith(pref)) continue;
      const k = rk.slice(pref.length);
      const r = clone(this.regs[rk]);
      const st = this.stash[id] ??= {};
      if (!(k in st) || cmpReg(st[k].r, r) !== 0)
        st[k] = node[k] === void 0 ? { r } : { v: clone(node[k]), r };
    }
  }
  /** replay dead-window values that out-rank a resurrecting ins, then drop the stash */
  replayStash(node, id, birth) {
    const st = this.stash[id];
    if (!st) return;
    for (const [k, ent] of Object.entries(st)) {
      const r = this.regs[`${id} ${k}`];
      if (!r || !regNewer(r, birth)) continue;
      if (cmpReg(ent.r, r) !== 0) continue;
      dbg(id, `stash-replay ${k} := ${String(JSON.stringify(ent.v)).slice(0, 40)}`);
      if ("v" in ent) node[k] = clone(ent.v);
      else delete node[k];
      if (k === this.S.text) delete this.txt[id];
    }
    delete this.stash[id];
  }
  drainPending(doc, id) {
    const ps = this.pending[id];
    if (!ps) return;
    delete this.pending[id];
    const r = { changed: false, structure: false };
    for (const p of ps) this.applyEffect(doc, p, r);
  }
  applyDel(doc, op, res) {
    const bump = (id) => {
      if (!this.tombs[id] || newer(op.l, op.a, this.tombs[id])) this.tombs[id] = [op.l, op.a];
    };
    const removeElement = (key) => {
      dbg(key, `removeElement (tomb ${JSON.stringify(this.tombs[key])})`);
      const lb = this.limbo[key];
      if (lb) this.stashNode(lb, key);
      delete this.limbo[key];
      const g = this.txt[key];
      if (g && cmpReg(this.tombs[key] ?? [0, ""], g.sd) > 0) delete this.txt[key];
      const s = this.findSlide(doc, keySlide(key));
      const bare = keyEl(key);
      const i = s ? C(this.S, s).findIndex((e) => e.id === bare) : -1;
      if (s && i >= 0) {
        this.stashNode(C(this.S, s)[i], key);
        C(this.S, s).splice(i, 1);
      }
    };
    bump(op.id);
    if (op.kind === "slide") {
      for (const eid of op.cas ?? []) {
        bump(eid);
        if (this.dead(eid)) removeElement(eid);
      }
      if (this.dead(op.id)) {
        const i = P(this.S, doc).findIndex((s) => s.id === op.id);
        if (i >= 0) {
          const [gone] = P(this.S, doc).splice(i, 1);
          this.stashNode(gone, op.id);
          for (const el of C(this.S, gone)) {
            const k = elKey(op.id, el.id);
            if (!this.dead(k)) this.limbo[k] = el;
          }
        }
      }
    } else if (this.dead(op.id)) {
      removeElement(op.id);
    }
    this.drainPending(doc, op.id);
    for (const eid of op.cas ?? []) this.drainPending(doc, eid);
    res.changed = true;
    res.structure = true;
  }
  applyOrd(doc, op, res) {
    const cur = this.pos[op.id];
    if (cur && !newer(op.l, op.a, cur.r)) return;
    const p = op.kind === "slide" ? DOC_NODE : op.sl ?? cur?.p;
    if (!p) {
      ;
      (this.pending[op.id] ??= []).push(op);
      return;
    }
    this.pos[op.id] = { p, o: op.ord, r: [op.l, op.a] };
    if (this.dead(op.id)) return;
    if (op.kind === "element" && !this.findEl(doc, op.id)) {
      ;
      (this.pending[op.id] ??= []).push(op);
      return;
    }
    res.changed = true;
    res.structure = true;
  }
  applyTxt(doc, op, res) {
    const birth = this.births[op.el];
    if (birth && op.sd[0] < birth[0]) {
      dbg(op.el, `txt@${op.l},${op.a} DROP birth ${JSON.stringify(birth)} > sd ${op.sd[0]}`);
      return;
    }
    const rr = this.regs[`${op.el} ${this.S.text}`];
    if (rr && cmpReg(op.sd, rr) < 0) {
      dbg(op.el, `txt@${op.l},${op.a} DROP reg ${JSON.stringify(rr)}`);
      return;
    }
    const edits = !!op.del?.length || !!op.ins?.some((g) => g.toks.length);
    if (this.dead(op.el)) {
      dbg(op.el, `txt@${op.l},${op.a} PEND dead`);
      (this.pending[op.el] ??= []).push(op);
      return;
    }
    let st = this.txt[op.el];
    dbg(op.el, `txt@${op.l},${op.a} apply st=${st ? JSON.stringify(st.sd) : "none"} base=${op.base !== void 0}`);
    const c = st ? cmpReg(op.sd, st.sd) : 1;
    if (c > 0) {
      if (op.base === void 0) {
        const node = this.findNode(doc, op.el);
        const html = node && this.S.text in node ? node[this.S.text] : void 0;
        if (isStr(html) && contentHash(html) === op.sd[1]) {
          dbg(op.el, `txt@${op.l},${op.a} RECONSTRUCT from html`);
          st = this.txt[op.el] = { sd: clone(op.sd), toks: seedTokens(op.sd, html) };
        } else {
          dbg(op.el, `txt@${op.l},${op.a} PEND`);
          (this.pending[op.el] ??= []).push(op);
          return;
        }
      } else {
        dbg(op.el, `txt@${op.l},${op.a} REBUILD from base`);
        st = this.txt[op.el] = { sd: clone(op.sd), toks: seedTokens(op.sd, op.base) };
      }
      this.drainPending(doc, op.el);
    } else if (c < 0) {
      return;
    }
    if (edits && op.ins && op.ins.some((g) => g.at !== "^" && !st.toks.some((t) => t.id === g.at))) {
      dbg(op.el, `txt@${op.l},${op.a} PEND anchor`);
      (this.pending[op.el] ??= []).push(op);
      return;
    }
    const advanced = applyTxtToState(st, op);
    const el = this.findNode(doc, op.el);
    if (el && this.S.text in el) {
      ;
      el[this.S.text] = materialize(st);
      res.changed = true;
    } else if (!el && edits) {
      ;
      (this.pending[op.el] ??= []).push(op);
    }
    if (advanced) this.drainPending(doc, op.el);
  }
  /** rebuild array orders (and limbo restores) from pos registers */
  rematerialize(doc) {
    const ord = (id) => this.pos[id] ? this.pos[id].o : "";
    const cmp = (x, y) => {
      const a = ord(x);
      const b = ord(y);
      if (a !== b) return a < b ? -1 : 1;
      return x < y ? -1 : 1;
    };
    P(this.S, doc).sort((s1, s2) => cmp(s1.id, s2.id));
    const slideById = new Map(P(this.S, doc).map((s) => [s.id, s]));
    for (const [key, el] of Object.entries(this.limbo)) {
      const p = this.pos[key]?.p;
      if (p && slideById.has(p) && !this.dead(p) && !this.dead(key)) {
        const dest = slideById.get(p);
        if (!C(this.S, dest).some((e) => e.id === el.id)) C(this.S, dest).push(el);
        else dbg(key, `limbo-restore DROP dup x=${el.x}`);
        delete this.limbo[key];
        this.drainPending(doc, key);
      }
    }
    for (const sl of P(this.S, doc)) {
      C(this.S, sl).sort((e1, e2) => cmp(elKey(sl.id, e1.id), elKey(sl.id, e2.id)));
      setC(this.S, sl, C(this.S, sl).filter((e, i) => {
        const dup = i > 0 && e.id === C(this.S, sl)[i - 1].id;
        if (dup) dbg(elKey(sl.id, e.id), `remat dedupe DROP x=${e.x}`);
        return !dup;
      }));
    }
  }
  /**
   * After a LOCAL diff (re)inserted these slides: elements another copy added
   * to one of them while it was deleted here wait in `limbo`, and only an
   * incoming structural change ran the restore that brings them back. Every
   * other copy runs it when this insert arrives, so run it here too: same
   * parent and duplicate checks as rematerialize, then that slide's order by
   * position key. No op is minted. A limbo entry that is not an element object
   * (saved state is kept raw) is left where it is. Returns whether `doc` changed.
   */
  restoreLimbo(doc, slideIds) {
    if (this.S.children === null || !slideIds.length) return false;
    const want = new Set(slideIds);
    const slideById = new Map(P(this.S, doc).filter((s) => want.has(s.id)).map((s) => [s.id, s]));
    const touched = /* @__PURE__ */ new Set();
    for (const [key, el] of Object.entries(this.limbo)) {
      if (!isObj(el) || typeof el.id !== "string") continue;
      const p = this.pos[key]?.p;
      if (!p || !slideById.has(p) || this.dead(p) || this.dead(key)) continue;
      if (key !== elKey(p, el.id)) continue;
      const dest = slideById.get(p);
      if (!C(this.S, dest).some((e) => e.id === el.id)) {
        C(this.S, dest).push(el);
        touched.add(dest);
      }
      delete this.limbo[key];
      this.drainPending(doc, key);
    }
    if (!touched.size) return false;
    const ord = (id) => this.pos[id] ? this.pos[id].o : "";
    for (const sl of touched) {
      C(this.S, sl).sort((e1, e2) => {
        const a = ord(elKey(sl.id, e1.id));
        const b = ord(elKey(sl.id, e2.id));
        if (a !== b) return a < b ? -1 : 1;
        return elKey(sl.id, e1.id) < elKey(sl.id, e2.id) ? -1 : 1;
      });
    }
    return true;
  }
  // --- state-based merge (snapshots, file forks, catch-up beyond the log) --
  /**
   * Merge a remote (doc, state) snapshot into ours. Register-wise LWW with
   * value adoption from the winning side; liveness max; RGA token union.
   * merge(A←B) then merge(B←A) leaves both sides identical.
   */
  mergeSnapshot(doc, rdoc, rstate) {
    const res = { changed: false, structure: false };
    if (rstate.v !== SYNC_V) return res;
    const all = isObj(rdoc) && P(this.S, rdoc);
    if (!Array.isArray(all)) return res;
    const own = all.map((s) => isObj(s) && this.S.children ? { ...s, [this.S.children]: 0 } : s);
    const kids = all.map((s) => isObj(s) && C(this.S, s));
    if (hasProtoKey({ ...rstate, stash: 0, limbo: 0, txt: 0 }) || hasProtoKey({ ...rdoc, [this.S.parents]: 0 }, -1) || hasProtoKey([rstate.limbo, rstate.txt, own], -2) || hasProtoKey([rstate.stash, kids], -3)) return res;
    const good = this.goodSnapshot(rdoc, rstate);
    if (!good) return res;
    [rdoc, rstate] = good;
    if (isClock(rstate.lamport)) this.witness(rstate.lamport);
    for (const r of [
      ...[rstate.births, rstate.tombs, rstate.regs].flatMap((m) => Object.values(m)),
      ...Object.values(rstate.pos).map((e) => e.r),
      ...Object.values(rstate.txt ?? {}).map((t) => t.sd)
    ])
      if (r[0] <= CLOCK_FREE) this.witness(r[0]);
    for (const [a, s] of Object.entries(rstate.vv ?? {})) {
      if ((this.vv[a] ?? 0) < s) {
        this.vv[a] = s;
        if (a === this.actor) this.seq = s;
        this.gap[a] = (this.gap[a] ?? []).filter((o) => o.s > s);
        res.changed = true;
      }
    }
    const rebirths = [];
    for (const [id, r] of Object.entries(rstate.births ?? {})) {
      if (!this.births[id] || regNewer(r, this.births[id])) {
        this.births[id] = clone(r);
        rebirths.push(id);
      }
    }
    for (const [id, r] of Object.entries(rstate.tombs ?? {})) {
      if (!this.tombs[id] || regNewer(r, this.tombs[id])) {
        this.tombs[id] = clone(r);
        if (this.dead(id)) {
          const g = this.txt[id];
          if (g && cmpReg(r, g.sd) > 0) delete this.txt[id];
          const lb = this.limbo[id];
          if (lb) this.stashNode(lb, id);
          delete this.limbo[id];
        }
        res.changed = true;
      }
    }
    for (const [id, rp] of Object.entries(rstate.pos ?? {})) {
      const cur = this.pos[id];
      if (!cur || regNewer(rp.r, cur.r)) {
        this.pos[id] = clone(rp);
        res.changed = true;
        res.structure = true;
      }
    }
    for (let i = P(this.S, doc).length - 1; i >= 0; i--) {
      const sl = P(this.S, doc)[i];
      if (this.dead(sl.id)) {
        P(this.S, doc).splice(i, 1);
        this.stashNode(sl, sl.id);
        for (const el of C(this.S, sl)) {
          const k = elKey(sl.id, el.id);
          if (!this.dead(k)) this.limbo[k] = el;
          else this.stashNode(el, k);
        }
        res.structure = true;
        res.changed = true;
      } else {
        for (let j = C(this.S, sl).length - 1; j >= 0; j--) {
          const k = elKey(sl.id, C(this.S, sl)[j].id);
          if (this.dead(k)) {
            this.stashNode(C(this.S, sl)[j], k);
            C(this.S, sl).splice(j, 1);
            res.structure = true;
            res.changed = true;
          }
        }
      }
    }
    for (const id of Object.keys(this.limbo)) {
      if (this.dead(id)) {
        this.stashNode(this.limbo[id], id);
        delete this.limbo[id];
      }
    }
    const rEls = /* @__PURE__ */ new Map();
    P(this.S, rdoc).forEach((s) => C(this.S, s).forEach((e) => rEls.set(elKey(s.id, e.id), e)));
    for (const [key, el] of Object.entries(rstate.limbo ?? {})) if (!rEls.has(key)) rEls.set(key, el);
    for (const sl of P(this.S, rdoc)) {
      if (this.dead(sl.id) || this.findSlide(doc, sl.id)) continue;
      const copy = clone(sl);
      setC(this.S, copy, C(this.S, copy).filter((e) => !this.dead(elKey(sl.id, e.id))).map((e) => {
        const lb = this.limbo[elKey(sl.id, e.id)];
        if (lb) {
          delete this.limbo[elKey(sl.id, e.id)];
          return lb;
        }
        return e;
      }));
      P(this.S, doc).push(copy);
      res.changed = true;
      res.structure = true;
    }
    for (const [key, el] of rEls) {
      if (this.dead(key) || this.findEl(doc, key)) continue;
      const p = this.pos[key]?.p;
      const host = p ? this.findSlide(doc, p) : void 0;
      if (host && !this.dead(host.id)) C(this.S, host).push(clone(el));
      else this.limbo[key] = clone(el);
      res.changed = true;
      res.structure = true;
    }
    const rSlides = new Map(P(this.S, rdoc).map((s) => [s.id, s]));
    const rNode = (id) => id === DOC_NODE ? rdoc : rSlides.get(id) ?? rEls.get(id);
    const lNode = (id) => id === DOC_NODE ? doc : this.findSlide(doc, id) ?? this.findEl(doc, id);
    for (const id of rebirths) {
      if (id === DOC_NODE || this.dead(id)) continue;
      const src = rNode(id);
      const dst = lNode(id);
      if (!src || !dst) continue;
      const isSlide = rSlides.has(id) || !!this.findSlide(doc, id);
      this.assignNode(dst, src, id, this.births[id], isSlide ? this.S.children === null ? ["id"] : ["id", this.S.children] : ["id"]);
      res.changed = true;
      if (isSlide) res.structure = true;
    }
    for (const [rk, rr] of Object.entries(rstate.regs ?? {})) {
      const sp = rk.indexOf(" ");
      const nodeId = rk.slice(0, sp);
      const key = rk.slice(sp + 1);
      if (nodeId === DOC_NODE && this.ignoreInboundDocKey(this.docField(key))) continue;
      if (!regNewer(rr, this.regs[rk])) continue;
      this.regs[rk] = clone(rr);
      if (nodeId !== DOC_NODE) {
        const b = this.births[nodeId];
        if (b && !regNewer(rr, b)) continue;
      }
      if (nodeId !== DOC_NODE && this.dead(nodeId)) {
        const src2 = rNode(nodeId);
        const rstash = rstate.stash?.[nodeId]?.[key];
        if (src2 && src2[key] !== void 0)
          (this.stash[nodeId] ??= {})[key] = { v: clone(src2[key]), r: clone(rr) };
        else if (isStamp(rstash?.r)) (this.stash[nodeId] ??= {})[key] = clone(rstash);
        continue;
      }
      const src = rNode(nodeId);
      const dst = lNode(nodeId);
      if (!src || !dst) continue;
      if (key === this.S.text) {
        const gen = this.txt[nodeId];
        if (gen && cmpReg(rr, gen.sd) < 0) continue;
        if (gen) delete this.txt[nodeId];
      }
      const mk = nodeId === DOC_NODE ? this.mapKey(key) : void 0;
      if (mk) {
        const [field, ak] = mk;
        const rm = rdoc[field] ?? {};
        const lm = doc[field] ??= {};
        if (rm[ak] === void 0) delete lm[ak];
        else lm[ak] = clone(rm[ak]);
      } else if (src[key] === void 0) delete dst[key];
      else dst[key] = clone(src[key]);
      res.changed = true;
      if (nodeId === DOC_NODE || rSlides.has(nodeId)) res.structure = true;
    }
    for (const el of Object.keys(this.txt)) {
      const b = this.births[el];
      const rr = this.regs[`${el} ${this.S.text}`];
      if (b && this.txt[el].sd[0] < b[0] || rr && cmpReg(this.txt[el].sd, rr) < 0)
        delete this.txt[el];
    }
    for (const [el, rt] of Object.entries(rstate.txt ?? {})) {
      if (this.dead(el)) continue;
      const b = this.births[el];
      if (b && rt.sd[0] < b[0]) continue;
      const rr = this.regs[`${el} ${this.S.text}`];
      if (rr && cmpReg(rt.sd, rr) < 0) continue;
      const lt = this.txt[el];
      const c = lt ? cmpReg(rt.sd, lt.sd) : 1;
      if (c > 0) this.txt[el] = clone(rt);
      else if (c === 0) mergeToks(lt, rt);
      else continue;
      const node = this.findNode(doc, el);
      if (node && this.S.text in node) node[this.S.text] = materialize(this.txt[el]);
      res.changed = true;
    }
    if (res.structure) this.rematerialize(doc);
    return res;
  }
  /** ops from our log that this version vector is missing (peer catch-up) */
  missingFor(log, vv) {
    return log.filter((o) => o.s > (vv[o.a] ?? 0));
  }
};
var cmpReg = (x, y) => x[0] - y[0] || (x[1] < y[1] ? -1 : x[1] > y[1] ? 1 : 0);
function contentHash(s) {
  let h = 2166136261;
  for (let i = 0; i < s.length; i++) {
    h ^= s.charCodeAt(i);
    h = Math.imul(h, 16777619);
  }
  return "h" + (h >>> 0).toString(36);
}
function tokenize(html) {
  const out = [];
  let i = 0;
  while (i < html.length) {
    const c = html[i];
    if (c === "<") {
      const j = html.indexOf(">", i);
      if (j >= 0) {
        out.push(html.slice(i, j + 1));
        i = j + 1;
        continue;
      }
    }
    if (c === "&") {
      const j = html.indexOf(";", i);
      if (j >= 0 && j - i <= 10) {
        out.push(html.slice(i, j + 1));
        i = j + 1;
        continue;
      }
    }
    out.push(c);
    i++;
  }
  return out;
}
function seedTokens(sd, html) {
  return tokenize(html).map((t, i) => ({ id: `s${sd[0]}.${sd[1]}.${i}`, t }));
}
function materialize(st) {
  let out = "";
  for (const t of st.toks) if (!t.d) out += t.t;
  return out;
}
function tokCmp(x, y) {
  const px = x.split(".");
  const py = y.split(".");
  const lx = parseInt(px[0].replace(/^s/, ""), 10);
  const ly = parseInt(py[0].replace(/^s/, ""), 10);
  if (lx !== ly) return lx - ly;
  if (px[1] !== py[1]) return px[1] < py[1] ? -1 : 1;
  return parseInt(px[2], 10) - parseInt(py[2], 10);
}
function applyTxtToState(st, op) {
  let changed = false;
  if (op.del) {
    const dead = new Set(op.del);
    for (const t of st.toks)
      if (dead.has(t.id)) {
        if (!t.d) changed = true;
        t.d = 1;
        dead.delete(t.id);
      }
    if (dead.size) {
      const before = (st.pd ?? []).length;
      st.pd = [.../* @__PURE__ */ new Set([...st.pd ?? [], ...dead])].sort();
      if (st.pd.length !== before) changed = true;
    }
  }
  for (const grp of op.ins ?? []) {
    let idx = 0;
    if (!grp.toks.length) continue;
    if (grp.at !== "^") {
      idx = st.toks.findIndex((t) => t.id === grp.at) + 1;
      if (idx === 0) continue;
    }
    if (st.toks.some((t) => t.id === `${op.l}.${op.a}.0`)) continue;
    changed = true;
    const newId = `${op.l}.${op.a}.0`;
    while (idx < st.toks.length && tokCmp(st.toks[idx].id, newId) > 0) idx++;
    const toks = grp.toks.map((t, i) => ({ id: `${op.l}.${op.a}.${i}`, t }));
    st.toks = idx === st.toks.length ? st.toks.concat(toks) : st.toks.slice(0, idx).concat(toks, st.toks.slice(idx));
    if (st.pd?.length) {
      const pend = new Set(st.pd);
      for (const t of toks)
        if (pend.has(t.id)) {
          t.d = 1;
          pend.delete(t.id);
        }
      if (pend.size) st.pd = [...pend].sort();
      else delete st.pd;
    }
  }
  return changed;
}
function mergeToks(dst, src) {
  const have = new Map(dst.toks.map((t, i) => [t.id, i]));
  for (let i = 0; i < src.toks.length; i++) {
    const t = src.toks[i];
    const at = have.get(t.id);
    if (at !== void 0) {
      if (t.d) dst.toks[at].d = 1;
      continue;
    }
    let anchorIdx = -1;
    for (let k = i - 1; k >= 0; k--) {
      const a = have.get(src.toks[k].id);
      if (a !== void 0) {
        anchorIdx = a;
        break;
      }
    }
    let idx = anchorIdx + 1;
    while (idx < dst.toks.length && tokCmp(dst.toks[idx].id, t.id) > 0) idx++;
    dst.toks.splice(idx, 0, { ...t });
    have.clear();
    dst.toks.forEach((x, j) => have.set(x.id, j));
  }
  const pend = /* @__PURE__ */ new Set([...dst.pd ?? [], ...src.pd ?? []]);
  if (pend.size) {
    for (const t of dst.toks)
      if (pend.has(t.id)) {
        t.d = 1;
        pend.delete(t.id);
      }
  }
  if (pend.size) dst.pd = [...pend].sort();
  else delete dst.pd;
}
function longestIncreasing(keys) {
  const tails = [];
  const prev = new Array(keys.length).fill(-1);
  for (let i = 0; i < keys.length; i++) {
    let lo = 0;
    let hi = tails.length;
    while (lo < hi) {
      const mid = lo + hi >> 1;
      if (keys[tails[mid]] < keys[i]) lo = mid + 1;
      else hi = mid;
    }
    if (lo > 0) prev[i] = tails[lo - 1];
    tails[lo] = i;
  }
  const out = [];
  let k = tails.length ? tails[tails.length - 1] : -1;
  while (k >= 0) {
    out.push(k);
    k = prev[k];
  }
  return out.reverse();
}

// slides/src/docclass.ts
var SLIDES_FIELDS = {
  // identity — never synced, never adopted from a peer
  docId: "identity",
  // mode — file modes; a peer can never lock, unlock or template a deck
  readonly: "mode",
  template: "mode",
  // capability — every field under it is a bearer key
  collab: "capability",
  // content — the deck itself (the ones skipDoc also lists stay unsynced)
  format: "content",
  version: "content",
  modified: "content",
  title: "content",
  meta: "content",
  size: "content",
  theme: "content",
  present: "content",
  slides: "content",
  layouts: "content",
  fonts: "content",
  // the per-key maps
  assets: "content",
  blobs: "content"
};

// slides/src/sync/crdt.ts
var SLIDES_SHAPE = shape("slides", "elements", "html", [], SLIDES_FIELDS);
var SyncState = class extends SyncEngine {
  constructor(actor) {
    super(actor, SLIDES_SHAPE);
  }
};

// scripts/bento-edit.ts
var BLOCK_ID = ' id="bento-doc"';
var CLOSE = "</script>";
var EditRefused = class extends Error {
};
function block(html) {
  const at = html.indexOf(BLOCK_ID);
  if (at < 0 || html.indexOf(BLOCK_ID, at + 1) >= 0) throw new EditRefused("the file has no single #bento-doc block");
  const start = html.indexOf(">", at + BLOCK_ID.length) + 1;
  const end = html.indexOf(CLOSE, start);
  if (start <= 0 || end < 0) throw new EditRefused("the #bento-doc block is not closed");
  return { start, end, body: html.slice(start, end).trim() };
}
function readDoc(html) {
  const { body } = block(html);
  let doc;
  try {
    doc = JSON.parse(body);
  } catch {
    throw new EditRefused("the document block is not JSON");
  }
  if (doc && typeof doc === "object" && ("ct" in doc || doc.format === "bento/enc" || doc.enc)) throw new EditRefused("the body is encrypted or sealed; open it in Bento");
  if (!doc || doc.format !== "bento/slides") throw new EditRefused(`not a bento/slides document (${JSON.stringify(doc?.format)})`);
  return doc;
}
function extract(html) {
  const doc = readDoc(html);
  for (const k of FROM_LIVE) delete doc[k];
  return JSON.stringify(doc, null, 2) + "\n";
}
var actorId = () => {
  const b = randomBytes(8);
  return Array.from(b, (x) => (x % 36).toString(36)).join("");
};
function apply(html, edited, actor = actorId()) {
  const base = readDoc(html);
  if (base.readonly || base.collab?.role === "reader") throw new EditRefused("a read-only copy; edit the original deck instead");
  const next = JSON.parse(JSON.stringify(edited));
  if (!next || next.format !== "bento/slides" || !Array.isArray(next.slides)) throw new EditRefused("the edited JSON is not a bento/slides document");
  for (const k of FROM_LIVE) {
    if (base[k] !== void 0) next[k] = JSON.parse(JSON.stringify(base[k]));
    else delete next[k];
  }
  const sync = base.collab?.sync;
  const synced = !!(sync && typeof sync === "object" && sync.v === SYNC_V);
  let ops = [];
  if (synced) {
    const st = SyncState.fromJSON(actor, JSON.parse(JSON.stringify(sync)));
    const before = JSON.parse(JSON.stringify(base));
    ops = st.diff(before, next, { text: true });
    for (const o of ops) {
      if (o.op === "set" && o.k === "html") {
        throw new EditRefused(`the text of ${String(o.el ?? o.sl).replace("", "/")} can't be applied here: the file's text no longer matches its history (edited without this tool?), or the box's type changed. Edit it in Bento.`);
      }
      if (o.op === "txt") {
        const r = st.regs?.[`${o.el} html`];
        const loses = r && (o.sd[0] < r[0] || o.sd[0] === r[0] && o.sd[1] < r[1]);
        if (loses) throw new EditRefused(`the text of ${String(o.el).replace("", "/")} can't be changed outside Bento right now. Edit it in Bento.`);
      }
    }
    next.collab.sync = st.toJSON();
  }
  next.modified = (/* @__PURE__ */ new Date()).toISOString();
  const text = docText(next);
  const { start, end } = block(html);
  const out = html.slice(0, start) + "\n" + text.replace(/</g, "\\u003c").replace(/\u0000/g, "\uFFFD") + "\n" + html.slice(end);
  return { html: out, actor, ops: ops.length, textEdits: ops.filter((o) => o.op === "txt").length, synced };
}
var isMain = (() => {
  try {
    return !!process.argv[1] && import.meta.url === pathToFileURL(realpathSync(process.argv[1])).href;
  } catch {
    return false;
  }
})();
if (isMain) {
  const [cmd, file, json, ...rest] = process.argv.slice(2);
  try {
    if (cmd === "extract" && file) process.stdout.write(extract(readFileSync(file, "utf8")));
    else if (cmd === "apply" && file && json) {
      const o = rest.indexOf("--out");
      const out = o >= 0 ? rest[o + 1] : file;
      const r = apply(readFileSync(file, "utf8"), JSON.parse(readFileSync(json, "utf8")));
      writeFileSync(out, r.html);
      console.error(r.synced ? `wrote ${out}: ${r.ops} engine edits (${r.textEdits} to text) as ${r.actor}` : `wrote ${out} (the file has no sync state, so nothing to keep in step)`);
    } else {
      console.error("usage: bento-edit.ts extract <deck.bento.html>\n       bento-edit.ts apply <deck.bento.html> <doc.json> [--out <file>]");
      process.exit(64);
    }
  } catch (e) {
    if (e instanceof EditRefused) {
      console.error(`refused: ${e.message}`);
      process.exit(2);
    }
    throw e;
  }
}
export {
  EditRefused,
  apply,
  extract,
  readDoc
};
