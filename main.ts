// Nonogram solver: DP line propagation for preprocessing, then a CDCL SAT solver
// over an order encoding of every line, under a global wall-clock budget.
// Plain JS syntax so it runs as main.ts on any Node 22 (with or without type stripping).
const fs = require('fs');
const path = require('path');

const T0 = Date.now();
const BUDGET = +(process.env.NONO_BUDGET || 52000); // ms; hard limit is 60s for everything
const IN = process.env.MAKEFUN_INPUT_DIR || '/input';
const OUT = process.env.MAKEFUN_OUTPUT_DIR || '/output';
const DBG = !!process.env.DBG;
// explicit GC between puzzles keeps RSS well under the 512MB limit
let gc = () => {};
try { require('v8').setFlagsFromString('--expose-gc'); gc = require('vm').runInNewContext('gc'); } catch (e) {}

function parse(txt) {
  const ls = txt.split(/\r?\n/);
  const [W, H] = ls[0].trim().split(/\s+/).map(Number);
  const clues = [];
  for (let i = 1; i <= H + W; i++) {
    const t = (ls[i] || '').trim();
    clues.push(Int32Array.from(t === '' ? [] : t.split(/\s+/).map(Number).filter((x) => x > 0)));
  }
  return { W, H, clues };
}

// ---------- line solver: F/R reachability DP, fixpoint over a dirty-line queue ----------
// g: Int8Array, -1 unknown, 0 empty, 1 filled. Returns false on contradiction.
function lineFixpoint(P, g) {
  const { W, H, clues } = P;
  const NL = H + W, M = Math.max(W, H) + 2;
  let maxK = 0;
  for (const c of clues) maxK = Math.max(maxK, c.length);
  const ln = new Int8Array(M), emp = new Int32Array(M), fil = new Int32Array(M), diff = new Int32Array(M);
  const F = new Uint8Array((maxK + 2) * M), R = new Uint8Array((maxK + 2) * M);
  const queue = [], inQ = new Uint8Array(NL).fill(1);
  for (let L = 0; L < NL; L++) queue.push(L);
  while (queue.length) {
    const L = queue.shift(); inQ[L] = 0;
    const n = L < H ? W : H, st = L < H ? L * W : L - H, sp = L < H ? 1 : W;
    const cl = clues[L], k = cl.length, W1 = n + 1;
    for (let i = 0, p = st; i < n; i++, p += sp) {
      const v = g[p]; ln[i] = v;
      emp[i + 1] = emp[i] + (v === 0 ? 1 : 0);
      fil[i + 1] = fil[i] + (v === 1 ? 1 : 0);
    }
    // F[j][i]: blocks 0..j-1 fit in cells [0,i);  R[j][i]: blocks j..k-1 fit in [i,n)
    for (let i = 0; i <= n; i++) F[i] = fil[i] === 0 ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const B = cl[j - 1], b = j * W1, pv = b - W1;
      F[b] = 0;
      for (let i = 1; i <= n; i++) {
        let v = ln[i - 1] !== 1 && F[b + i - 1] === 1;
        const p = i - B;
        if (!v && p >= 0 && emp[i] === emp[p]) v = p === 0 ? F[pv] === 1 : ln[p - 1] !== 1 && F[pv + p - 1] === 1;
        F[b + i] = v ? 1 : 0;
      }
    }
    for (let i = 0; i <= n; i++) R[k * W1 + i] = fil[n] === fil[i] ? 1 : 0;
    for (let j = k - 1; j >= 0; j--) {
      const B = cl[j], b = j * W1, nx = b + W1;
      R[b + n] = 0;
      for (let i = n - 1; i >= 0; i--) {
        let v = ln[i] !== 1 && R[b + i + 1] === 1;
        const e = i + B;
        if (!v && e <= n && emp[e] === emp[i]) v = e === n ? R[nx + n] === 1 : ln[e] !== 1 && R[nx + e + 1] === 1;
        R[b + i] = v ? 1 : 0;
      }
    }
    if (!R[0]) return false;
    diff.fill(0);
    for (let j = 0; j < k; j++) {
      const B = cl[j], b = j * W1, nx = b + W1;
      for (let p = 0, e = B; e <= n; p++, e++) {
        if (emp[e] !== emp[p]) continue;
        if (p === 0 ? !F[b] : ln[p - 1] === 1 || !F[b + p - 1]) continue;
        if (e === n ? !R[nx + n] : ln[e] === 1 || !R[nx + e + 1]) continue;
        diff[p]++; diff[e]--;
      }
    }
    let run = 0;
    for (let i = 0, p = st; i < n; i++, p += sp) {
      run += diff[i];
      if (ln[i] >= 0) continue;
      let ce = false;
      for (let j = 0, o = i; j <= k; j++, o += W1) if (F[o] && R[o + 1]) { ce = true; break; }
      const cf = run > 0;
      if (cf === ce) { if (!cf) return false; continue; }
      g[p] = cf ? 1 : 0;
      const X = L < H ? H + i : i;
      if (!inQ[X]) { inQ[X] = 1; queue.push(X); }
    }
  }
  return true;
}

// Per-cell fill probability: mean of row and column placement-count marginals.
function marginals(P) {
  const { W, H, clues } = P;
  const pr = new Float64Array(W * H);
  for (let L = 0; L < H + W; L++) {
    const n = L < H ? W : H, cl = clues[L], k = cl.length, W1 = n + 1;
    const fw = new Float64Array((k + 1) * W1), bw = new Float64Array((k + 1) * W1), cov = new Float64Array(n + 1);
    for (let i = 0; i <= n; i++) { fw[i] = 1; bw[k * W1 + i] = 1; }
    for (let j = 1; j <= k; j++) for (let i = 1; i <= n; i++) {
      const p = i - cl[j - 1];
      fw[j * W1 + i] = fw[j * W1 + i - 1] + (p > 0 ? fw[(j - 1) * W1 + p - 1] : p === 0 && j === 1 ? 1 : 0);
    }
    for (let j = k - 1; j >= 0; j--) for (let i = n - 1; i >= 0; i--) {
      const e = i + cl[j];
      bw[j * W1 + i] = bw[j * W1 + i + 1] + (e <= n ? bw[(j + 1) * W1 + Math.min(n, e + 1)] : 0);
    }
    for (let j = 0; j < k; j++) for (let p = 0; p + cl[j] <= n; p++) {
      const w = (p === 0 ? (j === 0 ? 1 : 0) : fw[j * W1 + p - 1]) * bw[(j + 1) * W1 + Math.min(n, p + cl[j] + 1)];
      cov[p] += w; cov[p + cl[j]] -= w;
    }
    let run = 0;
    for (let i = 0; i < n; i++) { run += cov[i]; pr[L < H ? L * W + i : i * W + (L - H)] += run / bw[0] / 2; }
  }
  return pr;
}

// ---------- CDCL SAT solver ----------
// Literal of var v: 2v (true) / 2v+1 (false). Clause arena: [size, lbd, flags, lits...].
// reason[v]: -1 none, >=0 clause ref, <=-2 binary clause whose other literal is -r-2.
function makeSAT() {
  let nv = 0, ok = true;
  let mem = new Int32Array(1 << 20), top = 0;
  let val, level, reason, act, phase, seen, hpos, heap, trail, stamp, wsz;
  let hsize = 0, tsz = 0, qhead = 0, varInc = 1, varDecay = 0.8;
  const wl = [], bins = [], lim = [], learnts = [], stack = [], toclear = [], out = [];
  let confA = 0, confB = 0, conflicts = 0, stampN = 0;
  // glucose-style restart state
  const LQ = 50, lq = new Int32Array(LQ);
  let lqn = 0, lqi = 0, lqsum = 0, lbdTotal = 0, nextReduce = 2000;
  const TQ = 5000, tq = new Int32Array(TQ);
  let tqn = 0, tqi = 0, tqsum = 0;

  function init() {
    val = new Int8Array(2 * nv); level = new Int32Array(nv); reason = new Int32Array(nv).fill(-1);
    act = new Float64Array(nv); phase = new Uint8Array(nv).fill(1); seen = new Uint8Array(nv);
    hpos = new Int32Array(nv).fill(-1); heap = new Int32Array(nv); trail = new Int32Array(nv); stamp = new Int32Array(nv + 1);
    wsz = new Int32Array(2 * nv);
    for (let i = 0; i < 2 * nv; i++) { wl.push([]); bins.push([]); }
    for (let v = 0; v < nv; v++) heapInsert(v);
  }
  function hUp(i) {
    const v = heap[i], a = act[v];
    while (i > 0) { const p = (i - 1) >> 1, u = heap[p]; if (act[u] >= a) break; heap[i] = u; hpos[u] = i; i = p; }
    heap[i] = v; hpos[v] = i;
  }
  function hDown(i) {
    const v = heap[i], a = act[v];
    for (;;) {
      let c = 2 * i + 1;
      if (c >= hsize) break;
      if (c + 1 < hsize && act[heap[c + 1]] > act[heap[c]]) c++;
      if (act[heap[c]] <= a) break;
      heap[i] = heap[c]; hpos[heap[i]] = i; i = c;
    }
    heap[i] = v; hpos[v] = i;
  }
  function heapInsert(v) { if (hpos[v] < 0) { heap[hsize] = v; hpos[v] = hsize; hUp(hsize++); } }
  function bump(v) {
    if ((act[v] += varInc) > 1e100) { for (let i = 0; i < nv; i++) act[i] *= 1e-100; varInc *= 1e-100; }
    if (hpos[v] >= 0) hUp(hpos[v]);
  }
  function assign(l, r) {
    val[l] = 1; val[l ^ 1] = -1;
    const v = l >> 1;
    level[v] = lim.length; reason[v] = r; trail[tsz++] = l;
  }
  // watch lists are [clause, blocker] pairs; arrays never shrink, wsz holds the live length
  function watch(l, c, b) {
    const w = wl[l], s = wsz[l];
    w[s] = c; w[s + 1] = b; wsz[l] = s + 2;
  }
  function alloc(lits, lbd, flags) {
    const need = top + lits.length + 3;
    if (need > mem.length) { const m = new Int32Array(Math.max(need, mem.length * 2)); m.set(mem); mem = m; }
    const c = top;
    mem[c] = lits.length; mem[c + 1] = lbd; mem[c + 2] = flags;
    for (let i = 0; i < lits.length; i++) mem[c + 3 + i] = lits[i];
    top = need;
    watch(lits[0], c, lits[1]); watch(lits[1], c, lits[0]);
    return c;
  }
  // constants -1 (TRUE) and -2 (FALSE) are simplified away
  function addClause(lits) {
    if (!ok) return;
    const c = [];
    for (const l of lits) {
      if (l === -1 || c.includes(l ^ 1) || val[l] === 1) return;
      if (l !== -2 && val[l] === 0 && !c.includes(l)) c.push(l);
    }
    if (c.length === 0) ok = false;
    else if (c.length === 1) { assign(c[0], -1); if (propagate() !== -1) ok = false; }
    else if (c.length === 2) { bins[c[0]].push(c[1]); bins[c[1]].push(c[0]); }
    else alloc(c, 0, 0);
  }
  // returns -1 if no conflict, -2 for a binary conflict (confA, confB), else conflicting clause ref
  function propagate() {
    while (qhead < tsz) {
      const fl = trail[qhead++] ^ 1;
      const bl = bins[fl];
      for (let i = 0; i < bl.length; i++) {
        const o = bl[i], vo = val[o];
        if (vo === 1) continue;
        if (vo === -1) { confA = fl; confB = o; return -2; }
        assign(o, -2 - fl);
      }
      const ws = wl[fl], n = wsz[fl];
      let i = 0, j = 0;
      next: while (i < n) {
        const c = ws[i], b = ws[i + 1];
        i += 2;
        if (val[b] === 1) { ws[j++] = c; ws[j++] = b; continue; }
        if (mem[c + 2] & 2) continue;
        const o = c + 3, s = mem[c];
        if (mem[o] === fl) { mem[o] = mem[o + 1]; mem[o + 1] = fl; }
        const f = mem[o];
        if (f !== b && val[f] === 1) { ws[j++] = c; ws[j++] = f; continue; }
        for (let k = 2; k < s; k++) {
          const l = mem[o + k];
          if (val[l] !== -1) { mem[o + 1] = l; mem[o + k] = fl; watch(l, c, f); continue next; }
        }
        ws[j++] = c; ws[j++] = f;
        if (val[f] === -1) { while (i < n) ws[j++] = ws[i++]; wsz[fl] = j; return c; }
        assign(f, c);
      }
      wsz[fl] = j;
    }
    return -1;
  }
  function cancel(lv) {
    if (lim.length <= lv) return;
    const t = lim[lv];
    for (let i = tsz - 1; i >= t; i--) {
      const l = trail[i], v = l >> 1;
      val[l] = 0; val[l ^ 1] = 0; phase[v] = l & 1;
      heapInsert(v);
    }
    tsz = qhead = t; lim.length = lv;
  }
  const absLv = (v) => 1 << (level[v] & 31);
  function visit(q, dl) {
    const v = q >> 1;
    if (seen[v] || level[v] === 0) return 0;
    seen[v] = 1; bump(v);
    if (level[v] >= dl) return 1;
    out.push(q);
    return 0;
  }
  // is literal p (false, in learnt clause) implied by other learnt literals?
  function redundant(p, abs) {
    stack.length = 0; stack.push(p);
    const t0 = toclear.length;
    while (stack.length) {
      const q = stack.pop(), r = reason[q >> 1];
      const n = r >= 0 ? mem[r] : 1;
      for (let k = 0; k < n; k++) {
        const l = r >= 0 ? mem[r + 3 + k] : -r - 2, v = l >> 1;
        if (v === q >> 1 || seen[v] || level[v] === 0) continue;
        if (reason[v] !== -1 && (absLv(v) & abs)) { seen[v] = 1; stack.push(l); toclear.push(l); }
        else { for (let i = t0; i < toclear.length; i++) seen[toclear[i] >> 1] = 0; toclear.length = t0; return false; }
      }
    }
    return true;
  }
  function analyze(confl) {
    const dl = lim.length;
    out.length = 0; out.push(0);
    let pathC = 0, idx = tsz - 1, p = -1, r = confl;
    if (r === -2) pathC = visit(confA, dl) + visit(confB, dl);
    for (;;) {
      if (r >= 0) {
        const s = mem[r];
        for (let k = 0; k < s; k++) { const q = mem[r + 3 + k]; if (q !== p) pathC += visit(q, dl); }
      } else if (p >= 0) pathC += visit(-r - 2, dl);
      while (!seen[trail[idx] >> 1]) idx--;
      p = trail[idx--]; r = reason[p >> 1]; seen[p >> 1] = 0;
      if (--pathC <= 0) break;
    }
    out[0] = p ^ 1;
    let abs = 0;
    for (let i = 1; i < out.length; i++) abs |= absLv(out[i] >> 1);
    toclear.length = 0;
    let j = 1;
    for (let i = 1; i < out.length; i++) {
      const q = out[i];
      toclear.push(q);
      if (reason[q >> 1] === -1 || !redundant(q, abs)) out[j++] = q;
    }
    for (const q of toclear) seen[q >> 1] = 0;
    out.length = j;
    let bt = 0;
    if (j > 1) {
      let mi = 1;
      for (let i = 2; i < j; i++) if (level[out[i] >> 1] > level[out[mi] >> 1]) mi = i;
      const t = out[1]; out[1] = out[mi]; out[mi] = t; bt = level[out[1] >> 1];
    }
    stampN++;
    let lbd = 0;
    for (const q of out) { const lv = level[q >> 1]; if (stamp[lv] !== stampN) { stamp[lv] = stampN; lbd++; } }
    return [bt, lbd];
  }
  function reduceDB() {
    learnts.sort((a, b) => mem[b + 1] - mem[a + 1] || mem[b] - mem[a]);
    const half = learnts.length >> 1;
    let k = 0;
    for (let i = 0; i < learnts.length; i++) {
      const c = learnts[i], l0 = mem[c + 3];
      if (i < half && mem[c + 1] > 2 && !(val[l0] === 1 && reason[l0 >> 1] === c)) mem[c + 2] |= 2;
      else learnts[k++] = c;
    }
    learnts.length = k;
  }
  // true = SAT, false = UNSAT, null = deadline hit (state is kept; call again to resume)
  function solve(deadline) {
    if (!ok) return false;
    for (;;) {
      const confl = propagate();
      if (confl !== -1) {
        conflicts++;
        if (lim.length === 0) return (ok = false);
        const [bt, lbd] = analyze(confl);
        cancel(bt);
        if (out.length === 1) assign(out[0], -1);
        else if (out.length === 2) { bins[out[0]].push(out[1]); bins[out[1]].push(out[0]); assign(out[0], -2 - out[1]); }
        else { const c = alloc(out, lbd, 1); learnts.push(c); assign(out[0], c); }
        varInc /= varDecay;
        if (conflicts % 5000 === 0 && varDecay < 0.95) varDecay += 0.01;
        lbdTotal += lbd;
        if (lqn === LQ) lqsum -= lq[lqi]; else lqn++;
        lq[lqi] = lbd; lqsum += lbd; lqi = (lqi + 1) % LQ;
        // block restarts when the trail is unusually large (likely close to a model)
        if (tqn === TQ) tqsum -= tq[tqi]; else tqn++;
        tq[tqi] = tsz; tqsum += tsz; tqi = (tqi + 1) % TQ;
        if (conflicts > 10000 && lqn === LQ && tsz > 1.4 * tqsum / tqn) lqn = lqi = lqsum = 0;
        if ((conflicts & 127) === 0 && Date.now() > deadline) return null;
      } else {
        if (lqn === LQ && lqsum / LQ * 0.8 > lbdTotal / conflicts) { lqn = lqi = lqsum = 0; cancel(0); }
        if (conflicts >= nextReduce) { nextReduce = conflicts + 2000 + 300 * (learnts.length >> 10); reduceDB(); }
        let v = -1;
        while (hsize) {
          const u = heap[0];
          heap[0] = heap[--hsize]; hpos[heap[0]] = 0; hpos[u] = -1;
          if (hsize) hDown(0);
          if (val[2 * u] === 0) { v = u; break; }
        }
        if (v < 0) return true;
        lim.push(tsz);
        assign(2 * v + phase[v], -1);
      }
    }
  }
  return {
    newVars: (n) => (nv += n) - n, init, addClause, solve,
    setPhase: (v, f) => { phase[v] = f ? 0 : 1; },
    value: (v) => val[2 * v] === 1,
    stats: () => ({ nv, conflicts, learnts: learnts.length, mem: top }),
  };
}

// Order encoding: y(j,p) == "block j starts at >= p". Cell vars are 0..N-1.
function buildSAT(P, g) {
  const { W, H, clues } = P;
  const N = W * H, S = makeSAT();
  S.newVars(N);
  const lines = [];
  for (let L = 0; L < H + W; L++) {
    const n = L < H ? W : H, cl = clues[L], k = cl.length, es = [], base = [];
    let s = 0;
    for (let j = 0; j < k; j++) { es.push(s); s += cl[j] + 1; }
    const slack = n - s + 1;
    for (let j = 0; j < k; j++) base.push(S.newVars(slack));
    lines.push({ L, n, cl, k, es, base, slack });
  }
  S.init(); // VSIDS may branch on every variable (cells and block-start bounds)
  for (const { L, n, cl, k, es, base, slack } of lines) {
    const cell = (i) => 2 * (L < H ? L * W + i : i * W + (L - H));
    // literal for s_j >= p; constants -1 TRUE / -2 FALSE negate correctly with ^1
    const ge = (j, p) => (p <= es[j] ? -1 : p > es[j] + slack ? -2 : 2 * (base[j] + p - es[j] - 1));
    if (k === 0) { for (let i = 0; i < n; i++) S.addClause([cell(i) ^ 1]); continue; }
    for (let j = 0; j < k; j++) {
      for (let p = es[j] + 1; p <= es[j] + slack; p++) {
        S.addClause([ge(j, p + 1) ^ 1, ge(j, p)]);
        if (j + 1 < k) S.addClause([ge(j, p) ^ 1, ge(j + 1, p + cl[j] + 1)]);
      }
    }
    for (let c = 0; c < n; c++) {
      const x = cell(c);
      // block j covers c -> filled
      for (let j = 0; j < k; j++) if (c >= es[j] && c - cl[j] + 1 <= es[j] + slack) S.addClause([ge(j, c - cl[j] + 1) ^ 1, ge(j, c + 1), x]);
      // filled -> c lies in no gap
      S.addClause([x ^ 1, ge(0, c + 1) ^ 1]);
      for (let j = 0; j + 1 < k; j++) S.addClause([x ^ 1, ge(j, c - cl[j] + 1), ge(j + 1, c + 1) ^ 1]);
      S.addClause([x ^ 1, ge(k - 1, c - cl[k - 1] + 1)]);
    }
  }
  for (let i = 0; i < N; i++) if (g[i] >= 0) S.addClause([2 * i + (g[i] ? 0 : 1)]);
  // initial polarity: the value most placements of the row/column agree on
  const pr = marginals(P);
  for (let i = 0; i < N; i++) S.setPhase(i, pr[i] > 0.5);
  return S;
}

function verify(P, g) {
  const { W, H, clues } = P;
  for (let L = 0; L < H + W; L++) {
    const runs = [], n = L < H ? W : H;
    let r = 0;
    for (let i = 0; i < n; i++) {
      const v = L < H ? g[L * W + i] : g[i * W + (L - H)];
      if (v === 1) r++; else if (r) { runs.push(r); r = 0; }
    }
    if (r) runs.push(r);
    if (runs.join() !== clues[L].join()) return false;
  }
  return true;
}

function write(id, P, g) {
  const { W, H } = P;
  let s = '';
  for (let y = 0; y < H; y++) {
    for (let x = 0; x < W; x++) s += g && g[y * W + x] === 1 ? '#' : '.';
    s += '\n';
  }
  fs.mkdirSync(path.join(OUT, id), { recursive: true });
  fs.writeFileSync(path.join(OUT, id, 'solution.txt'), s);
}

function main() {
  const items = [];
  for (const id of fs.readdirSync(IN).sort()) {
    try {
      const P = parse(fs.readFileSync(path.join(IN, id, 'puzzle.txt'), 'utf8'));
      const g = new Int8Array(P.W * P.H).fill(-1);
      const ok = lineFixpoint(P, g);
      write(id, P, g);
      items.push({ id, P, g, ok, S: null, done: false, t: 0 });
    } catch (e) { if (DBG) console.error(id, e); }
  }
  items.sort((a, b) => a.P.W * a.P.H - b.P.W * b.P.H);
  // pass 0: equal share of the remaining time; later passes resume unsolved solvers
  for (let pass = 0; pass < 3; pass++) {
    const todo = items.filter((it) => !it.done && it.ok);
    for (let i = 0; i < todo.length; i++) {
      const it = todo[i], t = Date.now();
      const left = T0 + BUDGET - t;
      if (left < 50) break;
      // building a large instance costs ~0.5s; don't start one we cannot use
      if (!it.S && left < 1500 && it.P.W * it.P.H > 900) continue;
      const share = pass < 2 ? left / (todo.length - i) : left;
      let r = null;
      try {
        if (!it.S) it.S = buildSAT(it.P, it.g);
        r = it.S.solve(Math.min(T0 + BUDGET, t + share));
      } catch (e) {
        if (DBG) console.error(it.id, e);
        r = false;
      }
      it.t += Date.now() - t;
      if (r === true) {
        const sol = new Int8Array(it.P.W * it.P.H);
        for (let c = 0; c < sol.length; c++) sol[c] = it.S.value(c) ? 1 : 0;
        if (verify(it.P, sol)) { write(it.id, it.P, sol); it.done = true; }
      }
      if (r !== null) { it.S = null; if (!it.done) it.ok = false; }
      gc();
      // keep paused solvers (and their learnt clauses) only while memory is comfortable
      const mu = process.memoryUsage();
      if (it.S && (mu.rss > 280 << 20 || mu.heapUsed + mu.external > 120 << 20)) { it.S = null; gc(); }
      if (DBG) console.error(`pass ${pass} ${it.id} ${it.P.W}x${it.P.H} ${it.done ? 'solved' : 'unsolved'} ${it.t}ms rss=${process.memoryUsage().rss >> 20}MB`, it.S ? it.S.stats() : '');
    }
  }
  if (DBG) console.error(`solved ${items.filter((it) => it.done).length}/${items.length} total ${Date.now() - T0}ms`);
}

main();
