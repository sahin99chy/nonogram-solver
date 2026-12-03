// v5b candidate: v4c with a bigger global extra budget and raised caps, so
// every unsolved puzzle effectively gets its full attempts. Fixes v4c's
// D-i010 starvation two ways at once: (a) attempt-3 cap 3500 -> 4500
// (seed 777 solves D-i010 at iter 3727, above v4c's cap), (b) global extra
// budget 8000 -> 17000 (v4c left D-i010's attempt 3 with only 1004 iters).
// 17000 covers the 2-hard-puzzle worst case (4000+4000+4500+4500 = 17000)
// while still bounding a pathological 3-hard-puzzle set. Attempt 2 seed 1
// cap 3500 -> 4000 (D-i009 solves at 3496; covers seed-1 solves to 4000).
// Phase 1: attempt 1 (beta 0.7, seed 12345, cap 4500) on every puzzle, as v4c.
// Phase 2/3 near-miss first (ascending dg). No dg gate (dg does not predict
// solvability). Stagnation early-abort KILLED by traj.mjs measurement:
// D-i009 seed-1 has a 2109-iter flat stretch before solving at 3496, and
// hopeless attempts keep improving dg late (A-i010 seed 777 improves at
// iter 3576, B-i008 seed 1 at 3094), so any safe window never fires.
// Wall: worst-case extra 17000 iters vs v4c's 8000; typical hard-set extra
// ~8500-11200. Measure on all sets before submitting.
import { readFileSync as a, writeFileSync as b, readdirSync as c, mkdirSync as d } from 'node:fs';
let I = process.env.MAKEFUN_INPUT_DIR || '/input', O = process.env.MAKEFUN_OUTPUT_DIR || '/output';
let X = 17000;
let PZ = [];
for (let id of c(I).sort()) {
  let t = a(I + '/' + id + '/puzzle.txt', 'utf8').trim().split('\n');
  let [W, H] = t[0].split(' ').map(Number);
  let q = l => l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number);
  let R = t.slice(1, 1 + H).map(q), C = t.slice(1 + H, 1 + H + W).map(q);
  let K = 0; for (let x of R) K = Math.max(K, x.length); for (let x of C) K = Math.max(K, x.length);
  let L = Math.max(W, H), S = (L + 1) * (K + 1);
  let N = W * H, r = new Float64Array(N), u = new Float64Array(N), p = new Uint8Array(N), v = new Uint8Array(N);
  let xr = new Float64Array(W), xc = new Float64Array(H), or = new Uint8Array(W), oc = new Uint8Array(H);
  let s, e;
  let rnd = () => (s |= 0, s = s + 0x6D2B79F5 | 0, e = Math.imul(s ^ s >>> 15, 1 | s), e = e + Math.imul(e ^ e >>> 7, 61 | e) ^ e, ((e ^ e >>> 14) >>> 0) / 4294967296);
  let A = new Float64Array(S), F = new Float64Array(L + 1);
  // project line x[0..n) with clue g into out (single-array DP)
  let pj = (x, n, g, out) => {
    let k = g.length, w = K + 1;
    A.fill(1 / 0, 0, (n + 1) * w); A[0] = 0;
    for (let i = 0; i < n; i++) F[i + 1] = F[i] + (1 - x[i]) * (1 - x[i]);
    for (let i = 1; i <= n; i++) {
      let c = x[i - 1] * x[i - 1], e = (i - 1) * w, f = i * w;
      for (let j = 0; j <= k; j++) {
        let y = A[e + j];
        if (j) { let l = g[j - 1], s = i - 1 - l; if (s >= 0) { let z = A[s * w + j - 1] + (F[i - 1] - F[s]); if (z < y) y = z; } }
        y += c;
        if (y < A[f + j]) A[f + j] = y;
      }
    }
    let l = g[k - 1], m = A[n * w + k], b = 0;
    if (k) { let z = A[(n - l) * w + k - 1] + (F[n] - F[n - l]); if (z < m) { m = z; b = 1; } }
    for (let t = 0; t < n; t++) out[t] = 0;
    let i = n, j = k;
    if (b) { for (let t = n - l; t < n; t++) out[t] = 1; i = n - l; j = k - 1; }
    while (i > 0) {
      let c = x[i - 1] * x[i - 1];
      if (A[i * w + j] === A[(i - 1) * w + j] + c) { out[i - 1] = 0; i--; }
      else { let l = g[j - 1]; for (let t = i - 1 - l; t < i - 1; t++) out[t] = 1; i = i - 1 - l; j--; }
    }
  };
  // One RRR attempt; returns iterations run. Updates p, v, and Z.done/Z.dg.
  let Z = { id, W, H, p, done: 0, dg: 0 };
  let done = 0, dg = 0;
  let att = (seed, cap) => {
    s = seed;
    for (let i = 0; i < N; i++) r[i] = u[i] = rnd();
    let it = 0;
    for (it = 0; it < cap && !done; it++) {
      for (let y = 0; y < H; y++) { for (let x = 0; x < W; x++) xr[x] = r[y * W + x]; pj(xr, W, R[y], or); for (let x = 0; x < W; x++) p[y * W + x] = or[x]; }
      for (let x = 0; x < W; x++) { for (let y = 0; y < H; y++) xc[y] = u[y * W + x]; pj(xc, H, C[x], oc); for (let y = 0; y < H; y++) v[y * W + x] = oc[y]; }
      let ag = 1;
      for (let i = 0; i < N; i++) if (p[i] !== v[i]) ag = 0;
      if (ag) done = 1;
      else for (let i = 0; i < N; i++) { let m = ((2 * p[i] - r[i]) + (2 * v[i] - u[i])) / 2; r[i] += .7 * (m - p[i]); u[i] += .7 * (m - v[i]); }
    }
    dg = 0; for (let i = 0; i < N; i++) if (p[i] !== v[i]) dg++;
    Z.done = done; Z.dg = dg;
    return it;
  };
  Z.att = att;
  att(12345, 4500);
  PZ.push(Z);
}
// Phase 2: extra attempts, near-miss first (ascending dg, puzzle order breaks ties).
let ord = PZ.filter(z => !z.done).sort((a, b) => (a.dg - b.dg) || (a.id < b.id ? -1 : 1));
for (let z of ord) { if (!X) break; if (z.done) continue; let cap = Math.min(4000, X); X -= z.att(1, cap); }
for (let z of ord) { if (!X) break; if (z.done) continue; let cap = Math.min(4500, X); X -= z.att(777, cap); }
for (let z of PZ) {
  let o = '';
  for (let y = 0; y < z.H; y++) { for (let x = 0; x < z.W; x++) o += z.p[y * z.W + x] ? '#' : '.'; o += '\n'; }
  d(O + '/' + z.id, { recursive: true });
  b(O + '/' + z.id + '/solution.txt', o);
}
