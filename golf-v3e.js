// v3e candidate: v3d (single-array projection) + dg-gated attempt 2.
// After attempt 1, if the final row/col disagreement count dg >= 100
// (deep plateau; measured 342/406 on A-i010/B-i008) skip attempt 2 entirely,
// since a second RRR seed never solves a deep plateau. Near-misses (dg=2)
// still get attempt 2. Cuts the worst-case wall (set B) by ~8s.
import { readFileSync as a, writeFileSync as b, readdirSync as c, mkdirSync as d } from 'node:fs';
let I = process.env.MAKEFUN_INPUT_DIR || '/input', O = process.env.MAKEFUN_OUTPUT_DIR || '/output';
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
  let done = 0;
  for (let at = 0; at < 2 && !done; at++) {
    s = at ? 1 : 12345;
    let cap = at ? 2500 : 4500;
    for (let i = 0; i < N; i++) r[i] = u[i] = rnd();
    for (let it = 0; it < cap && !done; it++) {
      for (let y = 0; y < H; y++) { for (let x = 0; x < W; x++) xr[x] = r[y * W + x]; pj(xr, W, R[y], or); for (let x = 0; x < W; x++) p[y * W + x] = or[x]; }
      for (let x = 0; x < W; x++) { for (let y = 0; y < H; y++) xc[y] = u[y * W + x]; pj(xc, H, C[x], oc); for (let y = 0; y < H; y++) v[y * W + x] = oc[y]; }
      let ag = 1;
      for (let i = 0; i < N; i++) if (p[i] !== v[i]) ag = 0;
      if (ag) done = 1;
      else for (let i = 0; i < N; i++) { let m = ((2 * p[i] - r[i]) + (2 * v[i] - u[i])) / 2; r[i] += .7 * (m - p[i]); u[i] += .7 * (m - v[i]); }
    }
    if (!done) {
      let dg = 0;
      for (let i = 0; i < N; i++) if (p[i] !== v[i]) dg++;
      if (dg >= 100) break;
    }
  }
  let o = '';
  for (let y = 0; y < H; y++) { for (let x = 0; x < W; x++) o += p[y * W + x] ? '#' : '.'; o += '\n'; }
  d(O + '/' + id, { recursive: true });
  b(O + '/' + id + '/solution.txt', o);
}
