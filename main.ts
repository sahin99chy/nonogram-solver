// Nonogram solver: exact line solving (forward/backward dynamic programming) to
// a fixed point, targeted probing, then depth-first search. Deterministic by
// construction: no clock, no randomness, no environment input. The search is
// bounded by work (line solves) and node counts, never by time, so two runs
// write the same bytes. Every instance is answered in the stated format even
// when a budget runs out (the best partial grid, unknowns written empty).
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

type Clue = number[];

interface Puzzle {
  width: number;
  height: number;
  rows: Clue[];
  cols: Clue[];
}

// Scratch buffers for one line solve, reused across calls. Sized to the
// longest line and the longest clue of the puzzle.
interface LineScratch {
  F: Uint8Array;
  B: Uint8Array;
  pf: Int32Array;
  pe: Int32Array;
  diff: Int32Array;
  W: number;
}

function makeLineScratch(maxLen: number, maxClue: number): LineScratch {
  const W = maxLen + 1;
  return {
    F: new Uint8Array((maxClue + 1) * W),
    B: new Uint8Array((maxClue + 1) * W),
    pf: new Int32Array(W),
    pe: new Int32Array(W),
    diff: new Int32Array(W),
    W,
  };
}

/**
 * One line solved exactly. `st` holds the line's cells (UNKNOWN/FILLED/EMPTY),
 * `clue` its block lengths. Writes the cells every consistent placement agrees
 * on into `out` (already-set cells keep their value, still-ambiguous cells stay
 * UNKNOWN) and answers true, or false when no placement fits (contradiction).
 * Forward table F[j][i]: blocks 0..j-1 fit in cells [0, i). Backward table
 * B[j][i]: blocks j..k-1 fit in cells [i, L). A cell can be empty when some
 * split puts j blocks before it and the rest after it; it can be filled when
 * some block covers it with both sides fitting.
 */
function solveLine(st: Int8Array, clue: Clue, out: Int8Array, s: LineScratch): boolean {
  const L = st.length;
  const k = clue.length;
  const W = s.W;
  const F = s.F;
  const B = s.B;
  const pf = s.pf;
  const pe = s.pe;
  pf[0] = 0;
  pe[0] = 0;
  for (let i = 0; i < L; i++) {
    pf[i + 1] = pf[i] + (st[i] === FILLED ? 1 : 0);
    pe[i + 1] = pe[i] + (st[i] === EMPTY ? 1 : 0);
  }

  for (let i = 0; i <= L; i++) F[i] = pf[i] === 0 ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1]!;
    const row = j * W;
    const prev = (j - 1) * W;
    for (let i = 0; i <= L; i++) {
      let ok = 0;
      if (i > 0 && F[row + i - 1] === 1 && st[i - 1] !== FILLED) ok = 1;
      if (ok === 0) {
        const start = i - len;
        if (start >= 0 && pe[i] - pe[start] === 0) {
          if (j === 1) {
            if (F[start] === 1) ok = 1;
          } else if (start >= 1 && st[start - 1] !== FILLED && F[prev + start - 1] === 1) {
            ok = 1;
          }
        }
      }
      F[row + i] = ok;
    }
  }
  if (F[k * W + L] !== 1) return false;

  for (let i = 0; i <= L; i++) B[k * W + i] = pf[L] - pf[i] === 0 ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j]!;
    const row = j * W;
    const next = (j + 1) * W;
    for (let i = L; i >= 0; i--) {
      let ok = 0;
      if (i < L && st[i] !== FILLED && B[row + i + 1] === 1) ok = 1;
      if (ok === 0) {
        const e = i + len;
        if (e <= L && pe[e] - pe[i] === 0) {
          if (j === k - 1) {
            if (B[k * W + e] === 1) ok = 1;
          } else if (e < L && st[e] !== FILLED && B[next + e + 1] === 1) {
            ok = 1;
          }
        }
      }
      B[row + i] = ok;
    }
  }

  const diff = s.diff;
  diff.fill(0);
  for (let j = 0; j < k; j++) {
    const len = clue[j]!;
    const fRow = j * W;
    const bRow = (j + 1) * W;
    for (let start = 0; start + len <= L; start++) {
      if (pe[start + len] - pe[start] !== 0) continue;
      let left = 0;
      if (j === 0) left = F[start] === 1 ? 1 : 0;
      else if (start >= 1 && st[start - 1] !== FILLED && F[fRow + start - 1] === 1) left = 1;
      if (left === 0) continue;
      const e = start + len;
      let right = 0;
      if (j === k - 1) right = B[k * W + e] === 1 ? 1 : 0;
      else if (e < L && st[e] !== FILLED && B[bRow + e + 1] === 1) right = 1;
      if (right === 0) continue;
      diff[start]++;
      diff[e]--;
    }
  }

  let run = 0;
  for (let c = 0; c < L; c++) {
    run += diff[c];
    const canFill = run > 0;
    let canEmpty = false;
    if (st[c] !== FILLED) {
      for (let j = 0; j <= k; j++) {
        if (F[j * W + c] === 1 && B[j * W + c + 1] === 1) {
          canEmpty = true;
          break;
        }
      }
    }
    if (!canFill && !canEmpty) return false;
    if (st[c] === FILLED) out[c] = FILLED;
    else if (st[c] === EMPTY) out[c] = EMPTY;
    else out[c] = canFill && canEmpty ? UNKNOWN : canFill ? FILLED : EMPTY;
  }
  return true;
}

// The solver's per-puzzle state.
class Solver {
  puzzle: Puzzle;
  W: number;
  H: number;
  scratch: LineScratch;
  rowBuf: Int8Array;
  rowOut: Int8Array;
  colBuf: Int8Array;
  colOut: Int8Array;
  prevBuf: Int8Array;
  queue: Int32Array;
  inQueue: Uint8Array;
  nodes = 0;
  work = 0;
  exhausted = false;
  // Max work a single probe call may spend. Small puzzles lean on probing;
  // for big puzzles probing is near-useless, so cap it and save work for
  // branching instead of letting the root probe eat the whole budget.
  probeAllowance: number;
  // The puzzle's overall work budget; hitting it stops the whole search.
  totalWorkBudget = 0;

  constructor(puzzle: Puzzle) {
    this.puzzle = puzzle;
    this.W = puzzle.width;
    this.H = puzzle.height;
    let maxLen = Math.max(this.W, this.H);
    let maxClue = 0;
    for (const c of puzzle.rows) maxClue = Math.max(maxClue, c.length);
    for (const c of puzzle.cols) maxClue = Math.max(maxClue, c.length);
    this.scratch = makeLineScratch(maxLen, maxClue);
    this.rowBuf = new Int8Array(this.W);
    this.rowOut = new Int8Array(this.W);
    this.colBuf = new Int8Array(this.H);
    this.colOut = new Int8Array(this.H);
    this.prevBuf = new Int8Array(Math.max(this.W, this.H));
    this.queue = new Int32Array(2 * (this.W + this.H) + 16);
    this.inQueue = new Uint8Array(this.W + this.H);
    const cells = this.W * this.H;
    this.probeAllowance = cells <= 2600 ? 100000 : 3000;
  }

  // One line solve, counting the work.
  private line(grid: Int8Array, isRow: boolean, idx: number): boolean {
    const { width: W, height: H, rows, cols } = this.puzzle;
    this.work++;
    if (isRow) {
      for (let x = 0; x < W; x++) this.rowBuf[x] = grid[idx * W + x];
      if (!solveLine(this.rowBuf, rows[idx]!, this.rowOut, this.scratch)) return false;
      for (let x = 0; x < W; x++) grid[idx * W + x] = this.rowOut[x];
    } else {
      for (let y = 0; y < H; y++) this.colBuf[y] = grid[y * W + idx];
      if (!solveLine(this.colBuf, cols[idx]!, this.colOut, this.scratch)) return false;
      for (let y = 0; y < H; y++) grid[y * W + idx] = this.colOut[y];
    }
    return true;
  }

  // Line solving to a fixed point on `grid` (changed in place), driven by a
  // worklist of dirty lines. Answers 'solved', 'stuck' or 'contradiction'.
  // The caller passes the lines to start dirty (all of them by default).
  propagate(grid: Int8Array, dirtyRows?: Uint8Array, dirtyCols?: Uint8Array): string {
    const { width: W, height: H } = this.puzzle;
    const q = this.queue;
    const inQ = this.inQueue;
    inQ.fill(0);
    let qlen = 0;
    const push = (id: number): void => {
      if (inQ[id] === 0) {
        inQ[id] = 1;
        q[qlen++] = id;
      }
    };
    if (dirtyRows && dirtyCols) {
      for (let y = 0; y < H; y++) if (dirtyRows[y] === 1) push(y);
      for (let x = 0; x < W; x++) if (dirtyCols[x] === 1) push(H + x);
    } else {
      for (let y = 0; y < H; y++) push(y);
      for (let x = 0; x < W; x++) push(H + x);
    }
    let head = 0;
    while (head < qlen) {
      const id = q[head++]!;
      inQ[id] = 0;
      if (id < H) {
        const y = id;
        let unknown = 0;
        for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) unknown++;
        if (unknown === 0) continue;
        const before = this.prevBuf;
        for (let x = 0; x < W; x++) before[x] = grid[y * W + x];
        if (!this.line(grid, true, y)) return 'contradiction';
        for (let x = 0; x < W; x++) {
          if (grid[y * W + x] !== before[x]) push(H + x);
        }
      } else {
        const x = id - H;
        let unknown = 0;
        for (let y = 0; y < H; y++) if (grid[y * W + x] === UNKNOWN) unknown++;
        if (unknown === 0) continue;
        const before = this.prevBuf;
        for (let y = 0; y < H; y++) before[y] = grid[y * W + x];
        if (!this.line(grid, false, x)) return 'contradiction';
        for (let y = 0; y < H; y++) {
          if (grid[y * W + x] !== before[y]) push(y);
        }
      }
    }
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
    return this.verify(grid) ? 'solved' : 'contradiction';
  }

  // Whether a full grid satisfies every clue.
  verify(grid: Int8Array): boolean {
    const { width: W, height: H, rows, cols } = this.puzzle;
    for (let y = 0; y < H; y++) {
      if (!this.lineMatches(grid, y * W, 1, W, rows[y]!)) return false;
    }
    for (let x = 0; x < W; x++) {
      if (!this.lineMatches(grid, x, W, H, cols[x]!)) return false;
    }
    return true;
  }

  private lineMatches(grid: Int8Array, start: number, step: number, len: number, clue: Clue): boolean {
    let ci = 0;
    let run = 0;
    for (let i = 0; i < len; i++) {
      const v = grid[start + i * step]!;
      if (v === FILLED) run++;
      else if (run > 0) {
        if (ci >= clue.length || clue[ci] !== run) return false;
        ci++;
        run = 0;
      }
    }
    if (run > 0) {
      if (ci >= clue.length || clue[ci] !== run) return false;
      ci++;
    }
    return ci === clue.length;
  }

  // Unknown-cell counts per line, and the line with the fewest unknowns.
  private lineUnknowns(grid: Int8Array): { rowN: Int32Array; colN: Int32Array } {
    const { width: W, height: H } = this.puzzle;
    const rowN = new Int32Array(H);
    const colN = new Int32Array(W);
    for (let y = 0; y < H; y++) {
      let n = 0;
      for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) n++;
      rowN[y] = n;
    }
    for (let x = 0; x < W; x++) {
      let n = 0;
      for (let y = 0; y < H; y++) if (grid[y * W + x] === UNKNOWN) n++;
      colN[x] = n;
    }
    return { rowN, colN };
  }

  // The line (row or column) with the fewest unknown cells (>0), as
  // [isRow, index, unknownCount]. Deterministic: rows before columns, lowest
  // index first.
  fewestUnknownLine(grid: Int8Array): [boolean, number, number] {
    const { rowN, colN } = this.lineUnknowns(grid);
    const { width: W, height: H } = this.puzzle;
    let bestRow = -1;
    let bestRowN = Infinity;
    for (let y = 0; y < H; y++) {
      const n = rowN[y]!;
      if (n > 0 && n < bestRowN) {
        bestRowN = n;
        bestRow = y;
      }
    }
    let bestCol = -1;
    let bestColN = Infinity;
    for (let x = 0; x < W; x++) {
      const n = colN[x]!;
      if (n > 0 && n < bestColN) {
        bestColN = n;
        bestCol = x;
      }
    }
    if (bestRow >= 0 && bestRowN <= bestColN) return [true, bestRow, bestRowN];
    return [false, bestCol, bestColN];
  }

  // Full probing on `grid` (changed in place). Line solving, then every
  // unknown cell is tried both ways: a value that contradicts is ruled out
  // (the other trial's whole grid, with all its deductions, is taken over),
  // and the cells both trials agree on are set. Passes repeat while they
  // make progress. Cells are tried in order of their line's unknown count
  // (most constrained first), so the deductions that matter come early.
  // Answers 'solved', 'stuck' or 'contradiction'. Stops when the work
  // budget is spent (sets exhausted).
  probe(grid: Int8Array, workBudget: number): string {
    const { width: W, height: H } = this.puzzle;
    for (let moved = true; moved; ) {
      moved = false;
      // Overall budget spent: stop the whole search.
      if (this.work > this.totalWorkBudget) {
        this.exhausted = true;
        return 'stuck';
      }
      // This probe call's allowance spent: stop probing, let the caller
      // branch, but do NOT mark the search exhausted.
      if (this.work > workBudget) return 'stuck';
      const status = this.propagate(grid);
      if (status !== 'stuck') return status;
      const { rowN, colN } = this.lineUnknowns(grid);
      const cells: number[] = [];
      for (let i = 0; i < grid.length; i++) {
        if (grid[i] === UNKNOWN) cells.push(i);
      }
      cells.sort((a, b) => {
        const ay = (a / W) | 0;
        const ax = a % W;
        const by = (b / W) | 0;
        const bx = b % W;
        const ka = Math.min(rowN[ay]!, colN[ax]!);
        const kb = Math.min(rowN[by]!, colN[bx]!);
        if (ka !== kb) return ka - kb;
        return a - b;
      });
      for (const cell of cells) {
        if (grid[cell] !== UNKNOWN) continue;
        if (this.work > this.totalWorkBudget) {
          this.exhausted = true;
          return 'stuck';
        }
        if (this.work > workBudget) return 'stuck';
        const results: { status: string; grid: Int8Array }[] = [];
        let solvedGrid: Int8Array | null = null;
        for (const v of [FILLED, EMPTY]) {
          const g = grid.slice();
          g[cell] = v;
          const dr = new Uint8Array(H);
          const dc = new Uint8Array(W);
          dr[(cell / W) | 0] = 1;
          dc[cell % W] = 1;
          const st = this.propagate(g, dr, dc);
          results.push({ status: st, grid: g });
          if (st === 'solved') solvedGrid = g;
        }
        if (solvedGrid !== null) {
          grid.set(solvedGrid);
          return 'solved';
        }
        const a = results[0]!;
        const b = results[1]!;
        if (a.status === 'contradiction' && b.status === 'contradiction') return 'contradiction';
        if (a.status === 'contradiction') {
          grid.set(b.grid);
          moved = true;
          continue;
        }
        if (b.status === 'contradiction') {
          grid.set(a.grid);
          moved = true;
          continue;
        }
        let changed = false;
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
            grid[i] = a.grid[i]!;
            changed = true;
          }
        }
        if (changed) moved = true;
      }
    }
    return 'stuck';
  }

  // Every placement of one line consistent with its clue and current cells,
  // each as a full line of cell values, up to `cap` placements. The order is
  // deterministic (block starts ascending). Answers the placements and whether
  // the cap cut the list short.
  enumPlacements(st: Int8Array, clue: Clue, cap: number): { list: Int8Array[]; hitCap: boolean } {
    const L = st.length;
    const k = clue.length;
    const pf = new Int32Array(L + 1);
    const pe = new Int32Array(L + 1);
    for (let i = 0; i < L; i++) {
      pf[i + 1] = pf[i] + (st[i] === FILLED ? 1 : 0);
      pe[i + 1] = pe[i] + (st[i] === EMPTY ? 1 : 0);
    }
    const noFilled = (a: number, b: number): boolean => pf[b] - pf[a] === 0;
    const noEmpty = (a: number, b: number): boolean => pe[b] - pe[a] === 0;
    const minNeed: number[] = new Array(k + 1).fill(0);
    for (let j = k - 1; j >= 0; j--) minNeed[j] = minNeed[j + 1]! + clue[j]! + (j < k - 1 ? 1 : 0);
    const list: Int8Array[] = [];
    let hitCap = false;
    const starts: number[] = new Array(k).fill(0);
    const place = (j: number, pos: number): void => {
      if (hitCap) return;
      if (j === k) {
        if (!noFilled(pos, L)) return;
        const line = new Int8Array(L).fill(EMPTY);
        for (let b = 0; b < k; b++) {
          const s = starts[b]!;
          for (let c = s; c < s + clue[b]!; c++) line[c] = FILLED;
        }
        list.push(line);
        if (list.length >= cap) hitCap = true;
        return;
      }
      const len = clue[j]!;
      const lastStart = L - minNeed[j]!;
      for (let s = pos; s <= lastStart; s++) {
        if (!noFilled(pos, s)) break;
        if (!noEmpty(s, s + len)) continue;
        if (j < k - 1 && (s + len >= L || st[s + len] === FILLED)) continue;
        starts[j] = s;
        place(j + 1, s + len + 1);
        if (hitCap) return;
      }
    };
    place(0, 0);
    return { list, hitCap };
  }

  // Depth-first search. Probing first, then branching on the most constrained
  // line: each of its placements in turn when there are few, else one cell
  // both ways. Returns the solved grid or null.
  dfs(grid: Int8Array, nodeBudget: number, workBudget: number): Int8Array | null {
    if (this.exhausted) return null;
    this.nodes++;
    if (this.nodes > nodeBudget) {
      this.exhausted = true;
      return null;
    }
    const probeBudget = Math.min(workBudget, this.work + this.probeAllowance);
    const status = this.probe(grid, probeBudget);
    if (this.exhausted) return null;
    if (status === 'contradiction') return null;
    if (status === 'solved') return grid;
    const [isRow, idx] = this.fewestUnknownLine(grid);
    if (idx < 0) return this.verify(grid) ? grid : null;
    const { width: W, height: H, rows, cols } = this.puzzle;
    const len = isRow ? W : H;
    const clue = isRow ? rows[idx]! : cols[idx]!;
    const st = new Int8Array(len);
    if (isRow) {
      for (let x = 0; x < W; x++) st[x] = grid[idx * W + x]!;
    } else {
      for (let y = 0; y < H; y++) st[y] = grid[y * W + idx]!;
    }
    const { list, hitCap } = this.enumPlacements(st, clue, 32);
    if (!hitCap && list.length > 0) {
      for (const placement of list) {
        const g = grid.slice();
        if (isRow) {
          for (let x = 0; x < W; x++) g[idx * W + x] = placement[x]!;
        } else {
          for (let y = 0; y < H; y++) g[y * W + idx] = placement[y]!;
        }
        const solved = this.dfs(g, nodeBudget, workBudget);
        if (solved !== null) return solved;
        if (this.exhausted) return null;
      }
      return null;
    }
    let cell = -1;
    for (let i = 0; i < len; i++) {
      if (st[i] === UNKNOWN) {
        cell = i;
        break;
      }
    }
    if (cell < 0) return null;
    for (const v of [FILLED, EMPTY]) {
      const g = grid.slice();
      if (isRow) g[idx * W + cell] = v;
      else g[cell * W + idx] = v;
      const solved = this.dfs(g, nodeBudget, workBudget);
      if (solved !== null) return solved;
      if (this.exhausted) return null;
    }
    return null;
  }

  // Solve with node and work budgets. Answers the solved grid, or the best
  // partial grid reached (for a valid-format fallback) when a budget runs out.
  solve(nodeBudget: number, workBudget: number): { grid: Int8Array; solved: boolean; nodes: number; work: number } {
    this.totalWorkBudget = workBudget;
    const start = new Int8Array(this.W * this.H);
    const solved = this.dfs(start, nodeBudget, workBudget);
    if (solved !== null) return { grid: solved, solved: true, nodes: this.nodes, work: this.work };
    const partial = new Int8Array(this.W * this.H);
    this.propagate(partial);
    return { grid: partial, solved: false, nodes: this.nodes, work: this.work };
  }
}

function readPuzzle(text: string): Puzzle {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0]!.split(' ').map(Number);
  const clue = (l: string): Clue => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = lines.slice(1, 1 + height!).map(clue);
  const cols = lines.slice(1 + height!, 1 + height! + width!).map(clue);
  return { width: width!, height: height!, rows, cols };
}

function gridText(puzzle: Puzzle, grid: Int8Array): string {
  const out: string[] = [];
  for (let y = 0; y < puzzle.height; y++) {
    let row = '';
    for (let x = 0; x < puzzle.width; x++) row += grid[y * puzzle.width + x] === FILLED ? '#' : '.';
    out.push(row);
  }
  return out.join('\n') + '\n';
}

// Budgets per puzzle, by size. Work is counted in line solves; nodes in
// search nodes. The small puzzles need little, the big ones get a bounded
// share so one hard puzzle cannot eat the whole set's wall.
function budgetsFor(puzzle: Puzzle): { nodes: number; work: number } {
  const cells = puzzle.width * puzzle.height;
  let nodes: number;
  let work: number;
  if (cells <= 700) {
    nodes = 20000;
    work = 300000;
  } else if (cells <= 1200) {
    nodes = 20000;
    work = 600000;
  } else if (cells <= 2600) {
    nodes = 10000;
    work = 500000;
  } else {
    nodes = 5000;
    work = 40000;
  }
  return { nodes, work };
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const puzzle = readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const solver = new Solver(puzzle);
  const { nodes, work } = budgetsFor(puzzle);
  const { grid } = solver.solve(nodes, work);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(puzzle, grid));
}
