// Nonogram solver, written from scratch.
//
// Approach:
//  1. Exact line solving by dynamic programming: for one line (a row or a
//     column) against its clue, a forward table and a backward table tell
//     which cells can be filled / empty in some placement consistent with
//     the cells already known. Cells forced in every placement are fixed.
//  2. Constraint propagation: solved lines are queued; fixing a cell
//     re-queues its row and its column, until a fixed point.
//  3. Probing, as a worklist: trying both values of an unknown cell on
//     a scratch copy; a value that contradicts is ruled out. A cell is
//     only re-probed when a cell in its row or column changed, and a
//     child search node seeds its probe worklist only with the cells
//     woken by that node's changes.
//  4. Depth-first search: when propagation and probing stall, branch on
//     a whole line (the line with the fewest consistent placements) or,
//     failing that, on one unknown cell (filled first); propagate again,
//     backtrack on contradiction. The search is cut off by deterministic
//     work budgets (nodes and probe calls counted, never the wall clock),
//     per instance and for the whole set, so two runs write identical
//     bytes and one hard puzzle cannot eat the whole 60-second wall.
//  5. Every solution is verified against all row and column clues before
//     it is written out; an instance that exhausts its budget is answered
//     best-effort (propagated grid, unknowns empty) in the stated format.
//
// Only Node built-ins are used; no network, no clock, no randomness.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = -1;
const EMPTY = 0;
const FILLED = 1;

// Total search nodes allowed across the whole set (deterministic budget).
const TOTAL_NODE_BUDGET = 4000000;
// Per-instance work budgets (deterministic, work-counted, never the
// clock): an instance that needs more than this is left best-effort so
// one hard puzzle cannot eat the whole 60-second wall for the set.
// i005, the hardest small practice instance, needs 7 nodes and ~9,300
// probe calls; the caps below leave it 40x headroom.
const NODE_BUDGET_PER_INSTANCE = 300;
const PROBE_BUDGET_PER_INSTANCE = 30000;
let nodesUsed = 0;
let nodesAtInstanceStart = 0;
let probeCalls = 0;

// ---------------------------------------------------------------------------
// Parsing
// ---------------------------------------------------------------------------
function parsePuzzle(text) {
  const lines = text.split('\n');
  const parts = lines[0].trim().split(/\s+/);
  const width = Number(parts[0]);
  const height = Number(parts[1]);
  const clue = (s) => {
    const t = (s || '').trim();
    if (t === '' || t === '0') return [];
    return t.split(/\s+/).map(Number);
  };
  const rows = [];
  const cols = [];
  for (let y = 0; y < height; y++) rows.push(clue(lines[1 + y]));
  for (let x = 0; x < width; x++) cols.push(clue(lines[1 + height + x]));
  return { width, height, rows, cols };
}

// ---------------------------------------------------------------------------
// Exact line solver (dynamic programming, written from scratch).
// line: Int8Array of UNKNOWN/EMPTY/FILLED, length n.
// clue: array of block lengths.
// out:  Int8Array, same length; cells forced by every consistent placement
//       are written into out (FILLED/EMPTY), others left UNKNOWN.
// Returns false when no placement is consistent (contradiction).
// ---------------------------------------------------------------------------
// Scratch buffers reused by every solveLine call (single-threaded, no
// re-entrancy), so line solving allocates nothing. Sized for the largest
// line the competition draws (70 cells, at most 35 blocks).
const MAXN = 70;
const MAXK = 35;
const _emptyPref = new Int32Array(MAXN + 1);
const _fwd = new Uint8Array((MAXN + 1) * (MAXK + 1));
const _bwd = new Uint8Array((MAXN + 2) * (MAXK + 1));
const _canEmpty = new Uint8Array(MAXN);
const _canFill = new Uint8Array(MAXN);
const _diff = new Int32Array(MAXN + 1);

function solveLine(line, clue, out) {
  const n = line.length;
  const k = clue.length;

  // Prefix sums of known-empty cells, for O(1) "no empty in [a,b)" tests.
  const emptyPref = _emptyPref;
  for (let i = 0; i < n; i++) emptyPref[i + 1] = emptyPref[i] + (line[i] === EMPTY ? 1 : 0);

  // fwd[p*(k+1)+b]: first b blocks fit in the first p cells, with every cell
  // after the last placed block (inside those p cells) empty.
  const W = k + 1;
  const fwd = _fwd;
  fwd[0] = 1; // 0 blocks in 0 cells
  for (let b = 1; b <= k; b++) fwd[b] = 0; // >0 blocks in 0 cells: impossible
  for (let p = 1; p <= n; p++) {
    fwd[p * W] = (fwd[(p - 1) * W] === 1 && line[p - 1] !== FILLED) ? 1 : 0;
  }
  for (let b = 1; b <= k; b++) {
    const len = clue[b - 1];
    for (let p = 1; p <= n; p++) {
      let ok = 0;
      // Cell p-1 empty: first b blocks already fit in the first p-1 cells.
      if (fwd[(p - 1) * W + b] === 1 && line[p - 1] !== FILLED) ok = 1;
      // Block b-1 ends exactly at p-1 (starts at s = p - len).
      if (!ok) {
        const s = p - len;
        if (s >= 0 && emptyPref[p] - emptyPref[s] === 0) {
          if (s === 0) {
            if (b === 1) ok = 1;
          } else if (line[s - 1] !== FILLED && fwd[(s - 1) * W + b - 1] === 1) {
            ok = 1;
          }
        }
      }
      fwd[p * W + b] = ok;
    }
  }
  if (fwd[n * W + k] !== 1) return false;

  // bwd[p*(k+1)+b]: blocks b..k-1 fit in cells p..n-1, with every cell before
  // the first placed block (inside that suffix) empty.
  const bwd = _bwd;
  bwd[n * W + k] = 1; // no blocks left in an empty suffix
  for (let b = 0; b < k; b++) bwd[n * W + b] = 0; // blocks left in an empty suffix: impossible
  for (let p = n - 1; p >= 0; p--) {
    bwd[p * W + k] = (bwd[(p + 1) * W + k] === 1 && line[p] !== FILLED) ? 1 : 0;
  }
  for (let b = k - 1; b >= 0; b--) {
    const len = clue[b];
    for (let p = n - 1; p >= 0; p--) {
      let ok = 0;
      // Cell p empty: blocks b..k-1 already fit from p+1.
      if (line[p] !== FILLED && bwd[(p + 1) * W + b] === 1) ok = 1;
      // Block b starts exactly at p (ends at e-1, e = p + len).
      if (!ok) {
        const e = p + len;
        if (e <= n && emptyPref[e] - emptyPref[p] === 0) {
          if (e === n) {
            if (b === k - 1) ok = 1;
          } else if (line[e] !== FILLED && bwd[(e + 1) * W + b + 1] === 1) {
            ok = 1;
          }
        }
      }
      bwd[p * W + b] = ok;
    }
  }

  // Which cells can be empty: some split b with b blocks before cell i and
  // the rest from i+1 on.
  const canEmpty = _canEmpty;
  for (let i = 0; i < n; i++) {
    if (line[i] === FILLED) { canEmpty[i] = 0; continue; }
    let v = 0;
    for (let b = 0; b <= k; b++) {
      if (fwd[i * W + b] === 1 && bwd[(i + 1) * W + b] === 1) { v = 1; break; }
    }
    canEmpty[i] = v;
  }

  // Which cells can be filled: some block b placed at [s, e) covering i,
  // with b blocks before s (cell s-1 empty unless s == 0) and the rest
  // after e (cell e empty unless e == n).
  const canFill = _canFill;
  const diff = _diff;
  for (let i = 0; i <= n; i++) diff[i] = 0;
  for (let b = 0; b < k; b++) {
    const len = clue[b];
    for (let s = 0; s + len <= n; s++) {
      const e = s + len;
      if (emptyPref[e] - emptyPref[s] !== 0) continue;
      const pre = s === 0 ? (b === 0 ? 1 : 0)
        : (line[s - 1] !== FILLED && fwd[(s - 1) * W + b] === 1 ? 1 : 0);
      if (!pre) continue;
      const post = e === n ? (b === k - 1 ? 1 : 0)
        : (line[e] !== FILLED && bwd[(e + 1) * W + b + 1] === 1 ? 1 : 0);
      if (!post) continue;
      diff[s]++; diff[e]--;
    }
  }
  let acc = 0;
  for (let i = 0; i < n; i++) { acc += diff[i]; canFill[i] = acc > 0 ? 1 : 0; }

  for (let i = 0; i < n; i++) {
    if (line[i] !== UNKNOWN) { out[i] = line[i]; continue; }
    if (canFill[i] === 1 && canEmpty[i] === 0) out[i] = FILLED;
    else if (canFill[i] === 0 && canEmpty[i] === 1) out[i] = EMPTY;
    else out[i] = UNKNOWN;
  }
  return true;
}

// ---------------------------------------------------------------------------
// Whole-grid propagation with a work queue.
// grid: Int8Array (row-major), width x height. queue holds line indexes:
//   0..height-1 are rows, height..height+width-1 are columns.
// fixedOut (optional array): receives the index of every cell this call
//   fixes, so callers can wake dependents.
// maxSolves (0 = unlimited): stops after that many line solves and
//   returns 'capped' (used for probe scratch runs: a contradiction found
//   within the cap is real, anything else is just inconclusive).
// Returns 'solved' | 'stuck' | 'contradiction' | 'capped'. Mutates grid.
// ---------------------------------------------------------------------------
const _propLine = new Int8Array(MAXN);
const _propOut = new Int8Array(MAXN);

function propagate(puz, grid, queue, fixedOut, maxSolves) {
  const { width, height, rows, cols } = puz;
  const inQueue = new Uint8Array(height + width);
  // queue is a plain array used as a stack; seed callers push line indexes.
  const lineBuf = _propLine;
  const outBuf = _propOut;
  let solves = 0;
  while (queue.length > 0) {
    const li = queue.pop();
    inQueue[li] = 0;
    const isRow = li < height;
    const clue = isRow ? rows[li] : cols[li - height];
    const len = isRow ? width : height;
    if (isRow) {
      for (let x = 0; x < width; x++) lineBuf[x] = grid[li * width + x];
    } else {
      const x = li - height;
      for (let y = 0; y < height; y++) lineBuf[y] = grid[y * width + x];
    }
    if (maxSolves > 0 && solves >= maxSolves) return 'capped';
    solves++;
    if (!solveLine(lineBuf.subarray(0, len), clue, outBuf.subarray(0, len))) {
      return 'contradiction';
    }
    for (let i = 0; i < len; i++) {
      const v = outBuf[i];
      if (v === UNKNOWN) continue;
      const y = isRow ? li : i;
      const x = isRow ? i : li - height;
      const idx = y * width + x;
      if (grid[idx] === UNKNOWN) {
        grid[idx] = v;
        if (fixedOut) fixedOut.push(idx);
        const r = y, c = height + x;
        if (inQueue[r] === 0) { queue.push(r); inQueue[r] = 1; }
        if (inQueue[c] === 0) { queue.push(c); inQueue[c] = 1; }
      }
    }
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
  return 'solved';
}

// ---------------------------------------------------------------------------
// Verification: does the grid satisfy every row and column clue?
// ---------------------------------------------------------------------------
function lineMatches(line, clue) {
  const got = [];
  let run = 0;
  for (let i = 0; i < line.length; i++) {
    if (line[i] === FILLED) run++;
    else if (run > 0) { got.push(run); run = 0; }
  }
  if (run > 0) got.push(run);
  if (got.length !== clue.length) return false;
  for (let i = 0; i < got.length; i++) if (got[i] !== clue[i]) return false;
  return true;
}

function verify(puz, grid) {
  const { width, height, rows, cols } = puz;
  for (let y = 0; y < height; y++) {
    if (!lineMatches(grid.subarray(y * width, (y + 1) * width), rows[y])) return false;
  }
  const col = new Int8Array(height);
  for (let x = 0; x < width; x++) {
    for (let y = 0; y < height; y++) col[y] = grid[y * width + x];
    if (!lineMatches(col, cols[x])) return false;
  }
  return true;
}

// ---------------------------------------------------------------------------
// Enumerate every placement of a line's blocks consistent with the cells
// already known, up to `cap` placements. Returns the placements (each an
// Int8Array of FILLED/EMPTY over the line), or null when there are more
// than `cap` of them.
// ---------------------------------------------------------------------------
function enumeratePlacements(line, clue, cap) {
  const n = line.length;
  const k = clue.length;
  // Suffix sums of block lengths, for the "enough room left" test.
  const suf = new Int32Array(k + 1);
  for (let b = k - 1; b >= 0; b--) suf[b] = suf[b + 1] + clue[b];
  const out = [];
  const cur = new Int8Array(n); // EMPTY by default (0)
  function rec(b, pos) {
    if (out.length > cap) return;
    if (b === k) {
      for (let i = pos; i < n; i++) if (line[i] === FILLED) return;
      out.push(Int8Array.from(cur));
      return;
    }
    const len = clue[b];
    // Blocks b..k-1 need suf[b] filled cells plus (k-1-b) separators.
    const need = suf[b] + (k - 1 - b);
    for (let s = pos; s + need <= n; s++) {
      // Cells pos..s-1 are forced empty: a known FILLED cell there rules
      // out this s and every larger s, so stop.
      let ok = true;
      for (let i = pos; i < s; i++) if (line[i] === FILLED) { ok = false; break; }
      if (!ok) break;
      // The block's cells must not be known EMPTY.
      for (let i = s; i < s + len; i++) if (line[i] === EMPTY) { ok = false; break; }
      if (!ok) continue;
      // After a non-final block there is a separator cell, which must
      // not be known FILLED.
      if (b < k - 1 && s + len < n && line[s + len] === FILLED) continue;
      for (let i = s; i < s + len; i++) cur[i] = FILLED;
      rec(b + 1, s + len + (b < k - 1 ? 1 : 0));
      for (let i = s; i < s + len; i++) cur[i] = EMPTY;
      if (out.length > cap) return;
    }
  }
  rec(0, 0);
  return out.length > cap ? null : out;
}

// ---------------------------------------------------------------------------
// Probing, as a worklist: for each unknown cell, try both values on a
// scratch copy and propagate (capped: a contradiction found within the
// cap is real, anything else is just inconclusive); a value that
// contradicts is ruled out, so the cell is fixed to the other value.
// A cell is only (re-)probed when a cell in its row or column changed
// since its last probe: the cascade from assuming a value for a cell
// always starts in that cell's row and column, so nothing elsewhere can
// change the outcome without first changing something there. This keeps
// later passes cheap: each fix wakes only its row and column.
// Deterministic (fixed order, no clock). Returns 'solved' | 'stuck' |
// 'contradiction'. Mutates g.
// ---------------------------------------------------------------------------
const PROBE_SOLVE_CAP = 0; // 0 = no cap: a capped probe propagation
// misses contradictions that need a deep cascade, which weakens probing
// so much the search explodes; uncapped probing is what makes the
// medium puzzles collapse in a handful of nodes.

// initCells: the cells seeding the worklist. Null seeds every unknown
// cell (the root call); a child call seeds only the unknown cells in
// the rows and columns of the cells that changed at that node, because
// a cell whose neighbourhood did not change since its last probe keeps
// its outcome. Note this is a heuristic across nodes: a distant change
// can in principle make a skipped cell forceable through a long chain,
// so a skipped cell may be probed later, never wrongly fixed. Every
// fix probing finds is sound (a real contradiction), and branching
// keeps the search complete, so skipping only ever costs work, never
// correctness.
function probe(puz, g, initCells) {
  const { width, height } = puz;
  const n = g.length;
  const queued = new Uint8Array(n);
  const work = [];
  if (initCells === null) {
    for (let idx = 0; idx < n; idx++) {
      if (g[idx] === UNKNOWN) { work.push(idx); queued[idx] = 1; }
    }
  } else {
    for (const idx of initCells) {
      if (g[idx] === UNKNOWN && queued[idx] === 0) { work.push(idx); queued[idx] = 1; }
    }
  }
  // Wake the unknown cells of a fixed cell's row and column.
  const wake = (idx) => {
    const y = (idx / width) | 0;
    const x = idx % width;
    for (let xx = 0; xx < width; xx++) {
      const j = y * width + xx;
      if (g[j] === UNKNOWN && queued[j] === 0) { work.push(j); queued[j] = 1; }
    }
    for (let yy = 0; yy < height; yy++) {
      const j = yy * width + x;
      if (g[j] === UNKNOWN && queued[j] === 0) { work.push(j); queued[j] = 1; }
    }
  };
  const fixed = [];
  let head = 0;
  while (head < work.length) {
    if (probeCalls >= PROBE_BUDGET_PER_INSTANCE) return 'stuck';
    const idx = work[head++];
    queued[idx] = 0;
    if (g[idx] !== UNKNOWN) continue;
    const y = (idx / width) | 0;
    const x = idx % width;
    for (const v of [FILLED, EMPTY]) {
      probeCalls++;
      const t = new Int8Array(g);
      t[idx] = v;
      if (propagate(puz, t, [y, height + x], null, PROBE_SOLVE_CAP) === 'contradiction') {
        g[idx] = v === FILLED ? EMPTY : FILLED;
        fixed.length = 0;
        const st = propagate(puz, g, [y, height + x], fixed);
        if (st === 'contradiction') return 'contradiction';
        if (st === 'solved') return 'solved';
        wake(idx);
        for (const f of fixed) wake(f);
        break;
      }
    }
  }
  for (let i = 0; i < n; i++) if (g[i] === UNKNOWN) return 'stuck';
  return 'solved';
}

// ---------------------------------------------------------------------------
// Depth-first search with a deterministic node budget.
// Branching is on a whole line: the line with the fewest consistent
// placements (at most PLACEMENT_CAP) is tried placement by placement.
// A single cell is branched on only when no line has few placements.
// Propagation at a child node is seeded with just the changed line's
// row and column, not the whole grid.
// ---------------------------------------------------------------------------
const PLACEMENT_CAP = 48;

function search(puz, grid) {
  // Returns a solved grid (Int8Array) or null.
  const { width, height } = puz;
  const lineBuf = new Int8Array(Math.max(width, height));

  function readLine(g, li) {
    if (li < height) {
      for (let x = 0; x < width; x++) lineBuf[x] = g[li * width + x];
      return { clue: puz.rows[li], len: width };
    }
    const x = li - height;
    for (let y = 0; y < height; y++) lineBuf[y] = g[y * width + x];
    return { clue: puz.cols[x], len: height };
  }

  // Pick the branching move: {line, placements} for line branching, or
  // {cell} for single-cell branching. Returns null when solved.
  function pickBranch(g) {
    // Order lines by unknown count, most constrained first.
    const order = [];
    for (let y = 0; y < height; y++) {
      let cnt = 0;
      for (let x = 0; x < width; x++) if (g[y * width + x] === UNKNOWN) cnt++;
      if (cnt > 0) order.push([cnt, y]);
    }
    for (let x = 0; x < width; x++) {
      let cnt = 0;
      for (let y = 0; y < height; y++) if (g[y * width + x] === UNKNOWN) cnt++;
      if (cnt > 0) order.push([cnt, height + x]);
    }
    if (order.length === 0) return null;
    order.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
    // Try the most constrained lines first, but only a few: enumerating
    // placements of a loose line is wasted work when a tighter line
    // (or a single cell) branches just as well.
    const tries = Math.min(3, order.length);
    for (let t = 0; t < tries; t++) {
      const li = order[t][1];
      const { clue, len } = readLine(g, li);
      const places = enumeratePlacements(lineBuf.subarray(0, len), clue, PLACEMENT_CAP);
      if (places !== null && places.length >= 2) return { line: li, placements: places };
    }
    // Fallback: branch on the first unknown cell of the most
    // constrained line.
    const li = order[0][1];
    if (li < height) {
      for (let x = 0; x < width; x++) if (g[li * width + x] === UNKNOWN) return { cell: li * width + x };
    } else {
      const x = li - height;
      for (let y = 0; y < height; y++) if (g[y * width + x] === UNKNOWN) return { cell: y * width + x };
    }
    return null;
  }

  // Unknown cells in the rows and columns of `changed` cells, for
  // seeding a child node's probe worklist. `seen` dedups.
  const wakeSeen = new Uint8Array(width * height);
  function wakeCells(g, changed) {
    const out = [];
    const mark = (idx) => {
      if (g[idx] !== UNKNOWN || wakeSeen[idx] === 1) return;
      wakeSeen[idx] = 1;
      out.push(idx);
    };
    for (const idx of changed) {
      const y = (idx / width) | 0;
      const x = idx % width;
      for (let xx = 0; xx < width; xx++) mark(y * width + xx);
      for (let yy = 0; yy < height; yy++) mark(yy * width + x);
    }
    for (const idx of out) wakeSeen[idx] = 0;
    return out;
  }

  function dfs(g, seed, changed) {
    if (nodesUsed >= TOTAL_NODE_BUDGET) return null;
    if (nodesUsed - nodesAtInstanceStart >= NODE_BUDGET_PER_INSTANCE) return null;
    nodesUsed++;
    const fixed = [];
    const status = propagate(puz, g, seed, fixed);
    if (status === 'contradiction') return null;
    if (status === 'solved') return verify(puz, g) ? g : null;
    // Propagation stalled: probe before branching. A child node seeds
    // its probe worklist only with cells woken by this node's changes
    // (the branch plus what propagation fixed); the root probes all.
    const probeInit = changed === null ? null
      : wakeCells(g, changed.concat(fixed));
    const ps = probe(puz, g, probeInit);
    if (ps === 'contradiction') return null;
    if (ps === 'solved') return verify(puz, g) ? g : null;
    const branch = pickBranch(g);
    if (branch === null) return verify(puz, g) ? g : null;
    if (branch.line !== undefined) {
      for (const place of branch.placements) {
        if (nodesUsed >= TOTAL_NODE_BUDGET) return null;
        const g2 = new Int8Array(g);
        // Seed only the crossing lines of cells the placement changed
        // (the branched line itself is complete and consistent with
        // its own clue by construction).
        const q = [];
        const changed2 = [];
        if (branch.line < height) {
          for (let x = 0; x < width; x++) {
            if (g[branch.line * width + x] === UNKNOWN) {
              g2[branch.line * width + x] = place[x];
              q.push(height + x);
              changed2.push(branch.line * width + x);
            }
          }
        } else {
          const x = branch.line - height;
          for (let y = 0; y < height; y++) {
            if (g[y * width + x] === UNKNOWN) {
              g2[y * width + x] = place[y];
              q.push(y);
              changed2.push(y * width + x);
            }
          }
        }
        const r = dfs(g2, q, changed2);
        if (r !== null) return r;
      }
      return null;
    }
    // Single-cell branch: FILLED first, then EMPTY.
    for (const v of [FILLED, EMPTY]) {
      if (nodesUsed >= TOTAL_NODE_BUDGET) return null;
      const g2 = new Int8Array(g);
      g2[branch.cell] = v;
      const y = Math.floor(branch.cell / width);
      const x = branch.cell % width;
      const r = dfs(g2, [y, height + x], [branch.cell]);
      if (r !== null) return r;
    }
    return null;
  }

  const seed = [];
  for (let i = 0; i < height + width; i++) seed.push(i);
  return dfs(grid, seed, null);
}

function solveInstance(puz) {
  const { width, height } = puz;
  nodesAtInstanceStart = nodesUsed;
  probeCalls = 0;
  const grid = new Int8Array(width * height).fill(UNKNOWN);
  const solved = search(puz, grid);
  if (solved !== null) return solved;
  // Budget exhausted (or, in theory, no solution): fall back to the
  // propagated grid with unknowns written as empty, so the answer file
  // is still in the stated format.
  const g = new Int8Array(width * height).fill(UNKNOWN);
  const q = [];
  for (let i = 0; i < height + width; i++) q.push(i);
  propagate(puz, g, q);
  for (let i = 0; i < g.length; i++) if (g[i] === UNKNOWN) g[i] = EMPTY;
  return g;
}

// ---------------------------------------------------------------------------
// Main: solve every instance in /input, write /output/<id>/solution.txt.
// ---------------------------------------------------------------------------
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

for (const id of readdirSync(I).sort()) {
  const text = readFileSync(join(I, id, 'puzzle.txt'), 'utf8');
  const puz = parsePuzzle(text);
  const grid = solveInstance(puz);
  const lines = [];
  for (let y = 0; y < puz.height; y++) {
    let s = '';
    for (let x = 0; x < puz.width; x++) s += grid[y * puz.width + x] === FILLED ? '#' : '.';
    lines.push(s);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), lines.join('\n') + '\n');
}
