# Nonogram Solver

A nonogram (paint-by-numbers) solver written from scratch in plain
JavaScript, run as `main.ts` on Node 22. No dependencies, no network,
no clock, no randomness: two runs write identical bytes.

## How it works

1. **Exact line solving.** Each row and column is solved exactly by
   dynamic programming: a forward table and a backward table over the
   clue's blocks tell which cells can be filled or empty in some
   placement consistent with the cells already known. Cells forced in
   every placement are fixed. All scratch buffers are reused, so line
   solving allocates nothing.
2. **Propagation.** Fixing a cell re-queues its row and its column,
   until a fixed point is reached.
3. **Probing, as a worklist.** Trying both values of an unknown cell on
   a scratch copy; a value that leads to a contradiction is ruled out.
   A cell is only re-probed when a cell in its row or column changed,
   and a child search node seeds its probe worklist only with the cells
   woken by that node's changes, so probing stays cheap.
4. **Search.** When propagation and probing stall, the solver branches
   on a whole line (the line with the fewest consistent placements) or,
   failing that, on one unknown cell (filled first), propagates again,
   and backtracks on contradiction.
5. **Deterministic work budgets.** The search is cut off by counted work
   (nodes and probe calls, per instance and for the whole set), never by
   the wall clock, so the output is reproducible and one hard puzzle
   cannot eat the whole 60-second wall. An instance that exhausts its
   budget is answered best-effort (propagated grid, unknowns empty) in
   the stated format.
6. **Verification.** Every solution is checked against all row and
   column clues before it is written.

## Practice results (kit grade-local, --driver process)

- Practice set: score **600,000**, 10/10 answered, passed.
  Instances i001–i006 solved (1,000,000 each); i007–i010 (60–70 cells
  a side) exhaust their work budget and are answered best-effort
  (0 points each). On those, line solving and probing settle almost
  nothing at the start (e.g. i007: 4,024 of 4,026 cells still unknown
  after propagation and probing), so the search cannot finish them
  inside a work budget that fits the wall.
- Fresh set drawn with the kit generator (seed `fresh-test-1`): also
  **600,000**, 10/10 answered — same split, no overfitting to the
  practice set.
- Determinism: two runs on the practice set write byte-identical
  output (identical sha256 over all of `/output`); grade-local's L1
  regrade reproduced byte for byte.
- Wall time: 13.2 s / 12.7 s for the two grade-local executions of the
  60 s budget (22%, inside a third of it).
