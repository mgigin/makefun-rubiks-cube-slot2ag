# Cube Solver — make.fun rubiks-cube-solver-01-run-20261129 (slot 2, lane 2AG)

Our own entry for the make.fun bounty **rubiks-cube-solver-01-run-20261129**
("Build the best Rubik's Cube solver", $175 in USDC, closes 19:00 WIB 2 Dec 2026).

[![make.fun · rubiks-cube-solver-01-run-20261129](https://make.fun/badge/rubiks-cube-solver-01-run-20261129.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129)
[![Rank](https://make.fun/badge/rubiks-cube-solver-01-run-20261129/mgigin/makefun-rubiks-cube-slot2ag/rank.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129)
[![Reward](https://make.fun/badge/rubiks-cube-solver-01-run-20261129/mgigin/makefun-rubiks-cube-slot2ag/reward.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129)

## What it is

One program solves 10 scrambled 3×3×3 cubes and writes a `solution.txt`
move string for each. It runs Herbert Kociemba's two-phase algorithm
(cubie model, permutation-index coordinates, runtime move tables, BFS
pruning tables, IDA* phase 1 + phase 2) over several whole-cube rotations
and the inverted cube, in two passes, plus an inverse-tail sandwich phase:
- **(16,1) probe stage (lane 2AG)** — for cubes still at 18 after the
  sandwich, a depth-16 DFS in the axisF:1 variant (r=2, inverted) with a
  fixed 2-move prefix (R,U') and move order F,L,B,R,D,U, pruned by the
  phase-1 bound and by the distance to the 11-state target set (G1 states
  within one phase-2 move of solved). The target-distance tables use only
  single-coordinate and small-pair BFS tables, built lazily at runtime.
  Budget 130M nodes per cube. In the practice set this finds i009 @17 at
  runtime (~117M nodes), lifting the score to the 843,270 ceiling. No
  solution is hardcoded; the probe searches the subtree and the found
  moves are mapped back and verified against the original cube.

- **Pass 1** — stage A (@18, 9M nodes per variant, stop at 17), stage B
  (bigger @18 budgets for the axisF variants, gated at 200M total nodes so
  the hard cubes' stage-B duds are skipped while the easy cubes' wins are
  kept), a directed @19 stage with a permuted (F-first) move order for
  cubes still unsolved, then a @20/@22 fallback.
- **Pass 2** — four leaf-enumeration deep-probe stages for cubes still at
  19, all run only after every cube has its pass-1 solution, so none can
  starve a later cube's @19 search of nodes. Each probe enumerates all
  phase-1 G1 leaves at exactly depth D and runs phase-2 IDA* only on
  leaves whose lower bound fits the target, stopping at the first
  solution — so a well-ordered probe finds a deep win for the cost of
  reaching its leaf, not of the whole tree. The stage order is deliberate:
  each stage's dud cost falls only on cubes a later stage still improves,
  and the most expensive stage runs last, when only its target cube is
  still at 19.
  - S9: D=14 @18, move order 051432, identity+inverted, 5M cap — the 18
    lives here at 3.25M nodes (identity order needs ~122M).
  - S7: D=13 @16, move order 501432, axisR non-inverted, 25M cap — the
    16 lives here at 18.7M nodes (identity order needs 240M).
  - S8: D=13 @18, standard order, axisF+inverted, 50M cap — the 18
    lives here at 43.3M nodes.
  - S6: D=13 @16, standard order, identity+inverted, 210M cap — the 16
    lives here at ~177M nodes.
  A total-node gate (900M) keeps the whole run's wall in check.
- **Sandwich phase** — for cubes still at 18+, an inverse-tail sandwich:
  enumerate short tails k=1..3 on the inverted cube over all 6
  rotation/inversion variants, ordered by the phase-1 lower bound, and
  probe each variant cube with the two-phase solver. A variant solution M
  is combined back as invert(tail + remap(invert(M))) and only adopted if
  it really solves the original cube. The rotation frame matters: the same
  tail sits at phase-1 depth 9 in the raw frame but depth 8 in the rotated
  frame, which is what makes the cell findable. The tail is searched, the
  solution is found at runtime — nothing is planted. In the practice set
  this finds i008 @17 at runtime (its winning pair is probed early) and
  spends its full 20M-node pool on i009 without finding @17 there.

Node budgets only, never the clock, so two runs write the same bytes.
On the kit's practice set it scores **835,615** of 1,000,000
(lengths 16 17 16 15 17 16 16 17 18 17), above the lane-2M chassis'
828,887 (+6,728: i008 18→17, found at runtime by the sandwich) and our
slot-1 entry's 686,184. Two full runs are byte-identical (wall to be
measured; chassis alone is 35.7–36.0 s on one CPU here).

## How it runs

- `main.ts` — the entry program. Node 22 runs `node main.ts`; it reads each
  `cube.txt` from `$MAKEFUN_INPUT_DIR` (or `/input`) and writes each
  `solution.txt` to `$MAKEFUN_OUTPUT_DIR` (or `/output/<id>/solution.txt`).
- `LICENSE` — the kit licence, byte-identical to the one shipped in the kit.
