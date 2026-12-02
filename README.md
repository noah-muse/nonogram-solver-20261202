# Nonogram solver

A single-file nonogram solver (`main.ts`, plain JavaScript syntax, Node 22, no dependencies).
It reads `$MAKEFUN_INPUT_DIR/<id>/puzzle.txt` (default `/input`) and writes
`$MAKEFUN_OUTPUT_DIR/<id>/solution.txt` (default `/output`), with `#` for filled and `.` for empty.

## How it works

1. **Line propagation.** For each row and column, a forward/backward reachability DP
   over (block index, cell) works out which cells are filled or empty in every placement
   that is still valid. A dirty-line queue runs this to a fixpoint. The result is written
   right away as a fallback answer.
2. **CDCL SAT search.** Each line is encoded with order variables
   `start(block j) >= p`. These are tied to the cell variables by short clauses: a block
   covering a cell means the cell is filled, and a filled cell cannot be in a gap. The
   solver is a compact CDCL implementation: two watched literals with blockers, separate
   binary implication lists, a flat clause arena, VSIDS, 1UIP learning with recursive
   minimisation, glucose-style LBD restarts, and LBD-based clause deletion. Initial
   polarities come from per-line placement-count marginals.
3. **Time budget.** Puzzles run smallest first. Each one gets an equal share of the
   remaining wall time (52 s in total, so there is margin under the 60 s limit). A solver
   that runs out of time is paused with its learnt clauses and resumed in later passes
   while memory allows. Every model is checked against all clues before it is written.

## Run locally

```sh
MAKEFUN_INPUT_DIR=path/to/input MAKEFUN_OUTPUT_DIR=/tmp/out node main.ts
DBG=1 ...            # per-puzzle progress on stderr
NONO_BUDGET=30000 ...  # override the total time budget (ms)
```
