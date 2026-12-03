# Rule 782, step `oeis-a284025.R1.H1`

Target (Left to Solve, lefttosolve.com): in the two-dimensional outer-totalistic
cellular automaton with Wolfram code 782 on the 5-cell von Neumann neighbourhood,
started from one ON cell,

    ∀ n : ℕ, 22 ≤ n → cell 782 n 2 1 = true

This is the one missing lemma behind the OEIS conjectures A284024–A284027.
Status on 2026-12-03: **not proved**. This folder records what was established.

The rule: with `c` the cell and `s` the number of ON neighbours, the new value is
ON for `s ∈ {1, 4}`, OFF for `s ∈ {2, 3}`, and `c` for `s = 0`.

## Proved (Lean, `Alternation.lean`)

* `Rule782Alt.idem`: for a fixed neighbour sum the rule is idempotent in the centre state.
* `Rule782Alt.alternation`: a cell with `i + j + t` even does not change from time `t`
  to `t + 1`. So from a single seed the automaton is exactly an alternating update of
  the two checkerboard colours.

Both compile with the pinned toolchain against `reductions/oeis-a284025.R1.lean`.

## Observed by computation (not proofs)

All scripts are in `scripts/`; `simw.py` is the bit-parallel simulator they share.

* The step holds for every `n ≤ 20000` (earlier run).
* Behind the growth front the pattern settles into a still life with small oscillators
  (periods seen: 4, 6, 8, 10, 16, 18). For all cells at L1 distance at most 1500 the last
  non-periodic change happens at most about 330 steps after the front passes (`settle.py`).
* Free synchronous dynamics is the wrong model. Flipping one cell of the settled pattern
  starts persistent chaos that spreads without bound in about 40% of trials and eventually
  reaches the origin (`perturb.py`, `perturb2.py`). The natural evolution never produces
  153 of the 512 possible 3×3 patterns; the alternation lemma accounts for all of them
  exactly (`pats.py`, `pats2.py`).
* Inside the alternating dynamics things are tame. Flips that respect the alternation stay
  local (0 of 30 spread, `perturb3.py`); random initial states freeze within about 200
  steps (`torus.py`); a randomly driven boundary at radius 40 never disturbed anything
  within radius 18 in 24 runs of 4000 steps (`adv2.py`).
* The settled pattern is not 2-automatic in any small way: all 4096 residue classes
  modulo 64 give distinct subarrays.

## Why the step is still open

* No finite region is self-supporting. With the settled period-120 pattern in a triangle
  of side 200, the largest set of cells whose next state is forced by the set itself is
  the origin alone (`closure2.py`). The same holds for relational invariants made of
  allowed 3×3 patterns per position and time parity (`absint.py`).
* This is not an artefact of the method. An exact SAT search (`bmc.py`, `bmc_verify.py`)
  finds a boundary behaviour at radius 41, obeying the alternation, that switches cell
  (2,1) OFF after 100 steps; replaying it under the plain synchronous rule confirms it.
  So no argument of the form "this finite window protects the origin against any
  exterior" can work, at least up to radius 40.
* The statement therefore depends on the natural growth front never sending a deep
  disturbance back through the settled region, at every scale. The front near the axes is
  a finite-state system driven periodically, so it can be controlled rigorously; the
  region near the diagonals produces new, irregular data at every scale and no finite
  description of it was found.

## Reproducing

    python3 scripts/rec.py 2000 2120 320      # settled window used by the analyses
    python3 scripts/closure2.py 200 tri
    python3 scripts/absint.py 40
    python3 scripts/bmc_verify.py 40 100 2 adv   # needs python-sat
