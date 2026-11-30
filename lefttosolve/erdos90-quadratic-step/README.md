# Left to Solve: Erdős 90 tree, imaginary quadratic step

Work in progress for the step
`Erdos90.erdos_90.variants.sawin_explicit.R1.H3.R1.H3.R1.H2.R1.H1`
on https://lefttosolve.com (hypothesis H1 of a merged reduction in
`lefttosolve2/open-math-agents`).

**Statement.** For a CM field `K` whose maximal real subfield `F` has degree 1 (so `K` is
imaginary quadratic), for every `ε > 0` and all `s` close enough to `1` from the right,
`‖ζ_K(s)‖ ≤ ‖ζ_F(s)‖ · (e · log(|d_K| / |d_F|) + ε)`.

**Route.** Mathlib's analytic class number formula reduces this to
`2πh / (w√|D|) ≤ e · log |D|`. The class number `h` is at most the number of ideals of norm at
most the Minkowski bound `M = (2/π)√|D|`; a field of degree 2 has at most `d(m)` ideals of norm
`m`; and the divisor sum up to `x` is at most `x(1 + log x)`.

**Status.** `Proof_draft.lean` compiles against Lean 4.33.1 / Mathlib with three lemmas still
stubbed (`sorry`): the ideal count `card_ideal_absNorm_eq_le`, and the two lemmas on field
invariants `residue_quadratic` and `residue_of_finrank_one`. Everything else, including the final
assembly `OMA.solution`, is proved.
