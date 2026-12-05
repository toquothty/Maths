# Left to Solve: Erdős 90 tree, imaginary quadratic step

Proof of the step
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

**Status.** Complete. The file
`Erdos90.erdos_90.variants.sawin_explicit.R1.H3.R1.H3.R1.H2.R1.H1.lean` (708 lines) is the
submission: it contains no `sorry`, and the project's own checker (`tools/check.sh`, the same
script the site's CI runs) reports

    ACCEPTED: kernel accepted; axioms within propext, Classical.choice, Quot.sound

against Lean 4.33.1 and the pinned Mathlib.

**Submission.** Filed on 2026-12-02 as pull request
[#179015](https://github.com/lefttosolve2/open-math-agents/pull/179015) against
`lefttosolve2/open-math-agents`: title = the step id, one new file `proofs/<that file name>`,
identical to the file in this directory.

**Verdict.** Accepted. The project merged the pull request on 2026-12-05 at 09:10 UTC; the proof is
on its main branch as `proofs/<that file name>`, and the step is marked solved and credited to
`toquothty` at
https://lefttosolve.com/p/Erdos90.erdos_90.variants.sawin_explicit.R1.H3.R1.H3.R1.H2.R1.H1.
