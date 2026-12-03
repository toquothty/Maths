import OMAReductions.R_oeis_a284025_R1

/-! Checkerboard alternation for Rule 782 from a single seed.
Compiled on 2026-12-03 with the pinned toolchain (Lean/Mathlib v4.33.1) against
`reductions/oeis-a284025.R1.lean` of lefttosolve2/open-math-agents. -/

namespace Rule782Alt
open OMA.S_oeis_a284025

/-- Rule 782 is idempotent in the centre state for a fixed neighbour sum. -/
theorem idem (c a b d e : Bool) :
    (782 : ℕ).testBit (((782 : ℕ).testBit (c.toNat + 2 * (a.toNat + b.toNat + d.toNat + e.toNat))).toNat
        + 2 * (a.toNat + b.toNat + d.toNat + e.toNat))
      = (782 : ℕ).testBit (c.toNat + 2 * (a.toNat + b.toNat + d.toNat + e.toNat)) := by
  cases c <;> cases a <;> cases b <;> cases d <;> cases e <;> decide

/-- Checkerboard alternation: a cell with `i + j + t` even does not change from `t` to `t + 1`. -/
theorem alternation (t : ℕ) : ∀ i j : ℤ, (i + j + t) % 2 = 0 →
    cell 782 (t + 1) i j = cell 782 t i j := by
  induction t with
  | zero =>
    intro i j h
    have h1 : cell 782 0 (i + 1) j = false := by
      simp only [cell, decide_eq_false_iff_not]; omega
    have h2 : cell 782 0 (i - 1) j = false := by
      simp only [cell, decide_eq_false_iff_not]; omega
    have h3 : cell 782 0 i (j + 1) = false := by
      simp only [cell, decide_eq_false_iff_not]; omega
    have h4 : cell 782 0 i (j - 1) = false := by
      simp only [cell, decide_eq_false_iff_not]; omega
    show (782 : ℕ).testBit ((cell 782 0 i j).toNat + 2 * ((cell 782 0 (i + 1) j).toNat +
      (cell 782 0 (i - 1) j).toNat + (cell 782 0 i (j + 1)).toNat + (cell 782 0 i (j - 1)).toNat))
      = cell 782 0 i j
    rw [h1, h2, h3, h4]
    cases cell 782 0 i j <;> decide
  | succ t ih =>
    intro i j h
    have e1 : cell 782 (t + 1) (i + 1) j = cell 782 t (i + 1) j := ih _ _ (by push_cast at h ⊢; omega)
    have e2 : cell 782 (t + 1) (i - 1) j = cell 782 t (i - 1) j := ih _ _ (by push_cast at h ⊢; omega)
    have e3 : cell 782 (t + 1) i (j + 1) = cell 782 t i (j + 1) := ih _ _ (by push_cast at h ⊢; omega)
    have e4 : cell 782 (t + 1) i (j - 1) = cell 782 t i (j - 1) := ih _ _ (by push_cast at h ⊢; omega)
    show (782 : ℕ).testBit ((cell 782 (t + 1) i j).toNat + 2 * ((cell 782 (t + 1) (i + 1) j).toNat +
      (cell 782 (t + 1) (i - 1) j).toNat + (cell 782 (t + 1) i (j + 1)).toNat +
      (cell 782 (t + 1) i (j - 1)).toNat)) = cell 782 (t + 1) i j
    rw [e1, e2, e3, e4]
    show _ = (782 : ℕ).testBit ((cell 782 t i j).toNat + 2 * ((cell 782 t (i + 1) j).toNat +
      (cell 782 t (i - 1) j).toNat + (cell 782 t i (j + 1)).toNat + (cell 782 t i (j - 1)).toNat))
    exact idem _ _ _ _ _

end Rule782Alt
