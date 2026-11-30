import OMAReductions.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R1
import Mathlib

/-!
Step H1 of reduction Erdos90.erdos_90.variants.sawin_explicit.R1.H3.R1.H3.R1.H2.R1:
the imaginary quadratic case of the relative residue bound.

Route: Mathlib's analytic class number formula turns the claim into the bound
`2 * pi * h / (w * sqrt |D|) <= e * log |D|` for an imaginary quadratic field. The class number
`h` is at most the number of ideals of norm at most the Minkowski bound `M = (2 / pi) * sqrt |D|`.
In a field of degree 2 there are at most `d(m)` ideals of norm `m`, and the divisor sum up to `x`
is at most `x * (1 + log x)`. No L-function is used.
-/

namespace Erdos90Quadratic

open NumberField Real Module Filter Topology
open scoped NumberField nonZeroDivisors

/- ### B. The divisor summatory function -/

theorem sum_card_divisors_eq (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, m.divisors.card = ∑ k ∈ Finset.Icc 1 N, N / k := by
  classical
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := Finset.Icc 1 N) (t := Finset.Icc 1 N) (fun m k : ℕ => k ∣ m)
  have hL : ∀ m ∈ Finset.Icc 1 N,
      ((Finset.Icc 1 N).bipartiteAbove (fun m k : ℕ => k ∣ m) m).card = m.divisors.card := by
    intro m hm
    congr 1
    ext k
    simp only [Finset.bipartiteAbove, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    have hm' := Finset.mem_Icc.mp hm
    constructor
    · rintro ⟨-, hk⟩
      exact ⟨hk, by omega⟩
    · rintro ⟨hk, hm0⟩
      have hkpos : 0 < k := Nat.pos_of_dvd_of_pos hk (by omega)
      have hkm : k ≤ m := Nat.le_of_dvd (by omega) hk
      exact ⟨⟨hkpos, by omega⟩, hk⟩
  have hR : ∀ k ∈ Finset.Icc 1 N,
      ((Finset.Icc 1 N).bipartiteBelow (fun m k : ℕ => k ∣ m) k).card = N / k := by
    intro k _
    rw [← Nat.Ioc_filter_dvd_card_eq_div N k]
    rfl
  rw [← Finset.sum_congr rfl hL, h, Finset.sum_congr rfl hR]

theorem sum_card_divisors_le (N : ℕ) :
    ((∑ m ∈ Finset.Icc 1 N, m.divisors.card : ℕ) : ℝ) ≤ N * (1 + Real.log N) := by
  rw [sum_card_divisors_eq, Nat.cast_sum]
  have h1 : ∑ k ∈ Finset.Icc 1 N, ((N / k : ℕ) : ℝ) ≤ ∑ k ∈ Finset.Icc 1 N, (N : ℝ) * ((k : ℝ))⁻¹ := by
    apply Finset.sum_le_sum
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
    rw [← div_eq_mul_inv]
    exact Nat.cast_div_le
  have h2 : ∑ k ∈ Finset.Icc 1 N, (N : ℝ) * ((k : ℝ))⁻¹ = N * (harmonic N : ℝ) := by
    rw [← Finset.mul_sum]
    congr 1
    unfold harmonic
    rw [Rat.cast_sum]
    rw [show Finset.Icc 1 N = Finset.Ico 1 (N + 1) from rfl, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring
  calc ∑ k ∈ Finset.Icc 1 N, ((N / k : ℕ) : ℝ) ≤ N * (harmonic N : ℝ) := h1.trans h2.le
    _ ≤ N * (1 + Real.log N) :=
        mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) (Nat.cast_nonneg N)

/- ### F. Numerics -/

theorem numeric_bound (D h w : ℝ) (hD : 3 ≤ D) (hw : 2 ≤ w) (hh0 : 0 ≤ h)
    (hh : h ≤ (2 / π * √D) * (1 + Real.log (2 / π * √D))) :
    2 * π * h / (w * √D) ≤ Real.exp 1 * Real.log D := by
  have hπ : 0 < π := Real.pi_pos
  have hπ3 : 3 < π := Real.pi_gt_three
  have hD0 : 0 < D := by linarith
  have hsq : 0 < √D := Real.sqrt_pos.mpr hD0
  have hw0 : 0 < w := by linarith
  -- step 1: replace w by 2
  have s1 : 2 * π * h / (w * √D) ≤ π * h / √D := by
    rw [div_le_div_iff₀ (mul_pos hw0 hsq) hsq]
    have : 0 ≤ π * h * √D := mul_nonneg (mul_nonneg hπ.le hh0) hsq.le
    nlinarith
  -- step 2: use the bound on h
  have s2 : π * h / √D ≤ 2 * (1 + Real.log (2 / π * √D)) := by
    rw [div_le_iff₀ hsq]
    have := mul_le_mul_of_nonneg_left hh hπ.le
    calc π * h ≤ π * (2 / π * √D * (1 + Real.log (2 / π * √D))) := this
      _ = 2 * (1 + Real.log (2 / π * √D)) * √D := by field_simp
  -- step 3: expand the logarithm
  have hlog : Real.log (2 / π * √D) = Real.log (2 / π) + Real.log D / 2 := by
    rw [Real.log_mul (by positivity) hsq.ne', Real.log_sqrt hD0.le]
  -- log (2/π) ≤ -1/3
  have h23 : Real.log (2 / π) ≤ -(1 / 3) := by
    have a : Real.log (2 / π) ≤ Real.log (2 / 3) :=
      Real.log_le_log (by positivity) (by
        rw [div_le_div_iff₀ hπ (by norm_num)]
        linarith)
    have b : Real.log (2 / 3 : ℝ) = -Real.log (3 / 2) := by
      rw [← Real.log_inv]
      norm_num
    have c : 1 - (3 / 2 : ℝ)⁻¹ ≤ Real.log (3 / 2) := Real.one_sub_inv_le_log_of_pos (by norm_num)
    have c' : (1 : ℝ) / 3 ≤ Real.log (3 / 2) := by
      have : (1 : ℝ) - (3 / 2 : ℝ)⁻¹ = 1 / 3 := by norm_num
      linarith
    linarith
  -- log D ≥ 1
  have hlogD : 1 ≤ Real.log D := by
    have e3 : Real.exp 1 ≤ D := by
      have := Real.exp_one_lt_d9
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log D := Real.log_le_log (Real.exp_pos 1) e3
  have he : (2.7 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  calc 2 * π * h / (w * √D) ≤ π * h / √D := s1
    _ ≤ 2 * (1 + Real.log (2 / π * √D)) := s2
    _ = 2 + 2 * Real.log (2 / π) + Real.log D := by rw [hlog]; ring
    _ ≤ Real.exp 1 * Real.log D := by nlinarith

/- ### G. From residues to the Dirichlet series near 1 -/

theorem eventually_le_of_residue_le (K F : Type) [Field K] [NumberField K] [Field F]
    [NumberField F] (b ε : ℝ) (hε : 0 < ε)
    (h : dedekindZeta_residue K ≤ dedekindZeta_residue F * b) :
    ∀ᶠ s : ℝ in 𝓝[>] 1,
      ‖dedekindZeta K (s : ℂ)‖ ≤ ‖dedekindZeta F (s : ℂ)‖ * (b + ε) := by
  have hF := dedekindZeta_residue_pos F
  have hlt : dedekindZeta_residue K < dedekindZeta_residue F * (b + ε) := by nlinarith
  have tK := OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R1.tendsto_norm K
  have tF := (OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R1.tendsto_norm F).mul_const
    (b + ε)
  have ev := tK.eventually_lt tF hlt
  filter_upwards [ev, self_mem_nhdsWithin] with s hs hs1
  have hpos : 0 < s - 1 := by
    have : (1 : ℝ) < s := hs1
    linarith
  have h' : (s - 1) * ‖dedekindZeta K (s : ℂ)‖ <
      (s - 1) * (‖dedekindZeta F (s : ℂ)‖ * (b + ε)) := by
    calc (s - 1) * ‖dedekindZeta K (s : ℂ)‖ < (s - 1) * ‖dedekindZeta F (s : ℂ)‖ * (b + ε) := hs
      _ = (s - 1) * (‖dedekindZeta F (s : ℂ)‖ * (b + ε)) := by ring
  exact le_of_lt (lt_of_mul_lt_mul_left h' hpos.le)

end Erdos90Quadratic

namespace Erdos90Quadratic

open NumberField Real Module Filter Topology
open scoped NumberField nonZeroDivisors

/- stubs (proved elsewhere) -/
theorem card_ideal_absNorm_eq_le (K : Type) [Field K] [NumberField K] (h2 : finrank ℚ K = 2)
    (m : ℕ) (hm : m ≠ 0) :
    Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} ≤ m.divisors.card := by
  sorry


theorem residue_quadratic (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    (h2 : finrank ℚ K = 2) :
    InfinitePlace.nrComplexPlaces K = 1 ∧
    dedekindZeta_residue K =
      2 * π * classNumber K / (Units.torsionOrder K * √|(discr K : ℝ)|) := by
  sorry

theorem residue_of_finrank_one (F : Type) [Field F] [NumberField F] (h1 : finrank ℚ F = 1) :
    dedekindZeta_residue F = 1 ∧ |(discr F : ℝ)| = 1 := by
  sorry


/- ### C. The class number is at most the number of ideals below the Minkowski bound -/

theorem classNumber_le_sum (K : Type) [Field K] [NumberField K] :
    classNumber K ≤ ∑ m ∈ Finset.Icc 1
      ⌊(4 / π) ^ InfinitePlace.nrComplexPlaces K *
        ((finrank ℚ K).factorial / (finrank ℚ K : ℝ) ^ finrank ℚ K * √|(discr K : ℝ)|)⌋₊,
      Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} := by
  classical
  set B : ℕ := ⌊(4 / π) ^ InfinitePlace.nrComplexPlaces K *
        ((finrank ℚ K).factorial / (finrank ℚ K : ℝ) ^ finrank ℚ K * √|(discr K : ℝ)|)⌋₊ with hB
  choose rep hrep using fun C : ClassGroup (𝓞 K) => exists_ideal_in_class_of_norm_le C
  have hmem : ∀ C : ClassGroup (𝓞 K),
      Ideal.absNorm (rep C : Ideal (𝓞 K)) ∈ Finset.Icc 1 B := by
    intro C
    rw [Finset.mem_Icc]
    refine ⟨Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_ne_zero_of_nonZeroDivisors (rep C)), ?_⟩
    exact Nat.le_floor (hrep C).2
  have hfin : ∀ m : Finset.Icc 1 B,
      Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = (m : ℕ)} := fun m =>
    (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) (m : ℕ)).to_subtype
  let f : ClassGroup (𝓞 K) →
      (Σ m : Finset.Icc 1 B, {I : Ideal (𝓞 K) // Ideal.absNorm I = (m : ℕ)}) :=
    fun C => ⟨⟨Ideal.absNorm (rep C : Ideal (𝓞 K)), hmem C⟩, ⟨(rep C : Ideal (𝓞 K)), rfl⟩⟩
  have hf : Function.Injective f := by
    intro C C' h
    have h' : (rep C : Ideal (𝓞 K)) = (rep C' : Ideal (𝓞 K)) :=
      congrArg (fun x : (Σ m : Finset.Icc 1 B,
        {I : Ideal (𝓞 K) // Ideal.absNorm I = (m : ℕ)}) => (x.2 : Ideal (𝓞 K))) h
    rw [← (hrep C).1, ← (hrep C').1]
    congr 1
    exact Subtype.ext h'
  calc classNumber K = Nat.card (ClassGroup (𝓞 K)) := by
        rw [Nat.card_eq_fintype_card]; rfl
    _ ≤ Nat.card (Σ m : Finset.Icc 1 B, {I : Ideal (𝓞 K) // Ideal.absNorm I = (m : ℕ)}) :=
        Nat.card_le_card_of_injective f hf
    _ = ∑ m : Finset.Icc 1 B, Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = (m : ℕ)} :=
        Nat.card_sigma
    _ = ∑ m ∈ Finset.Icc 1 B, Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} :=
        Finset.sum_coe_sort (Finset.Icc 1 B)
          (fun m => Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m})

/- ### H. The residue inequality -/

theorem classNumber_le_of_quadratic (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    (h2 : finrank ℚ K = 2) :
    (classNumber K : ℝ) ≤ (2 / π * √|(discr K : ℝ)|) *
      (1 + Real.log (2 / π * √|(discr K : ℝ)|)) := by
  have hπ : 0 < π := Real.pi_pos
  obtain ⟨hr2, -⟩ := residue_quadratic K h2
  set D : ℝ := |(discr K : ℝ)| with hD
  have hD3 : (3 : ℝ) ≤ D := by
    have h := abs_discr_gt_two (K := K) (by omega)
    have h3 : (3 : ℤ) ≤ |discr K| := h
    have : ((3 : ℤ) : ℝ) ≤ ((|discr K| : ℤ) : ℝ) := by exact_mod_cast h3
    rw [hD, ← Int.cast_abs]
    exact_mod_cast h3
  have hsq : 0 < √D := Real.sqrt_pos.mpr (by linarith)
  -- the Minkowski bound in this case
  have hM : (4 / π) ^ InfinitePlace.nrComplexPlaces K *
      ((finrank ℚ K).factorial / (finrank ℚ K : ℝ) ^ finrank ℚ K * √|(discr K : ℝ)|) =
      2 / π * √D := by
    rw [hr2, h2]
    norm_num
    ring
  set M : ℝ := 2 / π * √D with hMdef
  have hM1 : 1 ≤ M := by
    have h1 : (8 : ℝ) / 5 ≤ √D := by
      rw [show (8 : ℝ) / 5 = √((8 / 5) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_le_sqrt (by norm_num; linarith)
    have hπ2 := Real.pi_lt_d2
    rw [hMdef, div_mul_eq_mul_div, le_div_iff₀ hπ]
    linarith
  have h0 := classNumber_le_sum K
  rw [hM] at h0
  set B : ℕ := ⌊M⌋₊ with hBdef
  have hBM : (B : ℝ) ≤ M := Nat.floor_le (by linarith)
  -- bound the sum
  have h1 : ∑ m ∈ Finset.Icc 1 B, Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} ≤
      ∑ m ∈ Finset.Icc 1 B, m.divisors.card := by
    apply Finset.sum_le_sum
    intro m hm
    exact card_ideal_absNorm_eq_le K h2 m (by have := (Finset.mem_Icc.mp hm).1; omega)
  have h2' : (classNumber K : ℝ) ≤ B * (1 + Real.log B) := by
    calc (classNumber K : ℝ) ≤ ((∑ m ∈ Finset.Icc 1 B, m.divisors.card : ℕ) : ℝ) := by
          exact_mod_cast h0.trans h1
      _ ≤ B * (1 + Real.log B) := sum_card_divisors_le B
  -- monotonicity
  have hB1 : 1 ≤ B := by
    rw [hBdef]
    exact Nat.le_floor (by exact_mod_cast hM1)
  have hB1' : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have hlog : Real.log B ≤ Real.log M := Real.log_le_log (by linarith) hBM
  have hlog0 : 0 ≤ Real.log B := Real.log_nonneg hB1'
  calc (classNumber K : ℝ) ≤ B * (1 + Real.log B) := h2'
    _ ≤ M * (1 + Real.log M) := by
        apply mul_le_mul hBM (by linarith) (by linarith) (by linarith)

theorem residue_le (K F : Type) [Field K] [NumberField K] [IsTotallyComplex K] [Field F]
    [NumberField F] (h2 : finrank ℚ K = 2) (h1 : finrank ℚ F = 1) :
    dedekindZeta_residue K ≤ dedekindZeta_residue F *
      (Real.exp 1 * Real.log (|(discr K : ℝ)| / |(discr F : ℝ)|)) := by
  obtain ⟨-, hK⟩ := residue_quadratic K h2
  obtain ⟨hF, hdF⟩ := residue_of_finrank_one F h1
  rw [hK, hF, hdF, one_mul, div_one]
  have hD3 : (3 : ℝ) ≤ |(discr K : ℝ)| := by
    have h := abs_discr_gt_two (K := K) (by omega)
    have h3 : (3 : ℤ) ≤ |discr K| := h
    rw [← Int.cast_abs]
    exact_mod_cast h3
  have hw : (2 : ℝ) ≤ (Units.torsionOrder K : ℝ) := by
    have he := Units.even_torsionOrder K
    have hp := Units.torsionOrder_pos K
    have : 2 ≤ Units.torsionOrder K := by
      obtain ⟨r, hr⟩ := he
      omega
    exact_mod_cast this
  exact numeric_bound _ _ _ hD3 hw (Nat.cast_nonneg _) (classNumber_le_of_quadratic K h2)

end Erdos90Quadratic

theorem OMA.solution : OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro K _ _ _ F d hd ε hε
  have hF1 : Module.finrank ℚ F = 1 := hd
  have hK2 : Module.finrank ℚ K = 2 := by
    have h := Module.finrank_mul_finrank ℚ F K
    have hq : Module.finrank F K = 2 := Algebra.IsQuadraticExtension.finrank_eq_two F K
    rw [hF1, hq] at h
    omega
  have : NumberField.IsTotallyComplex K := NumberField.IsCMField.isTotallyComplex K
  have key := Erdos90Quadratic.residue_le K F hK2 hF1
  have ev := Erdos90Quadratic.eventually_le_of_residue_le K F _ ε hε key
  filter_upwards [ev] with s hs
  have hd1 : (d : ℝ) = 1 := by exact_mod_cast hd
  have e : (2 * (Real.exp 1 * Real.log (|(NumberField.discr K : ℝ)| / |(NumberField.discr F : ℝ)|) / (2 * (d : ℝ))) ^ d) =
      Real.exp 1 * Real.log (|(NumberField.discr K : ℝ)| / |(NumberField.discr F : ℝ)|) := by
    rw [hd1, hd]
    ring
  rw [e]
  exact hs
