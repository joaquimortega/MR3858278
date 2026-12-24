/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ContractiveHardy.Bergman.Transfer

/-!
# Lemma 2, Theorem 1 and Corollary 3

The logarithmic convexity (8) of the norms of `A²_α` with the case of equality, and its consequence:
the inequality (6) for the exponent `α` gives (6) for the exponents `kα`. For `α = 1` this is the
inequality of Carleman and Burbea.

## Implementation notes

* In the converse part of `lemma2_eq_iff` the norms of `c (1 - w z)^{-α}` are computed from the
  binomial series (2): `‖f‖ = |c| (1 - |w|²)^{-α/2}`; so the formula (9) is not needed there.
* In the direct part the first coefficients `a_0`, `b_0` are not zero, because `a_i b_j` is
  proportional both to `a_0 b_{i+j}` and to `a_{i+j} b_0`.
* There is equality in Lemma 2 also if one of the functions is zero, and always for a single
  function; so `lemma2_eq_iff` has the first case as an alternative and asks for two functions.
-/

open MeasureTheory Metric Set Filter Topology AddCircle
open scoped ENNReal NNReal Real

public section

namespace ContractiveHardy

variable {f g : ℂ → ℂ} {α β p : ℝ}

/-- The term of the index `n` in the square of `coeffNorm α f`. -/
private noncomputable def coeffTerm (α : ℝ) (f : ℂ → ℂ) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (‖taylorCoeff f n‖ ^ 2 / binomCoeff α n)

/-- The coefficient norm in terms of `coeffTerm`. -/
private theorem coeffNorm_eq_tsum (α : ℝ) (f : ℂ → ℂ) :
    coeffNorm α f = (∑' n, coeffTerm α f n) ^ (1 / 2 : ℝ) := (rfl)

/-- If the coefficient norm is finite, so is the sum of its terms. -/
private theorem tsum_coeffTerm_ne_top (h : coeffNorm α f ≠ ∞) : ∑' n, coeffTerm α f n ≠ ∞ :=
  fun h' ↦ h (by rw [coeffNorm_eq_tsum, h', ENNReal.top_rpow_of_pos (by positivity)])

/-- The sum of the products `|a_i|² |b_j|² / (c_α(i) c_β(j))`, `i + j = n`. -/
private theorem sum_coeffTerm_mul (hα : 0 < α) (hβ : 0 < β) (n : ℕ) :
    ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, coeffTerm α f ij.1 * coeffTerm β g ij.2 =
      ENNReal.ofReal (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        ‖taylorCoeff f ij.1 * taylorCoeff g ij.2‖ ^ 2 /
          (binomCoeff α ij.1 * binomCoeff β ij.2)) := by
  have h1 := binomCoeff_pos hα
  have h2 := binomCoeff_pos hβ
  rw [ENNReal.ofReal_sum_of_nonneg fun ij _ ↦
    div_nonneg (sq_nonneg _) (mul_pos (h1 _) (h2 _)).le]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [coeffTerm, coeffTerm, ← ENNReal.ofReal_mul (div_nonneg (sq_nonneg _) (h1 _).le),
    norm_mul, mul_pow, div_mul_div_comm]

/-- The Cauchy--Schwarz inequality for one coefficient of a product. -/
private theorem coeffTerm_mul_le (hα : 0 < α) (hβ : 0 < β)
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hg : DifferentiableOn ℂ g (ball 0 1)) (n : ℕ) :
    coeffTerm (α + β) (fun z ↦ f z * g z) n ≤
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, coeffTerm α f ij.1 * coeffTerm β g ij.2 := by
  have h1 := binomCoeff_pos hα
  have h2 := binomCoeff_pos hβ
  rw [sum_coeffTerm_mul hα hβ, coeffTerm, taylorCoeff_mul hf hg, binomCoeff_add]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (Finset.sq_sum_div_le_sum_sq_div _ _
    fun ij _ ↦ mul_pos (h1 _) (h2 _)))
  gcongr
  · exact Finset.sum_nonneg fun ij _ ↦ (mul_pos (h1 _) (h2 _)).le
  · exact norm_sum_le _ _

/-- The inequality (8) for two functions. -/
theorem coeffNorm_mul_le (hα : 1 ≤ α) (hβ : 1 ≤ β) (hf : DifferentiableOn ℂ f (ball 0 1))
    (hg : DifferentiableOn ℂ g (ball 0 1)) :
    coeffNorm (α + β) (fun z ↦ f z * g z) ≤ coeffNorm α f * coeffNorm β g := by
  rw [coeffNorm_eq_tsum, coeffNorm_eq_tsum, coeffNorm_eq_tsum,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← tsum_sum_antidiagonal_mul]
  gcongr with n
  exact coeffTerm_mul_le (one_pos.trans_le hα) (one_pos.trans_le hβ) hf hg n

/-- A nonempty sum of exponents `α_i ≥ 1` is at least one. -/
private theorem one_le_sum_exponent {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {α : ι → ℝ}
    (hα : ∀ i, 1 ≤ α i) : 1 ≤ ∑ i ∈ s, α i := by
  obtain ⟨i, hi⟩ := hs
  exact (hα i).trans (Finset.single_le_sum (fun j _ ↦ zero_le_one.trans (hα j)) hi)

/-- The inequality (8) for the functions of a nonempty finite set, in terms of the coefficients. -/
private theorem coeffNorm_prod_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {α : ι → ℝ}
    (hα : ∀ i, 1 ≤ α i) {f : ι → ℂ → ℂ} (hf : ∀ i, DifferentiableOn ℂ (f i) (ball 0 1)) :
    coeffNorm (∑ i ∈ s, α i) (fun z ↦ ∏ i ∈ s, f i z) ≤ ∏ i ∈ s, coeffNorm (α i) (f i) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s ha hs ih =>
    simp only [Finset.sum_cons, Finset.prod_cons]
    exact (coeffNorm_mul_le (hα a) (one_le_sum_exponent hs hα) (hf a)
      (DifferentiableOn.fun_finsetProd fun i _ ↦ hf i)).trans (by gcongr)

/-- **Lemma 2**, the inequality (8). -/
theorem lemma2 {ι : Type*} [Fintype ι] [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 1 ≤ α i) {f : ι → ℂ → ℂ}
    (hf : ∀ i, DifferentiableOn ℂ (f i) (ball 0 1)) :
    bergmanNorm 2 (∑ i, α i) (fun z ↦ ∏ i, f i z) ≤ ∏ i, bergmanNorm 2 (α i) (f i) := by
  rw [← coeffNorm_eq_bergmanNorm (one_le_sum_exponent Finset.univ_nonempty hα)
    (DifferentiableOn.fun_finsetProd fun i _ ↦ hf i),
    Finset.prod_congr rfl fun i _ ↦ (coeffNorm_eq_bergmanNorm (hα i) (hf i)).symm]
  exact coeffNorm_prod_le Finset.univ_nonempty hα hf

/-- The coefficient norm of a function that vanishes in the disc is zero. -/
private theorem coeffNorm_eq_zero_of_eqOn (h : EqOn f 0 (ball 0 1)) : coeffNorm α f = 0 := by
  have h0 : ∀ n, taylorCoeff f n = 0 :=
    (forall_taylorCoeff_eq_zero_iff ((differentiableOn_const (c := (0 : ℂ))).congr h)).2 h
  simp [coeffNorm, h0]

/-- Only the zero function has coefficient norm zero. -/
private theorem eqOn_of_coeffNorm_eq_zero (hα : 0 < α) (hf : DifferentiableOn ℂ f (ball 0 1))
    (h : coeffNorm α f = 0) : EqOn f 0 (ball 0 1) := by
  refine (forall_taylorCoeff_eq_zero_iff hf).1 fun n ↦ ?_
  rw [coeffNorm_eq_tsum, ENNReal.rpow_eq_zero_iff_of_pos (by positivity),
    tsum_eq_zero_iff] at h
  have := ENNReal.ofReal_eq_zero.1 (h n)
  rw [div_le_iff₀ (binomCoeff_pos hα n), zero_mul] at this
  simpa using sq_nonpos_iff _ |>.1 this

/-- The binomial series (2) at a real point. -/
private theorem hasSum_binomCoeff_real (α : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    HasSum (fun n ↦ binomCoeff α n * r ^ n) ((1 - r) ^ (-α)) := by
  have h := hasSum_binomCoeff α (z := (r : ℂ)) (by rwa [Complex.norm_real, Real.norm_of_nonneg hr0])
  have h1 : (1 : ℂ) / (1 - r) ^ (α : ℂ) = (((1 - r) ^ (-α) : ℝ) : ℂ) := by
    rw [Real.rpow_neg (sub_nonneg.2 hr.le), Complex.ofReal_inv,
      Complex.ofReal_cpow (sub_nonneg.2 hr.le), one_div, Complex.ofReal_sub, Complex.ofReal_one]
  rw [h1] at h
  exact Complex.hasSum_ofReal.1 (by simpa using h)

/-- The Taylor series of `c (1 - w z)^{-α}`. -/
private theorem hasSum_extremal (α : ℝ) (c : ℂ) {w z : ℂ} (hw : ‖w‖ < 1) (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n ↦ c * binomCoeff α n * w ^ n * z ^ n) (c * (1 - w * z) ^ (-α : ℂ)) := by
  have hwz : ‖w * z‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (mem_ball_zero_iff.1 hz).le).trans_lt hw
  have h := (hasSum_binomCoeff α hwz).mul_left c
  rw [one_div, ← Complex.cpow_neg] at h
  exact h.congr_fun fun n ↦ by rw [mul_pow]; ring

/-- The term of the index `n` of the coefficient norm of `a (1 - w z)^{-α}`. -/
private theorem norm_sq_div_binomCoeff (hα : 0 < α) (a w : ℂ) (n : ℕ) :
    ‖a * binomCoeff α n * w ^ n‖ ^ 2 / binomCoeff α n =
      ‖a‖ ^ 2 * (binomCoeff α n * (‖w‖ ^ 2) ^ n) := by
  have := binomCoeff_pos hα n
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg this.le,
    ← pow_mul, mul_comm 2 n, pow_mul]
  field_simp

/-- The coefficient norm of `c (1 - w z)^{-α}`. -/
private theorem coeffNorm_extremal (hα : 0 < α) {c w : ℂ} (hw : ‖w‖ < 1)
    (hf : EqOn f (fun z ↦ c * (1 - w * z) ^ (-α : ℂ)) (ball 0 1)) :
    coeffNorm α f = ENNReal.ofReal (‖c‖ * (1 - ‖w‖ ^ 2) ^ (-α / 2)) := by
  have hcoeff : ∀ n, taylorCoeff f n = c * binomCoeff α n * w ^ n :=
    taylorCoeff_eq_of_hasSum fun z hz ↦ hf hz ▸ hasSum_extremal α c hw hz
  have hw2 : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
  have hpos : 0 < 1 - ‖w‖ ^ 2 := sub_pos.2 hw2
  have hs := (hasSum_binomCoeff_real α (sq_nonneg ‖w‖) hw2).mul_left (‖c‖ ^ 2)
  have hnn : ∀ n, 0 ≤ ‖c‖ ^ 2 * (binomCoeff α n * (‖w‖ ^ 2) ^ n) := fun n ↦ by
    have := binomCoeff_pos hα n
    positivity
  rw [coeffNorm_eq_tsum]
  simp only [coeffTerm, hcoeff, norm_sq_div_binomCoeff hα]
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hs.summable, hs.tsum_eq,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    Real.mul_rpow (sq_nonneg _) (Real.rpow_nonneg hpos.le _), ← Real.rpow_natCast ‖c‖,
    ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul hpos.le]
  norm_num [div_eq_mul_inv]

/-- Equality in the Cauchy--Schwarz inequality with positive weights. -/
private theorem eq_of_sq_norm_sum_eq {ι : Type*} {s : Finset ι} {u : ι → ℂ} {v : ι → ℝ}
    (hv : ∀ i ∈ s, 0 < v i)
    (h : ‖∑ i ∈ s, u i‖ ^ 2 / ∑ i ∈ s, v i = ∑ i ∈ s, ‖u i‖ ^ 2 / v i) {i : ι} (hi : i ∈ s) :
    u i = (v i / ∑ j ∈ s, v j : ℝ) * ∑ j ∈ s, u j := by
  set S := ∑ j ∈ s, v j with hS
  set U := ∑ j ∈ s, u j with hU
  have hS0 : 0 < S := Finset.sum_pos hv ⟨i, hi⟩
  have hterm : ∀ j ∈ s, ‖u j - (v j / S : ℝ) * U‖ ^ 2 / v j =
      ‖u j‖ ^ 2 / v j - 2 / S * (u j * starRingEnd ℂ U).re + v j * (‖U‖ ^ 2 / S ^ 2) := by
    intro j hj
    have := (hv j hj).ne'
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub, map_mul,
      map_mul, Complex.conj_ofReal, Complex.normSq_ofReal, mul_left_comm, Complex.re_ofReal_mul]
    field_simp
    ring
  have hre : ∑ j ∈ s, (u j * starRingEnd ℂ U).re = ‖U‖ ^ 2 := by
    rw [← Complex.re_sum, ← Finset.sum_mul, ← hU, Complex.mul_conj, Complex.ofReal_re,
      Complex.sq_norm]
  have hzero : ∑ j ∈ s, ‖u j - (v j / S : ℝ) * U‖ ^ 2 / v j = 0 := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← h,
      ← Finset.mul_sum, hre, ← Finset.sum_mul, ← hS]
    field_simp
    ring
  have := (Finset.sum_eq_zero_iff_of_nonneg
    fun j hj ↦ div_nonneg (sq_nonneg _) (hv j hj).le).1 hzero i hi
  rw [div_eq_zero_iff, or_iff_left (hv i hi).ne', sq_eq_zero_iff, norm_eq_zero,
    sub_eq_zero] at this
  exact this

/-- In the case of equality in (8) for two functions, `a_i b_j / (c_α(i) c_β(j))` depends only on
`i + j`. -/
private theorem div_mul_div_eq_of_coeffNorm_mul_eq (hα : 1 ≤ α) (hβ : 1 ≤ β)
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hg : DifferentiableOn ℂ g (ball 0 1))
    (hfn : coeffNorm α f ≠ ∞) (hgn : coeffNorm β g ≠ ∞)
    (h : coeffNorm (α + β) (fun z ↦ f z * g z) = coeffNorm α f * coeffNorm β g)
    {i j k l : ℕ} (hijkl : i + j = k + l) :
    taylorCoeff f i / binomCoeff α i * (taylorCoeff g j / binomCoeff β j) =
      taylorCoeff f k / binomCoeff α k * (taylorCoeff g l / binomCoeff β l) := by
  have hα0 : 0 < α := one_pos.trans_le hα
  have hβ0 : 0 < β := one_pos.trans_le hβ
  have h1 := binomCoeff_pos hα0
  have h2 := binomCoeff_pos hβ0
  have hsum : ∑' n, coeffTerm (α + β) (fun z ↦ f z * g z) n =
      ∑' n, ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        coeffTerm α f ij.1 * coeffTerm β g ij.2 := by
    rw [coeffNorm_eq_tsum, coeffNorm_eq_tsum, coeffNorm_eq_tsum,
      ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← tsum_sum_antidiagonal_mul] at h
    exact ENNReal.rpow_left_injective (by norm_num : (1 / 2 : ℝ) ≠ 0) h
  have hfin : ∑' n, coeffTerm (α + β) (fun z ↦ f z * g z) n ≠ ∞ := by
    rw [hsum, tsum_sum_antidiagonal_mul]
    exact ENNReal.mul_ne_top (tsum_coeffTerm_ne_top hfn) (tsum_coeffTerm_ne_top hgn)
  have heq : ∀ n, coeffTerm (α + β) (fun z ↦ f z * g z) n =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        coeffTerm α f ij.1 * coeffTerm β g ij.2 := by
    intro n
    refine (coeffTerm_mul_le hα0 hβ0 hf hg n).eq_of_not_lt fun hlt ↦ ?_
    exact (ENNReal.tsum_lt_tsum hfin (coeffTerm_mul_le hα0 hβ0 hf hg) hlt).ne hsum
  have key : ∀ n, ∀ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
      taylorCoeff f ij.1 / binomCoeff α ij.1 * (taylorCoeff g ij.2 / binomCoeff β ij.2) =
        (∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, taylorCoeff f kl.1 * taylorCoeff g kl.2) /
          binomCoeff (α + β) n := by
    intro n ij hij
    have hn := heq n
    rw [sum_coeffTerm_mul hα0 hβ0, coeffTerm, taylorCoeff_mul hf hg, binomCoeff_add,
      ENNReal.ofReal_eq_ofReal_iff
        (div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun x _ ↦ (mul_pos (h1 _) (h2 _)).le))
        (Finset.sum_nonneg fun x _ ↦ div_nonneg (sq_nonneg _) (mul_pos (h1 _) (h2 _)).le)] at hn
    have := eq_of_sq_norm_sum_eq (fun x _ ↦ mul_pos (h1 _) (h2 _)) hn hij
    rw [← binomCoeff_add] at this
    have c1 : (binomCoeff α ij.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (h1 _).ne'
    have c2 : (binomCoeff β ij.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (h2 _).ne'
    rw [div_mul_div_comm, this]
    push_cast
    field_simp
  rw [key _ (i, j) (Finset.HasAntidiagonal.mem_antidiagonal.2 rfl),
    key _ (k, l) (Finset.HasAntidiagonal.mem_antidiagonal.2 hijkl.symm)]

/-- Two sequences, not identically zero, whose products `A_i B_j` depend only on `i + j` are
geometric with the same ratio. -/
private theorem exists_eq_mul_pow_of_mul_eq {A B : ℕ → ℂ} (hA : ∃ i, A i ≠ 0) (hB : ∃ j, B j ≠ 0)
    (h : ∀ {i j k l : ℕ}, i + j = k + l → A i * B j = A k * B l) :
    A 0 ≠ 0 ∧ ∃ w, (∀ n, A n = A 0 * w ^ n) ∧ ∀ n, B n = B 0 * w ^ n := by
  obtain ⟨i, hi⟩ := hA
  obtain ⟨j, hj⟩ := hB
  have hA0 : A 0 ≠ 0 := fun h0 ↦ mul_ne_zero hi hj <| by
    rw [h (show i + j = 0 + (i + j) by lia), h0, zero_mul]
  have hB0 : B 0 ≠ 0 := fun h0 ↦ mul_ne_zero hi hj <| by
    rw [h (show i + j = (i + j) + 0 by lia), h0, mul_zero]
  have hAn : ∀ n, A n = A 0 * (B 1 / B 0) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have : A (n + 1) = A n * (B 1 / B 0) := by
        rw [mul_div_assoc', eq_div_iff hB0]
        exact h rfl
      rw [this, ih, pow_succ, mul_assoc]
  refine ⟨hA0, B 1 / B 0, hAn, fun n ↦ mul_left_cancel₀ hA0 ?_⟩
  rw [h (show 0 + n = n + 0 by lia), hAn n]
  ring

/-- The function `a (1 - w z)^{-α}` has infinite coefficient norm if `|w| ≥ 1`. -/
private theorem norm_lt_one_of_coeffNorm_ne_top (hα : 1 ≤ α) {a w : ℂ} (ha : a ≠ 0)
    (h : ∀ n, taylorCoeff f n = a * binomCoeff α n * w ^ n) (hf : coeffNorm α f ≠ ∞) :
    ‖w‖ < 1 := by
  have hle : ∀ n, ENNReal.ofReal (‖a‖ ^ 2 * (‖w‖ ^ 2) ^ n) ≤ coeffTerm α f n := by
    intro n
    rw [coeffTerm, h, norm_sq_div_binomCoeff (one_pos.trans_le hα)]
    gcongr
    exact le_mul_of_one_le_left (by positivity) (one_le_binomCoeff hα n)
  have hs : Summable fun n ↦ ‖a‖ ^ 2 * (‖w‖ ^ 2) ^ n :=
    (ENNReal.summable_toReal (ne_top_of_le_ne_top (tsum_coeffTerm_ne_top hf)
      (tsum_le_tsum hle))).congr fun n ↦ ENNReal.toReal_ofReal (by positivity)
  rw [summable_mul_left_iff (pow_ne_zero 2 (norm_ne_zero_iff.2 ha)),
    summable_geometric_iff_norm_lt_one, Real.norm_of_nonneg (sq_nonneg _)] at hs
  exact (sq_lt_one_iff₀ (norm_nonneg _)).1 hs

/-- The case of equality in (8) for two functions which are not zero. -/
private theorem exists_of_coeffNorm_mul_eq (hα : 1 ≤ α) (hβ : 1 ≤ β)
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hg : DifferentiableOn ℂ g (ball 0 1))
    (hfn : coeffNorm α f ≠ ∞) (hgn : coeffNorm β g ≠ ∞)
    (hf0 : ¬EqOn f 0 (ball 0 1)) (hg0 : ¬EqOn g 0 (ball 0 1))
    (h : coeffNorm (α + β) (fun z ↦ f z * g z) = coeffNorm α f * coeffNorm β g) :
    ∃ a b w : ℂ, ‖w‖ < 1 ∧ w = taylorCoeff f 1 / (α * taylorCoeff f 0) ∧
      EqOn f (fun z ↦ a * (1 - w * z) ^ (-α : ℂ)) (ball 0 1) ∧
      EqOn g (fun z ↦ b * (1 - w * z) ^ (-β : ℂ)) (ball 0 1) := by
  have hα0 : 0 < α := one_pos.trans_le hα
  have hβ0 : 0 < β := one_pos.trans_le hβ
  have cα : ∀ n, (binomCoeff α n : ℂ) ≠ 0 := fun n ↦
    Complex.ofReal_ne_zero.2 (binomCoeff_pos hα0 n).ne'
  have cβ : ∀ n, (binomCoeff β n : ℂ) ≠ 0 := fun n ↦
    Complex.ofReal_ne_zero.2 (binomCoeff_pos hβ0 n).ne'
  set A : ℕ → ℂ := fun n ↦ taylorCoeff f n / binomCoeff α n with hA
  set B : ℕ → ℂ := fun n ↦ taylorCoeff g n / binomCoeff β n with hB
  obtain ⟨hA0, w, hAn, hBn⟩ : A 0 ≠ 0 ∧ ∃ w, (∀ n, A n = A 0 * w ^ n) ∧ ∀ n, B n = B 0 * w ^ n := by
    refine exists_eq_mul_pow_of_mul_eq ?_ ?_
      (div_mul_div_eq_of_coeffNorm_mul_eq hα hβ hf hg hfn hgn h)
    · by_contra! hc
      refine hf0 ((forall_taylorCoeff_eq_zero_iff hf).1 fun n ↦ ?_)
      simpa [hA, cα] using hc n
    · by_contra! hc
      refine hg0 ((forall_taylorCoeff_eq_zero_iff hg).1 fun n ↦ ?_)
      simpa [hB, cβ] using hc n
  have hfc : ∀ n, taylorCoeff f n = A 0 * binomCoeff α n * w ^ n := fun n ↦ by
    rw [mul_right_comm, ← hAn, hA, div_mul_cancel₀ _ (cα n)]
  have hgc : ∀ n, taylorCoeff g n = B 0 * binomCoeff β n * w ^ n := fun n ↦ by
    rw [mul_right_comm, ← hBn, hB, div_mul_cancel₀ _ (cβ n)]
  have hw1 : ‖w‖ < 1 := norm_lt_one_of_coeffNorm_ne_top hα hA0 hfc hfn
  refine ⟨A 0, B 0, w, hw1, ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [hfc 1, hfc 0, binomCoeff_index_one, binomCoeff_zero, pow_one, pow_zero,
      Complex.ofReal_one, mul_one, mul_one]
    have : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hα0.ne'
    field_simp
  · refine (hasSum_taylorCoeff hf hz).unique ?_
    exact (hasSum_extremal α _ hw1 hz).congr_fun fun n ↦ by rw [hfc]
  · refine (hasSum_taylorCoeff hg hz).unique ?_
    exact (hasSum_extremal β _ hw1 hz).congr_fun fun n ↦ by rw [hgc]

/-- In the case of equality in (8) for several functions, there is equality for every pair. -/
private theorem coeffNorm_pair_eq {ι : Type*} [Fintype ι] {α : ι → ℝ}
    (hα : ∀ i, 1 ≤ α i) {f : ι → ℂ → ℂ} (hf : ∀ i, DifferentiableOn ℂ (f i) (ball 0 1))
    (h0 : ∀ i, coeffNorm (α i) (f i) ≠ 0) (htop : ∀ i, coeffNorm (α i) (f i) ≠ ∞)
    (h : coeffNorm (∑ i, α i) (fun z ↦ ∏ i, f i z) = ∏ i, coeffNorm (α i) (f i))
    {i j : ι} (hij : i ≠ j) :
    coeffNorm (α i + α j) (fun z ↦ f i z * f j z) =
      coeffNorm (α i) (f i) * coeffNorm (α j) (f j) := by
  classical
  refine le_antisymm (coeffNorm_mul_le (hα i) (hα j) (hf i) (hf j)) ?_
  set t := (Finset.univ.erase i).erase j with ht
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
  have hprod : ∀ {M : Type} [CommMonoid M] (φ : ι → M),
      ∏ k, φ k = φ i * φ j * ∏ k ∈ t, φ k := by
    intro M _ φ
    rw [← Finset.mul_prod_erase _ φ (Finset.mem_univ i), ← Finset.mul_prod_erase _ φ hj,
      mul_assoc]
  have hsum : ∑ k, α k = α i + α j + ∑ k ∈ t, α k := by
    rw [← Finset.add_sum_erase _ α (Finset.mem_univ i), ← Finset.add_sum_erase _ α hj, add_assoc]
  have hfun : (fun z ↦ ∏ k, f k z) = fun z ↦ f i z * f j z * ∏ k ∈ t, f k z :=
    funext fun z ↦ hprod fun k ↦ f k z
  rw [hprod fun k ↦ coeffNorm (α k) (f k), hsum, hfun] at h
  rcases t.eq_empty_or_nonempty with ht0 | ht0
  · simp only [ht0, Finset.prod_empty, Finset.sum_empty, mul_one, add_zero] at h
    exact h.ge
  have hle : coeffNorm (α i + α j + ∑ k ∈ t, α k) (fun z ↦ f i z * f j z * ∏ k ∈ t, f k z) ≤
      coeffNorm (α i + α j) (fun z ↦ f i z * f j z) * ∏ k ∈ t, coeffNorm (α k) (f k) := by
    refine (coeffNorm_mul_le (f := fun z ↦ f i z * f j z) (g := fun z ↦ ∏ k ∈ t, f k z)
      (by linarith [hα i, hα j]) (one_le_sum_exponent ht0 hα) ((hf i).mul (hf j))
      (DifferentiableOn.fun_finsetProd fun k _ ↦ hf k)).trans ?_
    gcongr
    exact coeffNorm_prod_le ht0 hα hf
  rw [h] at hle
  exact (ENNReal.mul_le_mul_iff_left (Finset.prod_ne_zero_iff.2 fun k _ ↦ h0 k)
    (ENNReal.prod_ne_top fun k _ ↦ htop k)).1 hle

/-- There is equality in (8) for the functions `c_i (1 - w z)^{-α_i}`. -/
private theorem coeffNorm_prod_extremal {ι : Type*} [Fintype ι] [Nonempty ι] {α : ι → ℝ}
    (hα : ∀ i, 1 ≤ α i) {f : ι → ℂ → ℂ} {c : ι → ℂ} {w : ℂ} (hw : ‖w‖ < 1)
    (hc : ∀ i, EqOn (f i) (fun z ↦ c i * (1 - w * z) ^ (-(α i) : ℂ)) (ball 0 1)) :
    coeffNorm (∑ i, α i) (fun z ↦ ∏ i, f i z) = ∏ i, coeffNorm (α i) (f i) := by
  have hpos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hprod : EqOn (fun z ↦ ∏ i, f i z)
      (fun z ↦ (∏ i, c i) * (1 - w * z) ^ (-(∑ i, α i : ℝ) : ℂ)) (ball 0 1) := by
    intro z hz
    simp only
    rw [Finset.prod_congr rfl fun i _ ↦ hc i hz, Finset.prod_mul_distrib]
    simp only [Complex.cpow_def_of_ne_zero (one_sub_mul_ne_zero hw (mem_ball_zero_iff.1 hz).le)]
    rw [← Complex.exp_sum, Complex.ofReal_sum, ← Finset.sum_neg_distrib, Finset.mul_sum]
  rw [coeffNorm_extremal (one_pos.trans_le (one_le_sum_exponent Finset.univ_nonempty hα)) hw hprod,
    Finset.prod_congr rfl fun i _ ↦ coeffNorm_extremal (one_pos.trans_le (hα i)) hw (hc i),
    ← ENNReal.ofReal_prod_of_nonneg fun i _ ↦
      mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hpos.le _),
    Finset.prod_mul_distrib, norm_prod, ← Real.rpow_sum_of_pos hpos, ← Finset.sum_div,
    Finset.sum_neg_distrib]

/-- **Lemma 2**, the case of equality in (8), for at least two functions. The paper does not mention
that there is equality if one of the functions is zero. -/
theorem lemma2_eq_iff {ι : Type*} [Fintype ι] [Nontrivial ι] {α : ι → ℝ} (hα : ∀ i, 1 ≤ α i)
    {f : ι → ℂ → ℂ} (hf : ∀ i, MemBergman 2 (α i) (f i)) :
    bergmanNorm 2 (∑ i, α i) (fun z ↦ ∏ i, f i z) = ∏ i, bergmanNorm 2 (α i) (f i) ↔
      (∃ i, EqOn (f i) 0 (ball 0 1)) ∨
        ∃ c : ι → ℂ, ∃ w ∈ ball (0 : ℂ) 1, ∀ i,
          EqOn (f i) (fun z ↦ c i * (1 - w * z) ^ (-(α i) : ℂ)) (ball 0 1) := by
  classical
  have hd := fun i ↦ (hf i).differentiableOn
  have hsum := one_le_sum_exponent Finset.univ_nonempty hα
  rw [← coeffNorm_eq_bergmanNorm hsum (DifferentiableOn.fun_finsetProd fun i _ ↦ hd i),
    Finset.prod_congr rfl fun i _ ↦ (coeffNorm_eq_bergmanNorm (hα i) (hd i)).symm]
  have htop : ∀ i, coeffNorm (α i) (f i) ≠ ∞ := fun i ↦ by
    rw [coeffNorm_eq_bergmanNorm (hα i) (hd i)]
    exact (hf i).bergmanNorm_lt_top.ne
  by_cases hz : ∃ i, EqOn (f i) 0 (ball 0 1)
  · refine iff_of_true ?_ (Or.inl hz)
    obtain ⟨i, hi⟩ := hz
    rw [coeffNorm_eq_zero_of_eqOn fun z hz ↦ Finset.prod_eq_zero (Finset.mem_univ i) (hi hz),
      Finset.prod_eq_zero (Finset.mem_univ i) (coeffNorm_eq_zero_of_eqOn hi)]
  rw [or_iff_right hz]
  have h0 : ∀ i, coeffNorm (α i) (f i) ≠ 0 := fun i h ↦
    hz ⟨i, eqOn_of_coeffNorm_eq_zero (one_pos.trans_le (hα i)) (hd i) h⟩
  constructor
  · intro h
    obtain ⟨i₀, i₁, hi⟩ := exists_pair_ne ι
    set w := taylorCoeff (f i₀) 1 / (α i₀ * taylorCoeff (f i₀) 0) with hw
    have pair : ∀ j, j ≠ i₀ → ‖w‖ < 1 ∧
        (∃ a : ℂ, EqOn (f i₀) (fun z ↦ a * (1 - w * z) ^ (-(α i₀) : ℂ)) (ball 0 1)) ∧
        ∃ b : ℂ, EqOn (f j) (fun z ↦ b * (1 - w * z) ^ (-(α j) : ℂ)) (ball 0 1) := by
      intro j hj
      obtain ⟨a, b, w', hw1, hw', ha, hb⟩ := exists_of_coeffNorm_mul_eq (hα i₀) (hα j) (hd i₀)
        (hd j) (htop i₀) (htop j) (fun h ↦ hz ⟨i₀, h⟩) (fun h ↦ hz ⟨j, h⟩)
        (coeffNorm_pair_eq hα hd h0 htop h hj.symm)
      obtain rfl : w' = w := hw'
      exact ⟨hw1, ⟨a, ha⟩, b, hb⟩
    have all : ∀ i, ∃ c : ℂ, EqOn (f i) (fun z ↦ c * (1 - w * z) ^ (-(α i) : ℂ)) (ball 0 1) := by
      intro i
      rcases eq_or_ne i i₀ with rfl | h'
      · exact (pair i₁ hi.symm).2.1
      · exact (pair i h').2.2
    choose c hc using all
    exact ⟨c, w, mem_ball_zero_iff.2 (pair i₁ hi.symm).1, hc⟩
  · rintro ⟨c, w, hw, hc⟩
    exact coeffNorm_prod_extremal hα (mem_ball_zero_iff.1 hw) hc

/-- **Corollary 3.** If (6) holds for one pair `p, α`, then
`‖f‖_{A^{kpα}_{kα}} ≤ C_α^{2/p} ‖f‖_{H^p}` for every `p` and every positive integer `k`. -/
theorem corollary3 {p' : ℝ} (hp : 0 < p) (hα : 1 ≤ α) {C : ℝ≥0} (h : HardyBergman p α C)
    (hp' : 0 < p') {k : ℕ} (hk : 1 ≤ k) : HardyBergman p' (k * α) C := by
  rcases hk.eq_or_lt with rfl | hk2
  · rw [Nat.cast_one, one_mul]
    exact (hardyBergman_iff hα hp hp' C).1 h
  have hα0 : 0 < α := one_pos.trans_le hα
  have hq : 0 < 2 / α := div_pos two_pos hα0
  have hk0 : (0 : ℝ) < k := by positivity
  have hkα : 1 < k * α := (Nat.one_lt_cast.2 hk2).trans_le (le_mul_of_one_le_right hk0.le hα)
  refine (hardyBergman_iff hkα.le hq hp' C).1 fun f hf ↦ ?_
  have h2 := (hardyBergman_iff hα hp hq C).1 h f hf
  refine le_trans ?_ h2
  have e1 : 2 / α * (k * α) = 2 * k := by field_simp
  have e2 : 2 / α * α = 2 := by field_simp
  have e3 : ENNReal.ofReal (2 * k) = 2 * ENNReal.ofReal k := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  rw [e1, e2, ENNReal.ofReal_ofNat, ← ENNReal.rpow_le_rpow_iff hk0]
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hL := lemma2 (ι := Fin k) (α := fun _ ↦ α) (fun _ ↦ hα) (f := fun _ ↦ f)
    fun _ ↦ hf.differentiableOn
  simp only [Finset.sum_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hL
  rw [ENNReal.rpow_natCast (bergmanNorm 2 α f)]
  refine le_trans (le_of_eq ?_) hL
  rw [bergmanNorm_of_one_lt hkα, bergmanNorm_of_one_lt hkα, e3,
    ← eLpNorm_norm_rpow f (aestronglyMeasurable_bergmanMeasure _ hf.differentiableOn) hk0]
  refine eLpNorm_congr_norm_ae ?_ ?_ (.of_forall fun z ↦ ?_)
  · exact ((aestronglyMeasurable_bergmanMeasure _ hf.differentiableOn).norm.aemeasurable.pow_const
      _).aestronglyMeasurable
  · exact aestronglyMeasurable_bergmanMeasure _ (hf.differentiableOn.pow k)
  · rw [Real.norm_of_nonneg (by positivity), norm_pow, Real.rpow_natCast]

/-- **Theorem 1 (Carleman–Burbea).** The inequality (6) holds with `C_α = 1` if `α = k` is a
positive integer. -/
theorem theorem1 (hp : 0 < p) {k : ℕ} (hk : 1 ≤ k) : HardyBergman p k 1 := by
  have h1 : HardyBergman p 1 1 := fun f _ ↦ by simp [bergmanNorm_one]
  simpa using corollary3 hp le_rfl h1 hp hk

/-- Conjecture 1 holds for `p = 2 / k`, `k` a positive integer. -/
theorem conjecture1At_two_div {k : ℕ} (hk : 1 ≤ k) : Conjecture1At (2 / k) :=
  (conjecture1At_iff (Nat.one_le_cast.2 hk) two_pos).2 (theorem1 two_pos hk)

/-- **Burbea's inequality**: (3) holds for `p = 1 / k`, `k` a positive integer. -/
theorem burbea {k : ℕ} (hk : 1 ≤ k) : Conjecture1At (1 / k) := by
  have h := conjecture1At_two_div (k := 2 * k) (by lia)
  rwa [Nat.cast_mul, Nat.cast_ofNat, ← div_div, div_self two_ne_zero] at h

/-- **Carleman's inequality** (1). -/
theorem carleman (hf : DifferentiableOn ℂ f (ball 0 1)) :
    (∑' n : ℕ, ENNReal.ofReal (‖taylorCoeff f n‖ ^ 2 / (n + 1))) ^ (1 / 2 : ℝ) ≤ hardyNorm 1 f := by
  have h := conjecture1At_two_div (k := 2) one_le_two f hf
  simpa [coeffNorm, binomCoeff_two] using h

end ContractiveHardy
