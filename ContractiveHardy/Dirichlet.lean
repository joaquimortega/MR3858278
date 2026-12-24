/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ContractiveHardy.Hardy.Factorization
public import ContractiveHardy.Necessity

/-!
# Lemma 7 and Conjecture 3 for even integers

## Implementation notes

The coefficients of `f ^ k` are not expanded as sums over `n₁ + ⋯ + n_k = n`: the argument of the
paper (Cauchy--Schwarz with the weights `∏ c_β(n_i)`, then `c_β(n) ≤ ∏ c_β(n_i)` and the same for
`c_{kβ}`) is applied one factor at a time.
-/

open MeasureTheory Metric Set Filter Topology AddCircle
open scoped ENNReal NNReal Real

public section

namespace ContractiveHardy

variable {q β : ℝ}

/-- The iterated convolution of `|a_n|² / c_β(n)` with itself, `j` factors. -/
private noncomputable def powWeight (β : ℝ) (f : ℂ → ℂ) : ℕ → ℕ → ℝ
  | 0, n => if n = 0 then 1 else 0
  | j + 1, n => ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
      powWeight β f j ij.1 * (‖taylorCoeff f ij.2‖ ^ 2 / binomCoeff β ij.2)

private theorem powWeight_one (β : ℝ) (f : ℂ → ℂ) (n : ℕ) :
    powWeight β f 1 n = ‖taylorCoeff f n‖ ^ 2 / binomCoeff β n := by
  rw [powWeight, Finset.sum_eq_single (0, n)]
  · simp [powWeight]
  · intro ij hij h
    have : ij.1 ≠ 0 := fun h0 ↦ h <| by
      rw [Finset.HasAntidiagonal.mem_antidiagonal, h0, zero_add] at hij
      exact Prod.ext h0 hij
    simp [powWeight, this]
  · simp

private theorem powWeight_nonneg (hβ : 0 < β) (f : ℂ → ℂ) (j n : ℕ) : 0 ≤ powWeight β f j n := by
  induction j generalizing n with
  | zero => rw [powWeight]; positivity
  | succ j ih =>
    exact Finset.sum_nonneg fun ij _ ↦
      mul_nonneg (ih _) (div_nonneg (sq_nonneg _) (binomCoeff_pos hβ _).le)

/-- Cauchy--Schwarz for the coefficients of a power. -/
private theorem sq_norm_taylorCoeff_pow_le (hβ : 0 < β) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) {j : ℕ} (hj : 1 ≤ j) (n : ℕ) :
    ‖taylorCoeff (fun z ↦ f z ^ j) n‖ ^ 2 ≤ binomCoeff (j * β) n * powWeight β f j n := by
  induction j, hj using Nat.le_induction generalizing n with
  | base =>
    simp only [pow_one, Nat.cast_one, one_mul, powWeight_one]
    rw [mul_div_cancel₀ _ (binomCoeff_pos hβ n).ne']
  | succ j hj ih =>
    have hjβ : 0 < (j : ℝ) * β := mul_pos (Nat.cast_pos.2 hj) hβ
    have hv : ∀ ij : ℕ × ℕ, 0 < binomCoeff (j * β) ij.1 * binomCoeff β ij.2 :=
      fun ij ↦ mul_pos (binomCoeff_pos hjβ _) (binomCoeff_pos hβ _)
    have hsum : ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        binomCoeff (j * β) ij.1 * binomCoeff β ij.2 = binomCoeff ((j + 1 : ℕ) * β) n := by
      rw [← binomCoeff_add, Nat.cast_add_one, add_one_mul]
    have hpos : 0 < binomCoeff ((j + 1 : ℕ) * β) n :=
      binomCoeff_pos (mul_pos (Nat.cast_pos.2 j.succ_pos) hβ) n
    simp only [pow_succ]
    rw [taylorCoeff_mul (f := fun z ↦ f z ^ j) (hf.pow j) hf]
    set u : ℕ × ℕ → ℝ := fun ij ↦
      ‖taylorCoeff (fun z ↦ f z ^ j) ij.1‖ * ‖taylorCoeff f ij.2‖ with hu
    have h1 : ‖∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
          taylorCoeff (fun z ↦ f z ^ j) ij.1 * taylorCoeff f ij.2‖ ≤
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, u ij :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun ij _ ↦ norm_mul _ _)
    have h2 := Finset.sq_sum_div_le_sum_sq_div (Finset.HasAntidiagonal.antidiagonal n) u
      (g := fun ij ↦ binomCoeff (j * β) ij.1 * binomCoeff β ij.2) fun ij _ ↦ hv ij
    rw [hsum, div_le_iff₀' hpos] at h2
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (h2.trans ?_)
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ij _ ↦ ?_) hpos.le
    have h3 : ‖taylorCoeff (fun z ↦ f z ^ j) ij.1‖ ^ 2 / binomCoeff (j * β) ij.1 ≤
        powWeight β f j ij.1 := by
      rw [div_le_iff₀' (binomCoeff_pos hjβ _)]
      exact ih _
    rw [hu]
    simp only
    rw [mul_pow, ← div_mul_div_comm]
    exact mul_le_mul_of_nonneg_right h3 (div_nonneg (sq_nonneg _) (binomCoeff_pos hβ _).le)

/-- The weighted sums of the iterated convolutions, for a submultiplicative weight. -/
private theorem tsum_mul_powWeight_le (hβ : 0 < β) (f : ℂ → ℂ) {V : ℕ → ℝ} (hV : ∀ n, 0 ≤ V n)
    (hmul : ∀ i l, V (i + l) ≤ V i * V l) {j : ℕ} (hj : 1 ≤ j) :
    ∑' n, ENNReal.ofReal (V n * powWeight β f j n) ≤
      (∑' n, ENNReal.ofReal (V n * powWeight β f 1 n)) ^ j := by
  induction j, hj using Nat.le_induction with
  | base => rw [pow_one]
  | succ j hj ih =>
    rw [pow_succ]
    refine le_trans ?_ (mul_le_mul_left ih _)
    rw [← tsum_sum_antidiagonal_mul]
    refine tsum_le_tsum fun n ↦ ?_
    have h0 := powWeight_nonneg hβ f
    have h1 : ∀ m, 0 ≤ ‖taylorCoeff f m‖ ^ 2 / binomCoeff β m :=
      fun m ↦ div_nonneg (sq_nonneg _) (binomCoeff_pos hβ _).le
    rw [powWeight, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg
      fun ij _ ↦ mul_nonneg (hV _) (mul_nonneg (h0 _ _) (h1 _))]
    refine Finset.sum_le_sum fun ij hij ↦ ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg (hV _) (h0 _ _)), powWeight_one,
      mul_mul_mul_comm, ← Finset.HasAntidiagonal.mem_antidiagonal.1 hij]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (hmul _ _) (mul_nonneg (h0 _ _) (h1 _)))

/-- `‖f ^ k‖_{D_β} ≤ ‖f‖_{D_{kβ}} ^ k`. -/
private theorem dirichletNorm_pow_le (hβ : 1 ≤ β) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) {k : ℕ} (hk : 1 ≤ k) :
    dirichletNorm β (fun z ↦ f z ^ k) ≤ dirichletNorm (k * β) f ^ k := by
  have hβ0 : 0 < β := one_pos.trans_le hβ
  have hkβ : 1 ≤ (k : ℝ) * β := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 hk) hβ
  set V : ℕ → ℝ := fun n ↦ binomCoeff β n * binomCoeff (k * β) n with hVdef
  have hc := binomCoeff_pos hβ0
  have hck := binomCoeff_pos (one_pos.trans_le hkβ)
  have hV : ∀ n, 0 ≤ V n := fun n ↦ (mul_pos (hc n) (hck n)).le
  have hmul : ∀ i l, V (i + l) ≤ V i * V l := by
    intro i l
    simp only [hVdef]
    rw [mul_mul_mul_comm]
    exact mul_le_mul (binomCoeff_add_index_le hβ i l) (binomCoeff_add_index_le hkβ i l)
      (hck _).le (mul_nonneg (hc _).le (hc _).le)
  have h1 : ∑' n, ENNReal.ofReal (V n * powWeight β f 1 n) =
      ∑' n, ENNReal.ofReal (‖taylorCoeff f n‖ ^ 2 * binomCoeff (k * β) n) := by
    refine tsum_congr fun n ↦ congrArg _ ?_
    have := (hc n).ne'
    rw [powWeight_one, hVdef]
    field_simp
  rw [dirichletNorm, dirichletNorm, ← ENNReal.rpow_mul_natCast, mul_comm (1 / 2 : ℝ),
    ENNReal.rpow_natCast_mul, ← h1]
  gcongr
  refine le_trans (tsum_le_tsum fun n ↦ ENNReal.ofReal_le_ofReal ?_)
    (tsum_mul_powWeight_le hβ0 f hV hmul hk)
  refine (mul_le_mul_of_nonneg_right (sq_norm_taylorCoeff_pow_le hβ0 hf hk n) (hc n).le).trans_eq ?_
  rw [hVdef]
  ring

/-- **Lemma 7.** If (17) holds for `q` and `β`, then it holds for `k q` and `k β`. -/
theorem lemma7 (hq : 0 < q) (hβ : 1 ≤ β)
    (h : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) →
      hardyNorm (ENNReal.ofReal q) f ≤ dirichletNorm β f) {k : ℕ} (hk : 1 ≤ k) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) :
    hardyNorm (ENNReal.ofReal (k * q)) f ≤ dirichletNorm (k * β) f := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  refine iSup₂_le fun r hr ↦ ?_
  have hmem : ∀ t : UnitAddCircle, (r : ℂ) * toCircle t ∈ ball (0 : ℂ) 1 := fun t ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg hr.1.le]
    exact hr.2
  have hcont : Continuous fun t : UnitAddCircle ↦ f (r * toCircle t) :=
    hf.continuousOn.comp_continuous
      (continuous_const.mul (continuous_subtypeVal.comp continuous_toCircle)) hmem
  have hpow : eLpNorm (fun t : UnitAddCircle ↦ f (r * toCircle t)) (ENNReal.ofReal (k * q))
        haarAddCircle ^ (k : ℝ) =
      eLpNorm (fun t : UnitAddCircle ↦ f (r * toCircle t) ^ k) (ENNReal.ofReal q)
        haarAddCircle := by
    rw [mul_comm (k : ℝ), ENNReal.ofReal_mul hq.le,
      ← eLpNorm_norm_rpow _ hcont.aestronglyMeasurable hk0]
    refine eLpNorm_congr_norm_ae ?_ (hcont.pow k).aestronglyMeasurable (.of_forall fun t ↦ ?_)
    · exact (hcont.norm.rpow_const fun _ ↦ Or.inr hk0.le).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity), norm_pow, Real.rpow_natCast]
  rw [← ENNReal.rpow_le_rpow_iff hk0, hpow, ENNReal.rpow_natCast]
  refine le_trans ?_ ((h _ (hf.pow k)).trans (dirichletNorm_pow_le hβ hf hk))
  exact le_iSup₂ (f := fun (s : ℝ) (_ : s ∈ Ioo (0 : ℝ) 1) ↦
    eLpNorm (fun t : UnitAddCircle ↦ f (s * toCircle t) ^ k) (ENNReal.ofReal q) haarAddCircle) r hr

/-- For `q = 2`, (18) is an identity. -/
theorem hardyNorm_two_eq_dirichletNorm {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) :
    hardyNorm 2 f = dirichletNorm 1 f := by
  rw [← coeffNorm_one_eq_hardyNorm hf]
  simp [coeffNorm, dirichletNorm]

/-- **Conjecture 3 holds for the even integers.** -/
theorem conjecture3At_two_mul {k : ℕ} (hk : 1 ≤ k) : Conjecture3At (2 * k) := by
  intro f hf
  have h := lemma7 two_pos le_rfl (fun g hg ↦ by
    rw [ENNReal.ofReal_ofNat]
    exact (hardyNorm_two_eq_dirichletNorm hg).le) hk hf
  rw [mul_comm (k : ℝ) 2, mul_one] at h
  rwa [mul_div_cancel_left₀ (k : ℝ) two_ne_zero]

end ContractiveHardy
