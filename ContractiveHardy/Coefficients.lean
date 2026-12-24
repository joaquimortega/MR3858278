/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ContractiveHardy.Defs

/-!
# Taylor coefficients and the numbers `c_α(n)`

The coefficients of an analytic function in the disc and of a product, and the coefficients `c_α(n)`
of the binomial series (2): the product formula, the convolution formula (9), the growth in `n` and
the Beta integral.
-/

open MeasureTheory Metric Set Filter Topology AddCircle
open scoped ENNReal NNReal Real

public section

namespace ContractiveHardy

variable {f g : ℂ → ℂ} {α β : ℝ}

/-- A power series that converges in the disc is the power series of its sum, in the sense of
`HasFPowerSeriesOnBall`. -/
private theorem hasFPowerSeriesOnBall_of_hasSum {a : ℕ → ℂ}
    (h : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ a n * z ^ n) (f z)) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ a) 0 1 := by
  refine ⟨?_, one_pos, fun {y} hy ↦ ?_⟩
  · refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hr1 : (r : ℝ) < 1 := by exact_mod_cast hr
    have hr' : ((r : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
      rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg r.coe_nonneg]
    refine FormalMultilinearSeries.le_radius_of_summable_norm _
      ((h r hr').summable.norm.congr fun n ↦ ?_)
    rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg r.coe_nonneg]
  · rw [← ENNReal.ofReal_one, Metric.eball_ofReal] at hy
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using h y hy

/-- An analytic function in the disc is the sum of its Taylor series. -/
theorem hasSum_taylorCoeff (hf : DifferentiableOn ℂ f (ball 0 1)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n ↦ taylorCoeff f n * z ^ n) (f z) := by
  refine (Complex.hasSum_taylorSeries_on_ball hf hz).congr_fun fun n ↦ ?_
  simp only [taylorCoeff, sub_zero, smul_eq_mul]
  ring

/-- A power series that converges in the disc has an analytic sum. -/
theorem differentiableOn_of_hasSum {a : ℕ → ℂ}
    (h : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ a n * z ^ n) (f z)) :
    DifferentiableOn ℂ f (ball 0 1) := by
  have := (hasFPowerSeriesOnBall_of_hasSum h).differentiableOn
  rwa [← ENNReal.ofReal_one, Metric.eball_ofReal] at this

/-- Uniqueness of the coefficients of a power series. -/
theorem taylorCoeff_eq_of_hasSum {a : ℕ → ℂ}
    (h : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ a n * z ^ n) (f z)) (n : ℕ) :
    taylorCoeff f n = a n := by
  have hf := differentiableOn_of_hasSum h
  have h₁ := (hasFPowerSeriesOnBall_of_hasSum h).hasFPowerSeriesAt
  have h₂ := (hasFPowerSeriesOnBall_of_hasSum
    fun z hz ↦ hasSum_taylorCoeff hf hz).hasFPowerSeriesAt
  exact congrFun (FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
    (h₂.eq_formalMultilinearSeries h₁)) n

/-- The power series of a polynomial. -/
theorem hasSum_coeff_mul_pow (h : Polynomial ℂ) (z : ℂ) :
    HasSum (fun n ↦ h.coeff n * z ^ n) (h.eval z) := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  exact hasSum_sum_of_ne_finset_zero fun m hm ↦ by
    rw [Polynomial.notMem_support_iff.1 hm, zero_mul]

/-- The Taylor coefficients of a polynomial are its coefficients. -/
theorem taylorCoeff_eval (h : Polynomial ℂ) (n : ℕ) :
    taylorCoeff (fun z ↦ h.eval z) n = h.coeff n :=
  taylorCoeff_eq_of_hasSum (fun z _ ↦ hasSum_coeff_mul_pow h z) n

/-- The coefficients of a product. -/
theorem taylorCoeff_mul (hf : DifferentiableOn ℂ f (ball 0 1))
    (hg : DifferentiableOn ℂ g (ball 0 1)) (n : ℕ) :
    taylorCoeff (fun z ↦ f z * g z) n =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, taylorCoeff f ij.1 * taylorCoeff g ij.2 := by
  refine taylorCoeff_eq_of_hasSum (f := fun w ↦ f w * g w)
    (a := fun m ↦ ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m,
      taylorCoeff f ij.1 * taylorCoeff g ij.2) (fun z hz ↦ ?_) n
  have hsf := (hasSum_taylorCoeff hf hz).summable.norm
  have hsg := (hasSum_taylorCoeff hg hz).summable.norm
  have hterm : ∀ m : ℕ, ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m,
      taylorCoeff f ij.1 * z ^ ij.1 * (taylorCoeff g ij.2 * z ^ ij.2) =
      (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m,
        taylorCoeff f ij.1 * taylorCoeff g ij.2) * z ^ m := by
    intro m
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hij, pow_add]
    ring
  have hs := (summable_norm_sum_mul_antidiagonal_of_summable_norm hsf hsg).of_norm.hasSum
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsf hsg,
    (hasSum_taylorCoeff hf hz).tsum_eq, (hasSum_taylorCoeff hg hz).tsum_eq] at hs
  exact hs.congr_fun fun m ↦ (hterm m).symm

/-- The coefficients of a dilation. -/
theorem taylorCoeff_dilate (f : ℂ → ℂ) (ρ : ℝ) (n : ℕ) :
    taylorCoeff (fun z ↦ f (ρ * z)) n = ρ ^ n * taylorCoeff f n := by
  have key : ∀ m : ℕ, iteratedDeriv m (fun z ↦ f (ρ * z)) =
      fun z ↦ (ρ : ℂ) ^ m * iteratedDeriv m f (ρ * z) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      funext z
      rw [iteratedDeriv_succ, ih, iteratedDeriv_succ, deriv_const_mul_field,
        deriv_comp_mul_left, smul_eq_mul, pow_succ, mul_assoc]
  simp only [taylorCoeff, key, mul_zero, mul_div_assoc]

/-- All the coefficients vanish only for the zero function. -/
theorem forall_taylorCoeff_eq_zero_iff (hf : DifferentiableOn ℂ f (ball 0 1)) :
    (∀ n, taylorCoeff f n = 0) ↔ EqOn f 0 (ball 0 1) := by
  constructor
  · intro h z hz
    have := hasSum_taylorCoeff hf hz
    simp only [h, zero_mul] at this
    exact this.unique hasSum_zero
  · intro h n
    refine taylorCoeff_eq_of_hasSum (a := fun _ ↦ 0) (fun z hz ↦ ?_) n
    simp [h hz, hasSum_zero]

/-- `α (α + 1) ⋯ (α + n - 1) = c_α(n) n!`. -/
private theorem prod_range_add_eq (α : ℝ) (n : ℕ) :
    ∏ j ∈ Finset.range n, (α + j) = binomCoeff α n * n.factorial := by
  have h1 : binomCoeff α n = Ring.multichoose α n := by
    rw [binomCoeff, Ring.multichoose_eq, add_comm (n : ℝ)]
  rw [h1, mul_comm, ← nsmul_eq_mul, Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
    ← Polynomial.ascPochhammer_smeval_cast ℝ, ← Polynomial.eval_eq_smeval]
  clear h1
  induction n with
  | zero => simp
  | succ m ih => rw [ascPochhammer_succ_eval, ← ih, Finset.prod_range_succ]

/-- `c_α(n) = ∏_{j < n} (α + j) / (j + 1)`. -/
theorem binomCoeff_eq_prod (α : ℝ) (n : ℕ) :
    binomCoeff α n = ∏ j ∈ Finset.range n, (α + j) / (j + 1) := by
  have hfac : ∏ j ∈ Finset.range n, ((j : ℝ) + 1) = n.factorial := by
    exact_mod_cast Finset.prod_range_add_one_eq_factorial n
  rw [Finset.prod_div_distrib, hfac, prod_range_add_eq,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 n.factorial_ne_zero)]

/-- `c_α(0) = 1`. -/
@[simp] theorem binomCoeff_zero (α : ℝ) : binomCoeff α 0 = 1 := by
  simp [binomCoeff_eq_prod]

/-- `c_α(1) = α`. -/
@[simp] theorem binomCoeff_index_one (α : ℝ) : binomCoeff α 1 = α := by
  simp [binomCoeff_eq_prod]

/-- `c_1(n) = 1`. -/
@[simp] theorem binomCoeff_one (n : ℕ) : binomCoeff 1 n = 1 := by
  rw [binomCoeff_eq_prod]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  rw [add_comm, div_self (by positivity)]

/-- `c_2(n) = n + 1`. -/
theorem binomCoeff_two (n : ℕ) : binomCoeff 2 n = n + 1 := by
  rw [binomCoeff_eq_prod]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, Nat.cast_add_one]
    field_simp
    ring

/-- `c_α(n) > 0` for `α > 0`. -/
theorem binomCoeff_pos (hα : 0 < α) (n : ℕ) : 0 < binomCoeff α n := by
  rw [binomCoeff_eq_prod]
  exact Finset.prod_pos fun j _ ↦ by positivity

/-- `c_α(n) ≥ 1` for `α ≥ 1`. -/
theorem one_le_binomCoeff (hα : 1 ≤ α) (n : ℕ) : 1 ≤ binomCoeff α n := by
  rw [binomCoeff_eq_prod]
  refine Finset.one_le_prod₀ fun j _ ↦ ?_
  rw [one_le_div (by positivity)]
  linarith

/-- The binomial series (2). -/
theorem hasSum_binomCoeff (α : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n ↦ (binomCoeff α n : ℂ) * z ^ n) (1 / (1 - z) ^ (α : ℂ)) := by
  have hz' : z ∈ Metric.eball (0 : ℂ) 1 := by
    rwa [← ENNReal.ofReal_one, Metric.eball_ofReal, mem_ball_zero_iff]
  have h := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero α).hasSum hz'
  have hc : ∀ n : ℕ, Ring.choose ((α : ℂ) + n - 1) n = (binomCoeff α n : ℂ) := by
    intro n
    have := Ring.map_choose Complex.ofRealHom ((n : ℝ) + α - 1) n
    rw [show Complex.ofRealHom ((n : ℝ) + α - 1) = (α : ℂ) + n - 1 by simp [add_comm]] at this
    exact this.symm
  simpa [FormalMultilinearSeries.ofScalars_apply_eq, hc, mul_comm] using h

/-- The convolution formula (9) for two factors. -/
theorem binomCoeff_add (α β : ℝ) (n : ℕ) :
    binomCoeff (α + β) n = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
      binomCoeff α ij.1 * binomCoeff β ij.2 := by
  have hF : ∀ γ : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
      HasSum (fun n ↦ (binomCoeff γ n : ℂ) * z ^ n) (1 / (1 - z) ^ (γ : ℂ)) :=
    fun γ z hz ↦ hasSum_binomCoeff γ (mem_ball_zero_iff.1 hz)
  have hc : ∀ (γ : ℝ) (m : ℕ),
      taylorCoeff (fun z ↦ 1 / (1 - z) ^ (γ : ℂ)) m = binomCoeff γ m :=
    fun γ m ↦ taylorCoeff_eq_of_hasSum (hF γ) m
  have hmul : ∀ z ∈ ball (0 : ℂ) 1,
      HasSum (fun n ↦ (binomCoeff (α + β) n : ℂ) * z ^ n)
        (1 / (1 - z) ^ (α : ℂ) * (1 / (1 - z) ^ (β : ℂ))) := by
    intro z hz
    have h1 : 1 - z ≠ 0 := by
      rw [sub_ne_zero]
      rintro rfl
      simp at hz
    rw [one_div_mul_one_div, ← Complex.cpow_add _ _ h1, ← Complex.ofReal_add]
    exact hF _ z hz
  have h := taylorCoeff_eq_of_hasSum hmul n
  rw [taylorCoeff_mul (differentiableOn_of_hasSum (hF α))
    (differentiableOn_of_hasSum (hF β))] at h
  simp only [hc] at h
  exact_mod_cast h.symm

/-- The convolution formula (9). -/
theorem binomCoeff_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (α : ι → ℝ) (n : ℕ) :
    binomCoeff (∑ i ∈ s, α i) n = ∑ m ∈ s.piAntidiag n, ∏ i ∈ s, binomCoeff (α i) (m i) := by
  induction s using Finset.cons_induction generalizing n with
  | empty =>
    rcases n with _ | n
    · simp
    · rw [Finset.sum_empty, Finset.piAntidiag_empty_of_ne_zero n.succ_ne_zero, Finset.sum_empty,
        binomCoeff_eq_prod]
      exact Finset.prod_eq_zero (Finset.mem_range.2 n.succ_pos) (by simp)
  | cons i s hi ih =>
    rw [Finset.sum_cons, binomCoeff_add, Finset.piAntidiag_cons hi, Finset.sum_disjiUnion]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [ih, Finset.mul_sum, Finset.sum_map]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hti : t i = 0 := by
      by_contra h
      exact hi ((Finset.mem_piAntidiag.1 ht).2 i h)
    rw [Finset.prod_cons]
    congr 1
    · simp [hti]
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
      simp [hji]

/-- `c_β(m + n) ≤ c_β(m) c_β(n)` for `β ≥ 1` (proof of Lemma 7). -/
theorem binomCoeff_add_index_le (hβ : 1 ≤ β) (m n : ℕ) :
    binomCoeff β (m + n) ≤ binomCoeff β m * binomCoeff β n := by
  have : 0 < β := one_pos.trans_le hβ
  rw [binomCoeff_eq_prod, binomCoeff_eq_prod β m, binomCoeff_eq_prod β n, Finset.prod_range_add]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_)
    (Finset.prod_nonneg fun j _ ↦ by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity), Nat.cast_add]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sub_nonneg.2 hβ)]

/-- `c_α(n) / (n + 1)^{α - 1}` tends to `1 / Γ(α)`. -/
private theorem tendsto_binomCoeff_div_rpow (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ binomCoeff α n / ((n : ℝ) + 1) ^ (α - 1)) atTop
      (𝓝 (Real.Gamma α)⁻¹) := by
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) / (n + 1)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop 1
  have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n + α)) atTop (𝓝 1) := by
    have := (tendsto_natCast_div_add_atTop α).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_atTop_add_const_right _ α tendsto_natCast_atTop_atTop))
    rw [add_zero] at this
    exact this.congr fun n ↦ (add_div _ _ _).symm
  have := ((h1.rpow_const (p := α) (Or.inl one_ne_zero)).mul h2).mul
    ((Real.GammaSeq_tendsto_Gamma α).inv₀ (Real.Gamma_pos_of_pos hα).ne')
  rw [Real.one_rpow, one_mul, one_mul] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hprod : ∏ j ∈ Finset.range (n + 1), (α + j) = binomCoeff α n * n.factorial * (α + n) := by
    rw [Finset.prod_range_succ, prod_range_add_eq]
  have hc := (binomCoeff_pos hα n).ne'
  have hf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hnα : (n : ℝ) + α ≠ 0 := by positivity
  have hA := (Real.rpow_pos_of_pos hn0 α).ne'
  have hB := (Real.rpow_pos_of_pos hn1 α).ne'
  simp only [Real.GammaSeq, hprod, Real.div_rpow hn0.le hn1.le, Real.rpow_sub_one hn1.ne']
  field_simp
  ring

/-- `c_α(n)` is comparable to `(n + 1)^{α - 1}`. -/
theorem exists_binomCoeff_bounds (hα : 0 < α) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, c * ((n : ℝ) + 1) ^ (α - 1) ≤ binomCoeff α n ∧
      binomCoeff α n ≤ C * ((n : ℝ) + 1) ^ (α - 1) := by
  have hpow : ∀ n : ℕ, 0 < ((n : ℝ) + 1) ^ (α - 1) := fun n ↦
    Real.rpow_pos_of_pos (by positivity) _
  have hrpos := fun n ↦ div_pos (binomCoeff_pos hα n) (hpow n)
  have hlim := tendsto_binomCoeff_div_rpow hα
  obtain ⟨C, hC⟩ := hlim.bddAbove_range
  obtain ⟨D, hD⟩ := (hlim.inv₀ (inv_ne_zero (Real.Gamma_pos_of_pos hα).ne')).bddAbove_range
  have hC0 : 0 < C := (hrpos 0).trans_le (hC (mem_range_self 0))
  have hD0 : 0 < D := (inv_pos.2 (hrpos 0)).trans_le (hD (mem_range_self 0))
  exact ⟨D⁻¹, C, inv_pos.2 hD0, hC0, fun n ↦
    ⟨(le_div_iff₀ (hpow n)).1 (inv_le_of_inv_le₀ (hrpos n) (hD (mem_range_self n))),
      (div_le_iff₀ (hpow n)).1 (hC (mem_range_self n))⟩⟩

/-- `1 / c_α(n) = (α - 1) ∫₀¹ s^n (1 - s)^{α - 2} ds` for `α > 1`. -/
theorem inv_binomCoeff_eq_integral (hα : 1 < α) (n : ℕ) :
    (binomCoeff α n)⁻¹ = (α - 1) * ∫ s in (0 : ℝ)..1, s ^ n * (1 - s) ^ (α - 2) := by
  have hu : 0 < ((α - 1 : ℝ) : ℂ).re := by simpa using hα
  have h := Complex.betaIntegral_eval_nat_add_one_right hu n
  rw [Complex.betaIntegral_symm, Complex.betaIntegral] at h
  have hI : (∫ x : ℝ in (0 : ℝ)..1,
        (x : ℂ) ^ ((n : ℂ) + 1 - 1) * (1 - (x : ℂ)) ^ (((α - 1 : ℝ) : ℂ) - 1)) =
      ((∫ s in (0 : ℝ)..1, s ^ n * (1 - s) ^ (α - 2) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx
    have h1 : (((α - 1 : ℝ) : ℂ) - 1) = ((α - 2 : ℝ) : ℂ) := by push_cast; ring
    rw [add_sub_cancel_right, Complex.cpow_natCast, h1, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_cpow (sub_nonneg.2 hx.2)]
    push_cast
    rfl
  rw [hI] at h
  have h' : (∫ s in (0 : ℝ)..1, s ^ n * (1 - s) ^ (α - 2)) =
      n.factorial / ∏ j ∈ Finset.range (n + 1), (α - 1 + j) := by
    exact_mod_cast h
  have hprod : ∏ j ∈ Finset.range (n + 1), (α - 1 + j) =
      (α - 1) * (binomCoeff α n * n.factorial) := by
    rw [← prod_range_add_eq, Finset.prod_range_succ', Nat.cast_zero, add_zero, mul_comm]
    refine congrArg _ (Finset.prod_congr rfl fun j _ ↦ ?_)
    push_cast
    ring
  have hα1 : α - 1 ≠ 0 := (sub_pos.2 hα).ne'
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  rw [h', hprod]
  field_simp

/-- The sum over the antidiagonals of a product of two series. -/
theorem tsum_sum_antidiagonal_mul (u v : ℕ → ℝ≥0∞) :
    ∑' n, ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, u ij.1 * v ij.2 =
      (∑' n, u n) * ∑' n, v n := by
  have h1 : (∑' n, u n) * ∑' n, v n = ∑' x : ℕ × ℕ, u x.1 * v x.2 := by
    rw [tsum_prod', ← ENNReal.tsum_mul_right]
    exact tsum_congr fun i ↦ ENNReal.tsum_mul_left.symm
  rw [h1, ← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq, tsum_sigma']
  refine tsum_congr fun n ↦ ?_
  exact (Finset.tsum_subtype (Finset.HasAntidiagonal.antidiagonal n)
    fun ij : ℕ × ℕ ↦ u ij.1 * v ij.2).symm

/-- The square of the left-hand side of (3). -/
theorem coeffNorm_rpow_two (α : ℝ) (f : ℂ → ℂ) :
    coeffNorm α f ^ (2 : ℝ) = ∑' n, ENNReal.ofReal (‖taylorCoeff f n‖ ^ 2 / binomCoeff α n) := by
  rw [coeffNorm, one_div, ENNReal.rpow_inv_rpow two_ne_zero]

end ContractiveHardy
