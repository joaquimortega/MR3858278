/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ContractiveHardy.WeakType.Main
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# The function `U_f` and Question 1
-/

open MeasureTheory Metric Set Filter Topology AddCircle
open scoped ENNReal NNReal Real

public section

namespace ContractiveHardy

variable {f : ℂ → ℂ} {α β : ℝ}

private lemma ae_mem_ball_mobiusMeasure : ∀ᵐ z ∂mobiusMeasure, z ∈ ball (0 : ℂ) 1 :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_ball)

private lemma restrict_ball_mobiusMeasure :
    mobiusMeasure.restrict (ball (0 : ℂ) 1) = mobiusMeasure :=
  Measure.restrict_eq_self_of_ae_mem ae_mem_ball_mobiusMeasure

private lemma norm_sq_mul_nonneg (f : ℂ → ℂ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 ≤ ‖f z‖ ^ 2 * (1 - ‖z‖ ^ 2) := by
  have : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, mem_ball_zero_iff.1 hz]
  positivity

private lemma rpow_mul_rpow_eq (f : ℂ → ℂ) (α : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ^ (2 * α) * (1 - ‖z‖ ^ 2) ^ α = (‖f z‖ ^ 2 * (1 - ‖z‖ ^ 2)) ^ α := by
  have : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, mem_ball_zero_iff.1 hz]
  rw [Real.mul_rpow (sq_nonneg _) this, ← Real.rpow_natCast ‖f z‖ 2,
    ← Real.rpow_mul (norm_nonneg _)]
  norm_num

private lemma uFun_eq (f : ℂ → ℂ) (α : ℝ) :
    uFun f α = (α - 1) * ∫ z, (‖f z‖ ^ 2 * (1 - ‖z‖ ^ 2)) ^ α ∂mobiusMeasure := by
  rw [uFun, ← integral_const_mul]
  refine integral_congr_ae (ae_mem_ball_mobiusMeasure.mono fun z hz ↦ ?_)
  simp only [← rpow_mul_rpow_eq f α hz]
  ring

private lemma aemeasurable_norm_sq_mul (hf : DifferentiableOn ℂ f (ball 0 1)) :
    AEMeasurable (fun z ↦ ‖f z‖ ^ 2 * (1 - ‖z‖ ^ 2)) mobiusMeasure := by
  have h : ContinuousOn (fun z ↦ ‖f z‖ ^ 2 * (1 - ‖z‖ ^ 2)) (ball 0 1) :=
    (hf.continuousOn.norm.pow 2).mul (by fun_prop)
  have h' := h.aemeasurable (μ := mobiusMeasure) measurableSet_ball
  rwa [restrict_ball_mobiusMeasure] at h'

/-- `F^α`, `F = |f|² (1 - |z|²)`, is integrable for `α > 1`. -/
private lemma integrable_rpow (hf : MemHardy 2 f) (hα : 1 < α) :
    Integrable (fun z ↦ (‖f z‖ ^ 2 * (1 - ‖z‖ ^ 2)) ^ α) mobiusMeasure := by
  obtain ⟨C, hC⟩ := exists_hardyBergman
  have h2 : ENNReal.ofReal 2 = 2 := ENNReal.ofReal_ofNat 2
  have hfin : bergmanNorm (ENNReal.ofReal (2 * α)) α f < ∞ := by
    refine (hC α 2 hα.le two_pos f (by rwa [h2])).trans_lt ?_
    rw [h2, div_self two_ne_zero, ENNReal.rpow_one]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hf.hardyNorm_lt_top
  refine ⟨((aemeasurable_norm_sq_mul hf.differentiableOn).pow_const α).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_mem_ball_mobiusMeasure.mono fun z hz ↦
    Real.rpow_nonneg (norm_sq_mul_nonneg f hz) _)]
  have hp : 0 < 2 * α := by linarith
  rw [bergmanNorm_eq_lintegral hα hp (aestronglyMeasurable_bergmanMeasure α hf.differentiableOn),
    restrict_ball_mobiusMeasure] at hfin
  have heq : ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ (2 * α) * ((α - 1) * (1 - ‖z‖ ^ 2) ^ α))
      ∂mobiusMeasure = ENNReal.ofReal (α - 1) *
        ∫⁻ z, ENNReal.ofReal ((‖f z‖ ^ 2 * (1 - ‖z‖ ^ 2)) ^ α) ∂mobiusMeasure := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae (ae_mem_ball_mobiusMeasure.mono fun z hz ↦ ?_)
    simp only [← rpow_mul_rpow_eq f α hz, ← ENNReal.ofReal_mul (sub_nonneg.2 hα.le)]
    ring_nf
  rw [heq] at hfin
  refine lt_top_iff_ne_top.2 fun h ↦ ?_
  rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 (sub_pos.2 hα)).ne',
    ENNReal.top_rpow_of_pos (by positivity)] at hfin
  exact lt_irrefl _ hfin

/-- `ofReal (U_f(α))` is the square of the norm of `A²_α` of any `G` with `|G| = |f|^α`. -/
private lemma bergmanNorm_two_rpow_two (hf : MemHardy 2 f) (hα : 1 < α) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G (ball 0 1)) (hGf : ∀ z ∈ ball (0 : ℂ) 1, ‖G z‖ = ‖f z‖ ^ α) :
    bergmanNorm 2 α G ^ (2 : ℝ) = ENNReal.ofReal (uFun f α) := by
  have h2 : ENNReal.ofReal 2 = 2 := ENNReal.ofReal_ofNat 2
  have h := bergmanNorm_eq_lintegral hα two_pos (aestronglyMeasurable_bergmanMeasure α hG)
  rw [h2, restrict_ball_mobiusMeasure] at h
  have h12 : (1 / 2 : ℝ) * 2 = 1 := by norm_num
  rw [h, ← ENNReal.rpow_mul, h12, ENNReal.rpow_one, uFun_eq,
    ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
      ((integrable_rpow hf hα).const_mul _) (ae_mem_ball_mobiusMeasure.mono fun z hz ↦
        mul_nonneg (sub_nonneg.2 hα.le) (Real.rpow_nonneg (norm_sq_mul_nonneg f hz) _))]
  refine lintegral_congr_ae (ae_mem_ball_mobiusMeasure.mono fun z hz ↦ ?_)
  have h3 : (‖f z‖ ^ α) ^ (2 : ℝ) = ‖f z‖ ^ (2 * α) := by
    rw [← Real.rpow_mul (norm_nonneg _), mul_comm]
  simp only [hGf z hz, h3, ← rpow_mul_rpow_eq f α hz]
  ring_nf

private lemma uFun_nonneg (f : ℂ → ℂ) (hα : 1 ≤ α) : 0 ≤ uFun f α := by
  rw [uFun_eq]
  exact mul_nonneg (sub_nonneg.2 hα) (integral_nonneg_of_ae
    (ae_mem_ball_mobiusMeasure.mono fun z hz ↦ Real.rpow_nonneg (norm_sq_mul_nonneg f hz) _))

/-- `U_f(α) = ‖f‖_{A^{2α}_α}^{2α}`, the definition (11). -/
theorem ofReal_uFun (hα : 1 < α) (hf : MemHardy 2 f) :
    ENNReal.ofReal (uFun f α) = bergmanNorm (ENNReal.ofReal (2 * α)) α f ^ (2 * α) := by
  have hp : 0 < 2 * α := by linarith
  have h12 : 1 / (2 * α) * (2 * α) = 1 := by field_simp
  rw [bergmanNorm_eq_lintegral hα hp (aestronglyMeasurable_bergmanMeasure α hf.differentiableOn),
    restrict_ball_mobiusMeasure, ← ENNReal.rpow_mul, h12, ENNReal.rpow_one, uFun_eq,
    ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
      ((integrable_rpow hf hα).const_mul _) (ae_mem_ball_mobiusMeasure.mono fun z hz ↦
        mul_nonneg (sub_nonneg.2 hα.le) (Real.rpow_nonneg (norm_sq_mul_nonneg f hz) _))]
  refine lintegral_congr_ae (ae_mem_ball_mobiusMeasure.mono fun z hz ↦ ?_)
  simp only [← rpow_mul_rpow_eq f α hz]
  ring_nf

/-- For complex `γ` with `re γ > 1`, the integral of `|f|^{2γ} (γ - 1) (1 - |z|²)^γ` is analytic,
and
so its real part `U_f(γ)` is harmonic. -/
theorem differentiableOn_uFun_complex (hf : MemHardy 2 f) :
    DifferentiableOn ℂ (fun γ : ℂ ↦ ∫ z, ((‖f z‖ ^ 2 : ℝ) : ℂ) ^ γ *
      ((γ - 1) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ γ) ∂mobiusMeasure) {γ | 1 < γ.re} := by
  classical
  set F : ℂ → ℝ := fun z ↦ ‖f z‖ ^ 2 * (1 - ‖z‖ ^ 2) with hFdef
  set a : ℂ → ℝ := fun z ↦ if 0 < F z then F z else 1
  set G : ℂ → ℂ := fun z ↦ if 0 < F z then 1 else 0
  have ha : ∀ z, 0 < a z := fun z ↦ by
    by_cases h : 0 < F z
    · simp only [a, ite_eq_left h, h]
    · simp only [a, ite_eq_right h, one_pos]
  have ham : AEMeasurable a mobiusMeasure := by
    have hF := aemeasurable_norm_sq_mul hf.differentiableOn
    have hm : Measurable fun x : ℝ ↦ if 0 < x then x else 1 :=
      Measurable.ite measurableSet_Ioi measurable_id measurable_const
    exact hm.comp_aemeasurable hF
  have hint : ∀ σ : ℝ, 1 < σ → Integrable (fun z ↦ ‖G z‖ * a z ^ σ) mobiusMeasure := by
    intro σ hσ
    refine (integrable_rpow hf hσ).congr (ae_mem_ball_mobiusMeasure.mono fun z hz ↦ ?_)
    change F z ^ σ = ‖G z‖ * a z ^ σ
    by_cases h : 0 < F z
    · simp only [G, a, ite_eq_left h, norm_one, one_mul]
    · have h0 : F z = 0 := le_antisymm (not_lt.1 h) (norm_sq_mul_nonneg f hz)
      simp only [G, ite_eq_right h, norm_zero, zero_mul]
      rw [h0, Real.zero_rpow (by linarith)]
  have key := TauCeti.differentiableOn_integral_mul_cpow mobiusMeasure ha ham (F := G) hint
  refine ((differentiableOn_id.sub_const (1 : ℂ)).mul key).congr fun γ (hγ : 1 < γ.re) ↦ ?_
  have hγ0 : γ ≠ 0 := fun h ↦ by
    rw [h, Complex.zero_re] at hγ
    linarith
  rw [Pi.mul_apply, id, ← integral_const_mul]
  refine integral_congr_ae (ae_mem_ball_mobiusMeasure.mono fun z hz ↦ ?_)
  have h1 : ((‖f z‖ ^ 2 : ℝ) : ℂ) ^ γ * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ γ = (F z : ℂ) ^ γ := by
    rw [hFdef, Complex.ofReal_mul,
      Complex.ofReal_mul_cpow (sq_nonneg _)]
  have h2 : G z * (a z : ℂ) ^ γ = (F z : ℂ) ^ γ := by
    by_cases h : 0 < F z
    · simp only [G, a, ite_eq_left h, one_mul]
    · have h0 : F z = 0 := le_antisymm (not_lt.1 h) (norm_sq_mul_nonneg f hz)
      simp only [G, ite_eq_right h, zero_mul]
      rw [h0, Complex.ofReal_zero, Complex.zero_cpow hγ0]
  beta_reduce
  rw [h2, ← h1]
  ring

/-- `x^y |log x|` is at most a constant times `x^c` for `x ∈ [0, M]` and `y ∈ [a, b]`, `c < a`. -/
private lemma exists_rpow_mul_log_le {a b c M : ℝ} (hc : 0 < c) (hca : c < a) (hM : 1 ≤ M) :
    ∃ K : ℝ, ∀ x ∈ Icc 0 M, ∀ y ∈ Icc a b, ‖x ^ y * Real.log x‖ ≤ K * x ^ c := by
  have hδ : 0 < a - c := sub_pos.2 hca
  have hM0 : 0 ≤ Real.log M := Real.log_nonneg hM
  refine ⟨1 / (a - c) + M ^ b * Real.log M, fun x hx y hy ↦ ?_⟩
  have hb0 : 0 ≤ b := by linarith [hy.1.trans hy.2]
  have hK1 : 0 ≤ 1 / (a - c) := by positivity
  have hK2 : 0 ≤ M ^ b * Real.log M := mul_nonneg (Real.rpow_nonneg (by linarith) _) hM0
  obtain rfl | hx0 := hx.1.eq_or_lt
  · simp [Real.zero_rpow hc.ne']
  have hxc : 0 < x ^ c := Real.rpow_pos_of_pos hx0 c
  rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hx.1 _), Real.norm_eq_abs, add_mul]
  obtain h1 | h1 := le_total x 1
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg hK2 hxc.le)
    have hlog : |Real.log x| = -Real.log x := abs_of_nonpos (Real.log_nonpos hx.1 h1)
    have h2 : -Real.log x ≤ x ^ (-(a - c)) / (a - c) := by
      have h := Real.log_le_rpow_div (inv_nonneg.2 hx.1) hδ
      rwa [Real.log_inv, Real.inv_rpow hx.1, ← Real.rpow_neg hx.1] at h
    have h3 : x ^ y ≤ x ^ a := Real.rpow_le_rpow_of_exponent_ge hx0 h1 hy.1
    have h4 : x ^ a * x ^ (-(a - c)) = x ^ c := by
      rw [← Real.rpow_add hx0]
      ring_nf
    rw [hlog]
    refine (mul_le_mul h3 h2 (by linarith [Real.log_nonpos hx.1 h1])
      (Real.rpow_nonneg hx.1 _)).trans_eq ?_
    rw [← h4]
    ring
  · refine le_add_of_nonneg_of_le (mul_nonneg hK1 hxc.le) ?_
    have h2 : 1 ≤ x ^ c := Real.one_le_rpow h1 hc.le
    have h3 : x ^ y ≤ M ^ b := (Real.rpow_le_rpow_of_exponent_le h1 hy.2).trans
      (Real.rpow_le_rpow hx.1 hx.2 hb0)
    rw [abs_of_nonneg (Real.log_nonneg h1)]
    refine (mul_le_mul h3 (Real.log_le_log hx0 hx.2) (Real.log_nonneg h1)
      (Real.rpow_nonneg (by linarith) _)).trans ?_
    exact le_mul_of_one_le_right hK2 h2

private lemma hasDerivAt_integral_rpow (hf : MemHardy 2 f) (hα : 1 < α) :
    Integrable (fun z ↦ (‖f z‖ ^ 2 * (1 - ‖z‖ ^ 2)) ^ α *
      Real.log (‖f z‖ ^ 2 * (1 - ‖z‖ ^ 2))) mobiusMeasure ∧
    HasDerivAt (fun y ↦ ∫ z, (‖f z‖ ^ 2 * (1 - ‖z‖ ^ 2)) ^ y ∂mobiusMeasure)
      (∫ z, (‖f z‖ ^ 2 * (1 - ‖z‖ ^ 2)) ^ α * Real.log (‖f z‖ ^ 2 * (1 - ‖z‖ ^ 2))
        ∂mobiusMeasure) α := by
  set F : ℂ → ℝ := fun z ↦ ‖f z‖ ^ 2 * (1 - ‖z‖ ^ 2)
  set d : ℝ := (α - 1) / 4 with hd
  have hd0 : 0 < d := by
    rw [hd]
    linarith
  set M : ℝ := max ((hardyNorm 2 f).toReal ^ 2) 1
  obtain ⟨K, hK⟩ := exists_rpow_mul_log_le (a := α - d) (b := α + d) (c := α - 2 * d) (M := M)
    (by linarith) (by linarith) (le_max_right _ _)
  have hFm : AEMeasurable F mobiusMeasure := aemeasurable_norm_sq_mul hf.differentiableOn
  have hFI : ∀ z ∈ ball (0 : ℂ) 1, F z ∈ Icc 0 M := fun z hz ↦
    ⟨norm_sq_mul_nonneg f hz, (norm_sq_mul_le hf hz).trans (le_max_left _ _)⟩
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := mobiusMeasure) (x₀ := α)
    (s := Metric.ball α d) (F := fun y z ↦ F z ^ y) (F' := fun y z ↦ F z ^ y * Real.log (F z))
    (bound := fun z ↦ K * F z ^ (α - 2 * d)) (Metric.ball_mem_nhds α hd0)
    (.of_forall fun y ↦ (hFm.pow_const y).aestronglyMeasurable) (integrable_rpow hf hα)
    ((hFm.pow_const α).mul (Real.measurable_log.comp_aemeasurable hFm)).aestronglyMeasurable
    (ae_mem_ball_mobiusMeasure.mono fun z hz y hy ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
      exact hK _ (hFI z hz) y ⟨by linarith, by linarith⟩)
    ((integrable_rpow hf (by linarith)).const_mul K)
    (ae_mem_ball_mobiusMeasure.mono fun z hz y hy ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
      have hy0 : y ≠ 0 := by
        intro h
        linarith
      obtain h0 | h0 := (hFI z hz).1.eq_or_lt
      · have he : (fun y : ℝ ↦ F z ^ y) =ᶠ[𝓝 y] fun _ ↦ 0 := by
          filter_upwards [isOpen_ne.mem_nhds hy0] with u hu
          rw [← h0, Real.zero_rpow hu]
        rw [← h0, Real.zero_rpow hy0, zero_mul]
        rw [← h0] at he
        exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq he
      · exact (Real.hasStrictDerivAt_const_rpow h0 y).hasDerivAt)
  exact h

/-- The derivative of `U_f`. -/
theorem hasDerivAt_uFun (hα : 1 < α) (hf : MemHardy 2 f) :
    HasDerivAt (uFun f) (∫ z, ‖f z‖ ^ (2 * α) * (1 - ‖z‖ ^ 2) ^ α ∂mobiusMeasure -
      (α - 1) * ∫ z, ‖f z‖ ^ (2 * α) * (1 - ‖z‖ ^ 2) ^ α *
        Real.log (1 / (‖f z‖ ^ 2 * (1 - ‖z‖ ^ 2))) ∂mobiusMeasure) α := by
  have h := ((hasDerivAt_id α).sub_const 1).mul (hasDerivAt_integral_rpow hf hα).2
  have h' : uFun f = fun y ↦ (y - 1) *
      ∫ z, (‖f z‖ ^ 2 * (1 - ‖z‖ ^ 2)) ^ y ∂mobiusMeasure := funext (uFun_eq f)
  have h1 : ∫ z, ‖f z‖ ^ (2 * α) * (1 - ‖z‖ ^ 2) ^ α ∂mobiusMeasure =
      ∫ z, (‖f z‖ ^ 2 * (1 - ‖z‖ ^ 2)) ^ α ∂mobiusMeasure :=
    integral_congr_ae (ae_mem_ball_mobiusMeasure.mono fun z hz ↦ rpow_mul_rpow_eq f α hz)
  have h2 : ∫ z, ‖f z‖ ^ (2 * α) * (1 - ‖z‖ ^ 2) ^ α *
        Real.log (1 / (‖f z‖ ^ 2 * (1 - ‖z‖ ^ 2))) ∂mobiusMeasure =
      -∫ z, (‖f z‖ ^ 2 * (1 - ‖z‖ ^ 2)) ^ α * Real.log (‖f z‖ ^ 2 * (1 - ‖z‖ ^ 2))
        ∂mobiusMeasure := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_mem_ball_mobiusMeasure.mono fun z hz ↦ ?_)
    simp only [rpow_mul_rpow_eq f α hz, one_div, Real.log_inv, mul_neg]
  rw [h', h1, h2]
  refine h.congr_deriv ?_
  simp only [id]
  ring

/-- `U_f(α + β) ≤ U_f(α) U_f(β)`, for `α, β > 1`. -/
theorem uFun_add_le (hα : 1 < α) (hβ : 1 < β) (hf : MemHardy 2 f)
    (h0 : ∀ z ∈ ball (0 : ℂ) 1, f z ≠ 0) : uFun f (α + β) ≤ uFun f α * uFun f β := by
  obtain ⟨G, hG, hGf⟩ := exists_norm_eq_rpow hf.differentiableOn h0 α
  obtain ⟨H, hH, hHf⟩ := exists_norm_eq_rpow hf.differentiableOn h0 β
  have h := lemma2 (ι := Fin 2) (α := ![α, β]) (f := ![G, H])
    (Fin.forall_fin_two.2 ⟨hα.le, hβ.le⟩) (Fin.forall_fin_two.2 ⟨hG, hH⟩)
  simp only [Fin.sum_univ_two, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
  have h' := ENNReal.rpow_le_rpow h zero_le_two
  rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, bergmanNorm_two_rpow_two hf hα hG
    fun z hz ↦ (hGf z hz).2, bergmanNorm_two_rpow_two hf hβ hH fun z hz ↦ (hHf z hz).2,
    bergmanNorm_two_rpow_two hf (by linarith : 1 < α + β) (G := fun z ↦ G z * H z) (hG.mul hH)
      fun z hz ↦ ?_, ← ENNReal.ofReal_mul (uFun_nonneg f hα.le)] at h'
  · exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (uFun_nonneg f hα.le)
      (uFun_nonneg f hβ.le))).1 h'
  · rw [norm_mul, (hGf z hz).2, (hHf z hz).2,
      Real.rpow_add (norm_pos_iff.2 (h0 z hz))]

/-- Lemma 2 for `f^α` and `f`, with `‖f‖₂ = 1`; also for `α = 1`. -/
private lemma uFun_add_one_le_bergmanNorm (hα : 1 ≤ α) (hf : MemHardy 2 f)
    (hf1 : hardyNorm 2 f = 1) {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (ball 0 1))
    (hGf : ∀ z ∈ ball (0 : ℂ) 1, ‖G z‖ = ‖f z‖ ^ α) (h0 : ∀ z ∈ ball (0 : ℂ) 1, f z ≠ 0) :
    ENNReal.ofReal (uFun f (α + 1)) ≤ bergmanNorm 2 α G ^ (2 : ℝ) := by
  have h := lemma2 (ι := Fin 2) (α := ![α, 1]) (f := ![G, f])
    (Fin.forall_fin_two.2 ⟨hα, le_rfl⟩) (Fin.forall_fin_two.2 ⟨hG, hf.differentiableOn⟩)
  simp only [Fin.sum_univ_two, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
  have h1 : bergmanNorm 2 1 f = 1 := by rw [bergmanNorm, ite_eq_left rfl, hf1]
  rw [h1, mul_one] at h
  have h' := ENNReal.rpow_le_rpow h zero_le_two
  rwa [bergmanNorm_two_rpow_two hf (by linarith : 1 < α + 1) (G := fun z ↦ G z * f z)
    (hG.mul hf.differentiableOn) fun z hz ↦ ?_] at h'
  rw [norm_mul, hGf z hz, Real.rpow_add (norm_pos_iff.2 (h0 z hz)), Real.rpow_one]

/-- `U_f(α + 1) ≤ U_f(α)` if `‖f‖₂ = 1`: the previous inequality for `β = 1`, `U_f(1) = 1`.
(For `α = β = 1`, `U_f(2) ≤ 1` is `theorem1` with `k = 2`.) -/
theorem uFun_add_one_le (hα : 1 < α) (hf : MemHardy 2 f) (hf1 : hardyNorm 2 f = 1)
    (h0 : ∀ z ∈ ball (0 : ℂ) 1, f z ≠ 0) : uFun f (α + 1) ≤ uFun f α := by
  obtain ⟨G, hG, hGf⟩ := exists_norm_eq_rpow hf.differentiableOn h0 α
  have h := uFun_add_one_le_bergmanNorm hα.le hf hf1 hG (fun z hz ↦ (hGf z hz).2) h0
  rw [bergmanNorm_two_rpow_two hf hα hG fun z hz ↦ (hGf z hz).2] at h
  exact (ENNReal.ofReal_le_ofReal_iff (uFun_nonneg f hα.le)).1 h

/-- The lower bound of `l μ(E_f(l))` by the minimum of `|f|²` near the end of the rays. -/
private lemma lintegral_iInf_le_superlevel (hf : DifferentiableOn ℂ f (ball 0 1)) {r₀ l : ℝ}
    (hr₀ : r₀ ∈ Ico (0 : ℝ) 1) (hl : 0 < l) :
    ∫⁻ t : UnitAddCircle, (⨅ r ∈ Ioo r₀ 1, ‖f (r * toCircle t)‖ₑ ^ 2) ∂haarAddCircle ≤
      ENNReal.ofReal l * mobiusMeasure (superlevel f l) +
        ENNReal.ofReal (l / (1 - r₀ ^ 2)) := by
  set E := superlevel f l
  have hEm : MeasurableSet E := (isOpen_superlevel hf l).measurableSet
  set w : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (2 * r / (1 - r ^ 2) ^ 2)
  set ind : ℝ → UnitAddCircle → ℝ≥0∞ := fun r t ↦ E.indicator 1 (r * toCircle t) with hind
  have hindm : Measurable (Function.uncurry ind) := by
    have h : Measurable fun q : ℝ × UnitAddCircle ↦ (q.1 : ℂ) * toCircle q.2 :=
      (by fun_prop : Continuous fun q : ℝ × UnitAddCircle ↦
        (q.1 : ℂ) * toCircle q.2).measurable
    exact (measurable_one.indicator hEm).comp h
  have hμ : mobiusMeasure E =
      ∫⁻ t : UnitAddCircle, (∫⁻ r in Ioo (0 : ℝ) 1, w r * ind r t) ∂haarAddCircle := by
    rw [← lintegral_indicator_one hEm, lintegral_mobiusMeasure_eq (measurable_one.indicator hEm),
      lintegral_lintegral_swap]
    · exact lintegral_congr fun r ↦ (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    · exact ((by fun_prop : Measurable fun q : UnitAddCircle × ℝ ↦
        ENNReal.ofReal (2 * q.2 / (1 - q.2 ^ 2) ^ 2)).mul
        (hindm.comp measurable_swap)).aemeasurable
  have hr2 : 0 < 1 - r₀ ^ 2 := by nlinarith [hr₀.1, hr₀.2]
  set c : ℝ := l / (1 - r₀ ^ 2) with hc
  have hray : ∀ t : UnitAddCircle, (⨅ r ∈ Ioo r₀ 1, ‖f (r * toCircle t)‖ₑ ^ 2) ≤
      ENNReal.ofReal l * (∫⁻ r in Ioo (0 : ℝ) 1, w r * ind r t) + ENNReal.ofReal c := fun t ↦ by
    set m := ⨅ r ∈ Ioo r₀ 1, ‖f (r * toCircle t)‖ₑ ^ 2
    have hmtop : m ≠ ∞ := by
      obtain ⟨u, hu⟩ := exists_between hr₀.2
      exact ne_top_of_le_ne_top (ENNReal.pow_ne_top eNorm_ne_top) (iInf₂_le u hu)
    set M := m.toReal
    have hmM : m = ENNReal.ofReal M := (ENNReal.ofReal_toReal hmtop).symm
    obtain hMc | hMc := le_or_gt M c
    · rw [hmM]
      exact (ENNReal.ofReal_le_ofReal hMc).trans le_add_self
    have hc0 : 0 < c := div_pos hl hr2
    have hM0 : 0 < M := hc0.trans hMc
    set s : ℝ := √(1 - l / M) with hs
    have hlM : l / M < 1 - r₀ ^ 2 := by
      rw [div_lt_iff₀ hM0]
      rw [hc, div_lt_iff₀ hr2] at hMc
      linarith
    have hlM0 : 0 < l / M := div_pos hl hM0
    have hs2 : s ^ 2 = 1 - l / M := Real.sq_sqrt (by nlinarith [sq_nonneg r₀])
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hrs : r₀ < s := (Real.lt_sqrt hr₀.1).2 (by linarith)
    have hs1 : s < 1 := by nlinarith
    have hsub : ∫⁻ r in Ioo r₀ s, w r ≤ ∫⁻ r in Ioo (0 : ℝ) 1, w r * ind r t := by
      refine le_trans ?_ (lintegral_mono_set (Ioo_subset_Ioo hr₀.1 hs1.le))
      refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_
      have hr0 : 0 ≤ r := hr₀.1.trans hr.1.le
      have hr1 : r < 1 := hr.2.trans hs1
      have hnorm : ‖(r : ℂ) * toCircle t‖ = r := by simp [abs_of_nonneg hr0]
      have hmem : (r : ℂ) * toCircle t ∈ E := by
        refine ⟨mem_ball_zero_iff.2 (hnorm.trans_lt hr1), ?_⟩
        have h1 : m ≤ ‖f (r * toCircle t)‖ₑ ^ 2 := iInf₂_le r ⟨hr.1, hr1⟩
        rw [hmM, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
          ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at h1
        have h2 : l / M < 1 - r ^ 2 := by
          have : r ^ 2 < s ^ 2 := pow_lt_pow_left₀ hr.2 hr0 two_ne_zero
          linarith
        rw [div_lt_iff₀ hM0, mul_comm] at h2
        rw [hnorm]
        have h3 : 0 ≤ 1 - r ^ 2 := by nlinarith
        exact h2.trans_le (mul_le_mul_of_nonneg_right h1 h3)
      simp [hind, indicator_of_mem hmem]
    have hsplit : ∫⁻ r in Ioc 0 s, w r = (∫⁻ r in Ioc 0 r₀, w r) + ∫⁻ r in Ioo r₀ s, w r := by
      rw [setLIntegral_congr (Ioo_ae_eq_Ioc (a := r₀) (b := s)),
        ← lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
        Ioc_union_Ioc_eq_Ioc hr₀.1 hrs.le]
    rw [lintegral_Ioc_radial ⟨hs0, hs1⟩, lintegral_Ioc_radial hr₀] at hsplit
    have hnn : ∀ u : ℝ, 0 ≤ u → u < 1 → 0 ≤ 1 / (1 - u ^ 2) - 1 := fun u h0 h1 ↦ by
      have : 0 < 1 - u ^ 2 := by nlinarith
      rw [sub_nonneg, le_div_iff₀ this]
      nlinarith
    have hval : 1 / (1 - s ^ 2) = M / l := by
      rw [hs2, sub_sub_cancel, one_div_div]
    have h1 : ENNReal.ofReal (M / l - 1 / (1 - r₀ ^ 2)) ≤ ∫⁻ r in Ioo r₀ s, w r := by
      have h2 : ENNReal.ofReal (M / l - 1 / (1 - r₀ ^ 2)) =
          ENNReal.ofReal (1 / (1 - s ^ 2) - 1) - ENNReal.ofReal (1 / (1 - r₀ ^ 2) - 1) := by
        rw [← ENNReal.ofReal_sub _ (hnn r₀ hr₀.1 hr₀.2), hval]
        ring_nf
      rw [h2, hsplit, ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]
    have h3 : M = l * (M / l - 1 / (1 - r₀ ^ 2)) + c := by
      rw [hc]
      field_simp
      ring
    have h4 : 0 ≤ M / l - 1 / (1 - r₀ ^ 2) := by
      have h5 : l * (1 / (1 - r₀ ^ 2)) = c := by rw [hc, mul_one_div]
      rw [sub_nonneg, le_div_iff₀' hl, h5]
      exact hMc.le
    rw [hmM]
    conv_lhs => rw [h3]
    rw [ENNReal.ofReal_add (mul_nonneg hl.le h4) hc0.le, ENNReal.ofReal_mul hl.le]
    exact add_le_add_left (mul_le_mul_right (h1.trans hsub) _) _
  refine (lintegral_mono hray).trans_eq ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← hμ]
  simp

/-- Fatou's lemma for the minima of `|f|²` near the end of the rays. -/
private lemma one_le_of_forall_lintegral_iInf_le (hf : MemHardy 2 f) (hf1 : hardyNorm 2 f = 1)
    {K : ℝ≥0∞} (h : ∀ r₀ ∈ Ico (0 : ℝ) 1,
      ∫⁻ t : UnitAddCircle, (⨅ r ∈ Ioo r₀ 1, ‖f (r * toCircle t)‖ₑ ^ 2) ∂haarAddCircle ≤ K) :
    1 ≤ K := by
  have h2 : ENNReal.ofReal 2 = 2 := ENNReal.ofReal_ofNat 2
  have hf2 : MemHardy (ENNReal.ofReal 2) f := by rwa [h2]
  have hlim : ∫⁻ t, ‖radialLimit f t‖ₑ ^ 2 ∂haarAddCircle = 1 := by
    have h := eLpNorm_radialLimit two_pos hf2
    rw [h2, hf1] at h
    have h3 := eLpNorm_nnreal_pow_eq_lintegral (f := radialLimit f) (μ := haarAddCircle)
      (p := 2) two_ne_zero (aestronglyMeasurable_radialLimit two_pos hf2)
    simpa [h] using h3.symm
  set r₀ : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2) with hr₀def
  have hr₀ : ∀ n, r₀ n ∈ Ico (0 : ℝ) 1 := fun n ↦ by
    have h1 : 0 < 1 / ((n : ℝ) + 2) := by positivity
    have h3 : 1 / ((n : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [n.cast_nonneg (α := ℝ)]
    exact ⟨by simp only [hr₀def]; linarith, by simp only [hr₀def]; linarith⟩
  have hr₀1 : Tendsto r₀ atTop (𝓝 1) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    have h' := h.const_sub 1
    rw [sub_zero] at h'
    refine h'.congr fun n ↦ ?_
    simp only [hr₀def, Function.comp, Nat.cast_add, Nat.cast_one]
    ring
  set m : ℕ → UnitAddCircle → ℝ≥0∞ := fun n t ↦
    ⨅ r ∈ Ioo (r₀ n) 1, ‖f (r * toCircle t)‖ₑ ^ 2 with hmdef
  have hmm : ∀ n, Measurable (m n) := fun n ↦ by
    refine measurable_of_Iio fun c ↦ ?_
    have h : m n ⁻¹' Iio c =
        ⋃ r ∈ Ioo (r₀ n) 1, {t : UnitAddCircle | ‖f (r * toCircle t)‖ₑ ^ 2 < c} := by
      ext t
      simp [hmdef, iInf_lt_iff]
    rw [h]
    refine (isOpen_biUnion fun r hr ↦ isOpen_lt ?_ continuous_const).measurableSet
    have hmem : ∀ t : UnitAddCircle, (r : ℂ) * toCircle t ∈ ball (0 : ℂ) 1 := fun t ↦ by
      simpa [abs_of_nonneg ((hr₀ n).1.trans hr.1.le)] using hr.2
    have hc : Continuous fun t : UnitAddCircle ↦ f (r * toCircle t) :=
      hf.differentiableOn.continuousOn.comp_continuous
        (continuous_const.mul (continuous_subtypeVal.comp continuous_toCircle)) hmem
    exact (ENNReal.continuous_pow 2).comp hc.eNorm
  have hae : ∀ᵐ t ∂haarAddCircle, liminf (fun n ↦ m n t) atTop = ‖radialLimit f t‖ₑ ^ 2 := by
    filter_upwards [ae_tendsto_radialLimit two_pos hf2] with t ht
    have htend : Tendsto (fun r : ℝ ↦ ‖f (r * toCircle t)‖ₑ ^ 2) (𝓝[<] 1)
        (𝓝 (‖radialLimit f t‖ₑ ^ 2)) :=
      ((ENNReal.continuous_pow 2).tendsto _).comp ht.eNorm
    refine (tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ .of_forall fun n ↦ ?_⟩).liminf_eq
    · obtain ⟨d, hcd, hd⟩ := exists_between hc
      obtain ⟨a, ha, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' zero_lt_one).1
        (htend.eventually_const_lt hd)
      filter_upwards [hr₀1.eventually_const_lt ha] with n hn'
      exact hcd.trans_le (le_iInf₂ fun r hr ↦ (hsub ⟨hn'.trans hr.1, hr.2⟩).le)
    · refine lt_of_le_of_lt ?_ hc
      refine ge_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsLT (hr₀ n).2] with r hr
      exact iInf₂_le r hr
  calc (1 : ℝ≥0∞) = ∫⁻ t, liminf (fun n ↦ m n t) atTop ∂haarAddCircle := by
        rw [lintegral_congr_ae hae, hlim]
    _ ≤ liminf (fun n ↦ ∫⁻ t, m n t ∂haarAddCircle) atTop := lintegral_liminf_le hmm
    _ ≤ _ := liminf_le_of_le (h := fun b hb ↦ by
        obtain ⟨n, hn'⟩ := hb.exists
        exact hn'.trans (h _ (hr₀ n)))

/-- `l μ(E_f(l)) → ‖f‖² = 1` as `l → 0`. -/
private lemma tendsto_mul_superlevel (hf : MemHardy 2 f) (hf1 : hardyNorm 2 f = 1) :
    Tendsto (fun l ↦ ENNReal.ofReal l * mobiusMeasure (superlevel f l)) (𝓝[>] 0) (𝓝 1) := by
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  swap
  · obtain ⟨g, hg, hgn, hmax, hμ⟩ := exists_max_at_zero hf
    have hg1 := hgn.trans hf1
    have hg0 : 0 < ‖g 0‖ ^ 2 := by
      refine (sq_nonneg _).lt_of_ne fun h ↦ ?_
      have hz : EqOn g 0 (ball 0 1) := fun z hz ↦ by
        have h1 := (hmax z hz).trans h.ge
        have h2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, mem_ball_zero_iff.1 hz]
        have h3 : ‖g z‖ ^ 2 = 0 :=
          le_antisymm (nonpos_of_mul_nonpos_left h1 h2) (sq_nonneg _)
        exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)
      rw [(hardyNorm_eq_zero_iff hg.differentiableOn two_ne_zero).2 hz] at hg1
      exact zero_ne_one hg1
    have h := tendsto_lintegral_rayMax hg
    rw [hg1, one_pow] at h
    refine (limsup_le_limsup ?_).trans_eq h.limsup_eq
    filter_upwards [Ioo_mem_nhdsGT hg0] with l hl
    rw [← hμ l hl.1]
    have h14 := measure_superlevel_add_one_le hg hl.1 hl.2
    refine (mul_le_mul_right (le_self_add.trans h14) _).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hl.1.le, mul_one_div_cancel hl.1.ne',
      ENNReal.ofReal_one, one_mul]
  refine one_le_of_forall_lintegral_iInf_le hf hf1 fun r₀ hr₀ ↦ ?_
  have h0 : Tendsto (fun l : ℝ ↦ ENNReal.ofReal (l / (1 - r₀ ^ 2))) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun l : ℝ ↦ l / (1 - r₀ ^ 2)) (𝓝 0) (𝓝 (0 / (1 - r₀ ^ 2))) :=
      tendsto_id.div_const _
    rw [zero_div] at h
    simpa using ENNReal.tendsto_ofReal (h.mono_left nhdsWithin_le_nhds)
  refine le_of_forall_lt fun c hc ↦ ?_
  obtain ⟨d, hcd, hd⟩ := exists_between hc
  obtain ⟨e, hce, hed⟩ := exists_between hcd
  have hsum' : ∀ᶠ l in 𝓝[>] (0 : ℝ), ENNReal.ofReal (l / (1 - r₀ ^ 2)) < d - e :=
    h0.eventually_lt_const (tsub_pos_of_lt hed)
  refine hce.trans_le (le_liminf_of_le (h := ?_))
  filter_upwards [hsum', self_mem_nhdsWithin] with l hl (hl0 : 0 < l)
  have h1 := hd.le.trans (lintegral_iInf_le_superlevel hf.differentiableOn (hr₀) hl0)
  by_contra! h3
  have h4 : d < e + (d - e) := h1.trans_lt (ENNReal.add_lt_add_of_lt_of_le
    (ne_top_of_lt hl) h3 le_rfl |>.trans_le (add_le_add_right hl.le _))
  rw [add_tsub_cancel_of_le hed.le] at h4
  exact lt_irrefl _ h4

/-- `α (α - 1) ∫_a^b l^{α - 2} dl = α (b^{α - 1} - a^{α - 1})`. -/
private lemma lintegral_Ioo_kernel (hα : 1 < α) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫⁻ l in Ioo a b, ENNReal.ofReal (α * (α - 1) * l ^ (α - 2)) =
      ENNReal.ofReal (α * (b ^ (α - 1) - a ^ (α - 1))) := by
  have h1 : IntervalIntegrable (fun l : ℝ ↦ α * (α - 1) * l ^ (α - 2)) volume a b :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
  have e : α - 2 + 1 = α - 1 := by ring
  rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal h1.1,
    ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith)), e]
  · have : α - 1 ≠ 0 := by linarith
    congr 1
    field_simp
  · refine ae_restrict_of_forall_mem measurableSet_Ioc fun l hl ↦ ?_
    exact mul_nonneg (by nlinarith) (Real.rpow_nonneg (ha.trans hl.1.le) _)

/-- `U_f(α)` as a mean of `l μ(E_f(l))`. -/
private lemma ofReal_uFun_eq_mean (hα : 1 < α) (hf : MemHardy 2 f) (hf1 : hardyNorm 2 f = 1) :
    ENNReal.ofReal (uFun f α) = ∫⁻ l in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (α * (α - 1) * l ^ (α - 2)) *
        (ENNReal.ofReal l * mobiusMeasure (superlevel f l)) := by
  rw [ofReal_uFun hα hf, bergmanNorm_rpow_eq_superlevel hα hf hf1,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun l hl ↦ ?_
  have h : l ^ (α - 1) = l ^ (α - 2) * l := by
    rw [show α - 1 = α - 2 + 1 by ring, Real.rpow_add_one hl.1.ne']
  have h0 : 0 ≤ α * (α - 1) := by nlinarith
  have hx : 0 ≤ l ^ (α - 2) := Real.rpow_nonneg hl.1.le _
  rw [h, ENNReal.ofReal_mul hx, ENNReal.ofReal_mul h0]
  ring

/-- `U_f(1) = 1`, as a limit. -/
theorem tendsto_uFun_one (hf : MemHardy 2 f) (hf1 : hardyNorm 2 f = 1) :
    Tendsto (uFun f) (𝓝[>] 1) (𝓝 1) := by
  set h : ℝ → ℝ≥0∞ := fun l ↦ ENNReal.ofReal l * mobiusMeasure (superlevel f l)
  obtain ⟨C, hC⟩ := theorem6
  have hbound : ∀ l ∈ Ioo (0 : ℝ) 1, h l ≤ ENNReal.ofReal C := fun l hl ↦ by
    refine (mul_le_mul_right (hC f hf hf1 l hl) _).trans ?_
    rw [← ENNReal.ofReal_mul hl.1.le]
    have h1 : l * (C * (1 / l - 1)) = C * (1 - l) := by
      have := hl.1.ne'
      field_simp
    rw [h1]
    obtain hC0 | hC0 := le_total 0 C
    · exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hC0 (by linarith [hl.1]))
    · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hC0 (by linarith [hl.2]))]
      exact zero_le
  have hlim : Tendsto h (𝓝[>] 0) (𝓝 1) := tendsto_mul_superlevel hf hf1
  have hpow : ∀ δ : ℝ, 0 < δ → Tendsto (fun α : ℝ ↦ δ ^ (α - 1)) (𝓝[>] 1) (𝓝 1) :=
    fun δ hδ ↦ by
      have h1 : Continuous fun α : ℝ ↦ δ ^ (α - 1) :=
        (Real.continuous_const_rpow hδ.ne').comp (continuous_id.sub continuous_const)
      have h2 := h1.tendsto 1
      rw [sub_self, Real.rpow_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
  have hid : Tendsto (fun α : ℝ ↦ α) (𝓝[>] 1) (𝓝 1) := nhdsWithin_le_nhds
  have hsplit : ∀ α δ : ℝ, 1 < α → δ ∈ Ioo (0 : ℝ) 1 → ENNReal.ofReal (uFun f α) =
      (∫⁻ l in Ioo 0 δ, ENNReal.ofReal (α * (α - 1) * l ^ (α - 2)) * h l) +
        ∫⁻ l in Ico δ 1, ENNReal.ofReal (α * (α - 1) * l ^ (α - 2)) * h l := fun α δ hα hδ ↦ by
    rw [ofReal_uFun_eq_mean hα hf hf1, ← Ioo_union_Ico_eq_Ioo hδ.1 hδ.2.le,
      lintegral_union measurableSet_Ico
        (Ico_disjoint_Ico_same.mono_left Ioo_subset_Ico_self)]
  have key : Tendsto (fun α ↦ ENNReal.ofReal (uFun f α)) (𝓝[>] 1) (𝓝 1) := by
    refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
    · obtain ⟨d, hcd, hd⟩ := exists_between hc
      obtain ⟨δ, hδ, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' zero_lt_one).1
        (hlim.eventually_const_lt hd)
      set δ' := min δ (1 / 2)
      have hδ' : δ' ∈ Ioo (0 : ℝ) 1 := ⟨lt_min hδ (by norm_num),
        (min_le_right _ _).trans_lt (by norm_num)⟩
      have h1 : Tendsto (fun α : ℝ ↦ ENNReal.ofReal (α * δ' ^ (α - 1)) * d) (𝓝[>] 1) (𝓝 d) := by
        have h2 := ENNReal.tendsto_ofReal (hid.mul (hpow δ' hδ'.1))
        rw [mul_one, ENNReal.ofReal_one] at h2
        have h3 := ENNReal.Tendsto.mul_const (b := d) h2 (Or.inl one_ne_zero)
        rwa [one_mul] at h3
      filter_upwards [h1.eventually_const_lt hcd, self_mem_nhdsWithin] with α hα (hα1 : 1 < α)
      refine hα.trans_le ?_
      rw [hsplit α δ' hα1 hδ']
      refine le_add_of_le_of_nonneg ?_ zero_le
      have h4 := lintegral_Ioo_kernel hα1 le_rfl hδ'.1.le
      rw [Real.zero_rpow (by linarith), sub_zero] at h4
      rw [← h4, ← lintegral_mul_const _ (by fun_prop)]
      refine setLIntegral_mono' measurableSet_Ioo fun l hl ↦ mul_le_mul_right ?_ _
      exact (hsub ⟨hl.1, hl.2.trans_le (min_le_left _ _)⟩).le
    · obtain ⟨d, hd, hdc⟩ := exists_between hc
      obtain ⟨δ, hδ, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' zero_lt_one).1
        (hlim.eventually_lt_const hd)
      set δ' := min δ (1 / 2)
      have hδ' : δ' ∈ Ioo (0 : ℝ) 1 := ⟨lt_min hδ (by norm_num),
        (min_le_right _ _).trans_lt (by norm_num)⟩
      have h1 : Tendsto (fun α : ℝ ↦ ENNReal.ofReal (α * δ' ^ (α - 1)) * d +
          ENNReal.ofReal (α * (1 - δ' ^ (α - 1))) * ENNReal.ofReal C) (𝓝[>] 1) (𝓝 d) := by
        have h2 := ENNReal.tendsto_ofReal (hid.mul (hpow δ' hδ'.1))
        rw [mul_one, ENNReal.ofReal_one] at h2
        have h3 := ENNReal.Tendsto.mul_const (b := d) h2 (Or.inl one_ne_zero)
        have h4 := ENNReal.tendsto_ofReal (hid.mul ((hpow δ' hδ'.1).const_sub 1))
        rw [sub_self, mul_zero, ENNReal.ofReal_zero] at h4
        have h5 := ENNReal.Tendsto.mul_const (b := ENNReal.ofReal C) h4
          (Or.inr ENNReal.ofReal_ne_top)
        have h6 := h3.add h5
        rwa [one_mul, zero_mul, add_zero] at h6
      filter_upwards [h1.eventually_lt_const hdc, self_mem_nhdsWithin] with α hα (hα1 : 1 < α)
      refine lt_of_le_of_lt ?_ hα
      rw [hsplit α δ' hα1 hδ']
      refine add_le_add ?_ ?_
      · have h4 := lintegral_Ioo_kernel hα1 le_rfl hδ'.1.le
        rw [Real.zero_rpow (by linarith), sub_zero] at h4
        rw [← h4, ← lintegral_mul_const _ (by fun_prop)]
        refine setLIntegral_mono' measurableSet_Ioo fun l hl ↦ mul_le_mul_right ?_ _
        exact (hsub ⟨hl.1, hl.2.trans_le (min_le_left _ _)⟩).le
      · have h4 := lintegral_Ioo_kernel hα1 hδ'.1.le hδ'.2.le
        rw [Real.one_rpow] at h4
        rw [← h4, ← lintegral_mul_const _ (by fun_prop), setLIntegral_congr Ioo_ae_eq_Ico.symm]
        refine setLIntegral_mono' measurableSet_Ioo fun l hl ↦ mul_le_mul_right ?_ _
        exact hbound l ⟨hδ'.1.trans hl.1, hl.2⟩
  have h := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp key
  rw [ENNReal.toReal_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : 1 < α)
  exact ENNReal.toReal_ofReal (uFun_nonneg f hα.le)

/-- `U_f' ≤ 0` somewhere in every interval of length `1`. -/
theorem exists_deriv_uFun_nonpos (hα : 1 ≤ α) (hf : MemHardy 2 f) (hf1 : hardyNorm 2 f = 1)
    (h0 : ∀ z ∈ ball (0 : ℂ) 1, f z ≠ 0) : ∃ a ∈ Ioo α (α + 1), deriv (uFun f) a ≤ 0 := by
  classical
  set V : ℝ → ℝ := fun x ↦ if x = 1 then 1 else uFun f x
  have hVU : ∀ x, 1 < x → V =ᶠ[𝓝 x] uFun f := fun x hx ↦ by
    filter_upwards [isOpen_ne.mem_nhds hx.ne'] with y hy
    exact ite_eq_right hy
  have hd : ∀ x, 1 < x → HasDerivAt V (deriv (uFun f) x) x := fun x hx ↦
    (hasDerivAt_uFun hx hf).differentiableAt.hasDerivAt.congr_of_eventuallyEq (hVU x hx)
  have hcont : ContinuousOn V (Icc α (α + 1)) := fun x hx ↦ by
    obtain h1 | h1 := (hα.trans hx.1).eq_or_lt
    swap
    · exact (hd x h1).continuousAt.continuousWithinAt
    subst h1
    have hα1 : α = 1 := le_antisymm hx.1 hα
    refine ContinuousWithinAt.mono (t := Ici 1) ?_ (hα1 ▸ Icc_subset_Ici_self)
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt]
    have h1 : V 1 = 1 := ite_eq_left rfl
    rw [h1]
    refine (tendsto_uFun_one hf hf1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 1 < y)
    exact (ite_eq_right hy.ne').symm
  have hle : V (α + 1) ≤ V α := by
    have h2 : V (α + 1) = uFun f (α + 1) := ite_eq_right (by linarith : (1 : ℝ) < α + 1).ne'
    rw [h2]
    obtain rfl | h1 := hα.eq_or_lt
    · have h1 : V 1 = 1 := ite_eq_left rfl
      have h := uFun_add_one_le_bergmanNorm le_rfl hf hf1 hf.differentiableOn
        (fun z _ ↦ (Real.rpow_one _).symm) h0
      have hb : bergmanNorm 2 1 f = 1 := by rw [bergmanNorm, ite_eq_left rfl, hf1]
      rw [hb, ENNReal.one_rpow, ENNReal.ofReal_le_one] at h
      rwa [h1]
    · have h3 : V α = uFun f α := ite_eq_right h1.ne'
      rw [h3]
      exact uFun_add_one_le h1 hf hf1 h0
  obtain ⟨a, ha, h⟩ := exists_hasDerivAt_eq_slope V (deriv (uFun f)) (lt_add_one α) hcont
    fun x hx ↦ hd x (hα.trans_lt hx.1)
  refine ⟨a, ha, ?_⟩
  rw [h, add_sub_cancel_left, div_one]
  linarith

/-- If `f` is a normalized reproducing kernel, then `U_f = 1`. -/
theorem uFun_kernel (hα : 1 < α) {w c : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (hc : ‖c‖ ^ 2 = 1 - ‖w‖ ^ 2) : uFun (fun z ↦ c / (1 - w * z)) α = 1 := by
  have hw1 := mem_ball_zero_iff.1 hw
  set a := starRingEnd ℂ w with ha
  have ha1 : ‖a‖ < 1 := by rwa [ha, RCLike.norm_conj]
  have hcw : starRingEnd ℂ a = w := Complex.conj_conj w
  have hF : ∀ z ∈ ball (0 : ℂ) 1, ‖c / (1 - w * z)‖ ^ 2 * (1 - ‖z‖ ^ 2) =
      1 - ‖(a - z) / (1 - starRingEnd ℂ a * z)‖ ^ 2 := fun z hz ↦ by
    have hz1 := mem_ball_zero_iff.1 hz
    have h1 : 1 - w * z ≠ 0 := by
      refine sub_ne_zero.2 fun h ↦ ?_
      have h2 : ‖w * z‖ < 1 := by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) hz1.le).trans_lt hw1
      rw [← h, norm_one] at h2
      exact lt_irrefl _ h2
    have h2 : ‖1 - w * z‖ ^ 2 - ‖a - z‖ ^ 2 = (1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
      rw [ha]
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
        Complex.conj_im]
      ring
    have h3 : ‖1 - w * z‖ ≠ 0 := norm_ne_zero_iff.2 h1
    rw [hcw, norm_div, norm_div, div_pow, div_pow, hc]
    field_simp
    linear_combination -h2
  have hint : ∫⁻ z, ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α * (α - 1)) ∂mobiusMeasure = 1 := by
    have h := (isProbabilityMeasure_bergmanMeasure hα).measure_univ
    rw [bergmanMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
    rw [← h]
    simp only [mul_comm]
  have h := ofReal_integral_eq_lintegral_ofReal
    (μ := mobiusMeasure) (f := fun z ↦ (‖c / (1 - w * z)‖ ^ 2 * (1 - ‖z‖ ^ 2)) ^ α * (α - 1))
  have hnn : 0 ≤ᵐ[mobiusMeasure] fun z ↦
      (‖c / (1 - w * z)‖ ^ 2 * (1 - ‖z‖ ^ 2)) ^ α * (α - 1) :=
    ae_mem_ball_mobiusMeasure.mono fun z hz ↦ mul_nonneg (Real.rpow_nonneg
      (norm_sq_mul_nonneg (fun z ↦ c / (1 - w * z)) hz) _) (sub_nonneg.2 hα.le)
  have hlin : ∫⁻ z, ENNReal.ofReal
      ((‖c / (1 - w * z)‖ ^ 2 * (1 - ‖z‖ ^ 2)) ^ α * (α - 1)) ∂mobiusMeasure = 1 := by
    rw [← hint, ← lintegral_mobiusMeasure_comp ha1
      (fun z ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α * (α - 1)))]
    exact lintegral_congr_ae (ae_mem_ball_mobiusMeasure.mono fun z hz ↦ by
      simp only [hF z hz])
  have hm : AEStronglyMeasurable (fun z ↦
      (‖c / (1 - w * z)‖ ^ 2 * (1 - ‖z‖ ^ 2)) ^ α * (α - 1)) mobiusMeasure :=
    (((by fun_prop : Measurable fun z : ℂ ↦
      ‖c / (1 - w * z)‖ ^ 2 * (1 - ‖z‖ ^ 2)).pow_const α).mul_const _).aestronglyMeasurable
  have hI : Integrable (fun z ↦
      (‖c / (1 - w * z)‖ ^ 2 * (1 - ‖z‖ ^ 2)) ^ α * (α - 1)) mobiusMeasure :=
    ⟨hm, (hasFiniteIntegral_iff_ofReal hnn).2 (hlin ▸ ENNReal.one_lt_top)⟩
  have h1 := h hI hnn
  rw [hlin, ENNReal.ofReal_eq_one, integral_mul_const] at h1
  rw [uFun_eq, mul_comm]
  exact h1

/-- If `f` is not a reproducing kernel, then `|f(z)|² (1 - |z|²) < ‖f‖²` for every `z`. -/
theorem norm_sq_mul_lt (hf : MemHardy 2 f)
    (hk : ¬ ∃ w ∈ ball (0 : ℂ) 1, ∃ c : ℂ, EqOn f (fun z ↦ c / (1 - w * z)) (ball 0 1)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : ‖f z‖ ^ 2 * (1 - ‖z‖ ^ 2) < (hardyNorm 2 f).toReal ^ 2 := by
  have hz1 := mem_ball_zero_iff.1 hz
  refine lt_of_le_of_ne (norm_sq_mul_le hf hz) fun heq ↦ hk ?_
  obtain ⟨g, hg, hgn, hg0, hfg⟩ := exists_moebius hf hz1
  set b : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (‖taylorCoeff g n‖ ^ 2) with hb
  have hN : hardyNorm 2 g ^ (2 : ℝ) = ∑' n, b n := by
    have h12 : (1 / 2 : ℝ) * 2 = 1 := by norm_num
    rw [hardyNorm_two_eq_tsum hg.differentiableOn, ← ENNReal.rpow_mul, h12, ENNReal.rpow_one]
  have hb0 : b 0 = ∑' n, b n := by
    rw [← hN, hgn, ← ENNReal.ofReal_toReal hf.hardyNorm_lt_top.ne,
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg zero_le_two, Real.rpow_two, ← heq,
      ← hg0]
    simp [hb, taylorCoeff]
  have hzero : ∀ n, n ≠ 0 → taylorCoeff g n = 0 := fun n hn ↦ by
    have h1 : b 0 + b n ≤ ∑' m, b m := by
      have h := _root_.sum_le_tsum (f := b) {0, n}
      rwa [Finset.sum_pair (Ne.symm hn)] at h
    rw [← hb0] at h1
    have h2 : b n = 0 :=
      nonpos_iff_eq_zero.1 ((ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).1
        (h1.trans_eq (add_zero _).symm))
    rw [ENNReal.ofReal_eq_zero] at h2
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _)))
  have hconst : ∀ u ∈ ball (0 : ℂ) 1, g u = taylorCoeff g 0 := fun u hu ↦ by
    have h1 := hasSum_taylorCoeff hg.differentiableOn hu
    have h2 : HasSum (fun n ↦ taylorCoeff g n * u ^ n) (taylorCoeff g 0 * u ^ 0) :=
      hasSum_single 0 fun n hn ↦ by rw [hzero n hn, zero_mul]
    rw [pow_zero, mul_one] at h2
    exact h1.unique h2
  refine ⟨starRingEnd ℂ z, by rwa [mem_ball_zero_iff, RCLike.norm_conj],
    taylorCoeff g 0 * √(1 - ‖z‖ ^ 2), fun u hu ↦ ?_⟩
  have hmem : (z - u) / (1 - starRingEnd ℂ z * u) ∈ ball (0 : ℂ) 1 := by
    have hu1 := mem_ball_zero_iff.1 hu
    have h1 : 1 - starRingEnd ℂ z * u ≠ 0 := by
      refine sub_ne_zero.2 fun h ↦ ?_
      have h2 : ‖starRingEnd ℂ z * u‖ < 1 := by
        rw [norm_mul, RCLike.norm_conj]
        exact (mul_le_of_le_one_right (norm_nonneg _) hu1.le).trans_lt hz1
      rw [← h, norm_one] at h2
      exact lt_irrefl _ h2
    have h2 : ‖1 - starRingEnd ℂ z * u‖ ^ 2 - ‖z - u‖ ^ 2 =
        (1 - ‖z‖ ^ 2) * (1 - ‖u‖ ^ 2) := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
        Complex.conj_im]
      ring
    have h3 : 0 < (1 - ‖z‖ ^ 2) * (1 - ‖u‖ ^ 2) :=
      mul_pos (by nlinarith [norm_nonneg z]) (by nlinarith [norm_nonneg u])
    rw [mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.2 h1)]
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)
  change f u = taylorCoeff g 0 * √(1 - ‖z‖ ^ 2) / (1 - starRingEnd ℂ z * u)
  rw [hfg u hu, hconst _ hmem, mul_div_assoc]

/-- If `f` is not a reproducing kernel, then `U_f` is eventually decreasing. -/
theorem exists_forall_deriv_uFun_neg (hf : MemHardy 2 f) (hf1 : hardyNorm 2 f = 1)
    (hk : ¬ ∃ w ∈ ball (0 : ℂ) 1, ∃ c : ℂ, EqOn f (fun z ↦ c / (1 - w * z)) (ball 0 1)) :
    ∃ A : ℝ, ∀ a > A, deriv (uFun f) a < 0 := by
  have hf0 : ¬ EqOn f 0 (ball 0 1) := fun h ↦ by
    rw [(hardyNorm_eq_zero_iff hf.differentiableOn two_ne_zero).2 h] at hf1
    exact zero_ne_one hf1
  obtain ⟨b, hb, hmax⟩ := exists_isMax_norm_sq_mul hf hf0
  set F : ℂ → ℝ := fun z ↦ ‖f z‖ ^ 2 * (1 - ‖z‖ ^ 2) with hF
  have hcont : ContinuousOn F (ball 0 1) :=
    (hf.differentiableOn.continuousOn.norm.pow 2).mul (by fun_prop)
  have hm1 : F b < 1 := by
    have h := norm_sq_mul_lt hf hk hb
    rwa [hf1, ENNReal.toReal_one, one_pow] at h
  have hm0 : 0 < F b := by
    refine (norm_sq_mul_nonneg f hb).lt_of_ne fun h ↦ hf0 fun z hz ↦ ?_
    have h1 : F z ≤ 0 := (hmax z hz).trans h.ge
    have h2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, mem_ball_zero_iff.1 hz]
    have h3 : ‖f z‖ ^ 2 = 0 := le_antisymm (nonpos_of_mul_nonpos_left h1 h2) (sq_nonneg _)
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)
  set δ := -Real.log (F b) with hδ
  have hδ0 : 0 < δ := neg_pos.2 (Real.log_neg hm0 hm1)
  refine ⟨1 + 1 / δ, fun a ha ↦ ?_⟩
  have ha1 : 1 < a := by
    have : 0 < 1 / δ := by positivity
    linarith
  have hI0 : 0 < ∫ z, F z ^ a ∂mobiusMeasure := by
    refine (integral_nonneg_of_ae (ae_mem_ball_mobiusMeasure.mono fun z hz ↦
      Real.rpow_nonneg (norm_sq_mul_nonneg f hz) _)).lt_of_ne fun h ↦ ?_
    have h1 := (integral_eq_zero_iff_of_nonneg_ae (ae_mem_ball_mobiusMeasure.mono fun z hz ↦
      Real.rpow_nonneg (norm_sq_mul_nonneg f hz) _) (integrable_rpow hf ha1)).1 h.symm
    have hac : volume.restrict (ball (0 : ℂ) 1) ≪ mobiusMeasure := by
      refine withDensity_absolutelyContinuous' (by fun_prop) ?_
      refine ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦ ?_
      have : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, mem_ball_zero_iff.1 hz]
      exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
    have h2 : F =ᵐ[volume.restrict (ball (0 : ℂ) 1)] 0 := by
      filter_upwards [hac.ae_le h1, ae_restrict_mem measurableSet_ball] with z hz hzb
      exact ((Real.rpow_eq_zero_iff_of_nonneg (norm_sq_mul_nonneg f hzb)).1 hz).1
    have h3 := Measure.eqOn_open_of_ae_eq h2 isOpen_ball hcont continuousOn_const hb
    exact hm0.ne' h3
  have hlog := (hasDerivAt_integral_rpow hf ha1).1
  have hle : ∫ z, F z ^ a * Real.log (F z) ∂mobiusMeasure ≤
      -δ * ∫ z, F z ^ a ∂mobiusMeasure := by
    rw [← integral_const_mul]
    refine integral_mono_ae hlog ((integrable_rpow hf ha1).const_mul _)
      (ae_mem_ball_mobiusMeasure.mono fun z hz ↦ ?_)
    change F z ^ a * Real.log (F z) ≤ -δ * F z ^ a
    obtain h0 | h0 := (show 0 ≤ F z from norm_sq_mul_nonneg f hz).eq_or_lt
    · rw [← h0, Real.zero_rpow (by linarith), zero_mul, mul_zero]
    rw [hδ, neg_neg, mul_comm (Real.log (F b))]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log h0 (hmax z hz)) (Real.rpow_nonneg h0.le _)
  have hd : HasDerivAt (uFun f) (∫ z, F z ^ a ∂mobiusMeasure +
      (a - 1) * ∫ z, F z ^ a * Real.log (F z) ∂mobiusMeasure) a := by
    have h := ((hasDerivAt_id a).sub_const 1).mul (hasDerivAt_integral_rpow hf ha1).2
    have h' : uFun f = fun y ↦ (y - 1) * ∫ z, F z ^ y ∂mobiusMeasure := funext (uFun_eq f)
    rw [h']
    refine h.congr_deriv ?_
    simp only [id, one_mul, hF]
  rw [hd.deriv]
  have h1 : 1 < (a - 1) * δ := by
    rw [← div_lt_iff₀ hδ0]
    linarith
  have h2 := mul_le_mul_of_nonneg_left hle (sub_nonneg.2 ha1.le)
  nlinarith [mul_lt_mul_of_pos_right h1 hI0]

/-- A function that is analytic and without zeros in a neighbourhood of the closed disc is outer. -/
theorem isOuter_of_analyticOnNhd (hf : AnalyticOnNhd ℂ f (closedBall 0 1))
    (h0 : ∀ z ∈ closedBall (0 : ℂ) 1, f z ≠ 0) : IsOuter f := by
  have hsph : ∀ t : UnitAddCircle, (toCircle t : ℂ) ∈ closedBall (0 : ℂ) 1 := fun t ↦ by simp
  have hrad : ∀ t : UnitAddCircle, radialLimit f t = f (toCircle t) := fun t ↦ by
    refine Tendsto.limUnder_eq ?_
    have h1 : Tendsto (fun r : ℝ ↦ (r : ℂ) * toCircle t) (𝓝[<] 1) (𝓝 (toCircle t)) := by
      have h := ((by fun_prop : Continuous fun r : ℝ ↦ (r : ℂ) * (toCircle t : ℂ)).tendsto
        1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
      rwa [Complex.ofReal_one, one_mul] at h
    exact (hf _ (hsph t)).continuousAt.tendsto.comp h1
  have hc : Continuous fun t : UnitAddCircle ↦ Real.log ‖f (toCircle t)‖ := by
    have h : Continuous fun t : UnitAddCircle ↦ f (toCircle t) :=
      hf.continuousOn.comp_continuous (continuous_subtypeVal.comp continuous_toCircle) hsph
    exact h.norm.log fun t ↦ norm_ne_zero_iff.2 (h0 _ (hsph t))
  refine ⟨h0 0 (mem_closedBall_self zero_le_one), ?_, ?_⟩
  · simp only [hrad]
    exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  · simp only [hrad]
    have hh : InnerProductSpace.HarmonicOnNhd (fun z ↦ Real.log ‖f z‖) (closedBall 0 |(1 : ℝ)|) :=
      fun z hz ↦ by
        rw [abs_one] at hz
        exact (hf z hz).harmonicAt_log_norm (h0 z hz)
    have h := hh.circleAverage_eq
    rw [← AddCircle.integral_haarAddCircle_comp_toCircle (T := (1 : ℝ))] at h
    simpa using h.symm

/-- If `U_g' ≤ 0` then `‖g‖_{A^{2α}_α} ≤ ‖g‖_{H²} = 1`. -/
private lemma bergmanNorm_le_one_of_deriv_nonpos {g : ℂ → ℂ} (hg : MemHardy 2 g)
    (hg1 : hardyNorm 2 g = 1) (hd : ∀ a : ℝ, 1 < a → deriv (uFun g) a ≤ 0) (hα : 1 < α) :
    bergmanNorm (ENNReal.ofReal (2 * α)) α g ≤ 1 := by
  have hanti : AntitoneOn (uFun g) (Ioi 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 1) ?_ ?_ ?_
    · exact fun x hx ↦ (hasDerivAt_uFun hx hg).continuousAt.continuousWithinAt
    · rw [interior_Ioi]
      exact fun x hx ↦ (hasDerivAt_uFun hx hg).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      exact hd
  have hle : uFun g α ≤ 1 := by
    refine ge_of_tendsto (tendsto_uFun_one hg hg1) ?_
    filter_upwards [Ioo_mem_nhdsGT hα] with x hx
    exact hanti hx.1 hα hx.2.le
  have h := ENNReal.ofReal_le_ofReal hle
  rw [ofReal_uFun hα hg, ENNReal.ofReal_one] at h
  have h2 : 0 < 2 * α := by linarith
  exact (ENNReal.rpow_le_rpow_iff h2).1 (by rwa [ENNReal.one_rpow])

/-- The inequality (6) with constant `1` for `p = 2`, if Question 1 has an affirmative answer. -/
private lemma hardyBergman_two_of_question1 (h : Question1) (hα : 1 < α) : HardyBergman 2 α 1 := by
  intro f hf
  have h2 : ENNReal.ofReal 2 = 2 := ENNReal.ofReal_ofNat 2
  rw [h2] at hf
  rw [ENNReal.coe_one, ENNReal.one_rpow, one_mul, h2]
  have hα0 : 0 < 2 * α := by linarith
  by_cases hf0 : EqOn f 0 (ball 0 1)
  · have hb : bergmanNorm (ENNReal.ofReal (2 * α)) α f = 0 := by
      rw [bergmanNorm, ite_eq_right hα.ne']
      have hball : ∀ᵐ z ∂bergmanMeasure α, z ∈ ball (0 : ℂ) 1 :=
        (withDensity_absolutelyContinuous _ _).ae_le ae_mem_ball_mobiusMeasure
      rw [eLpNorm_congr_ae (g := 0) (hball.mono fun z hz ↦ hf0 hz), eLpNorm_zero]
    rw [hb]
    exact zero_le
  obtain ⟨ρ, hρ, hρ1, hρ0⟩ := exists_seq_radius hf.differentiableOn hf0
  refine bergmanNorm_le_of_dilate hα.le hα0 hf.differentiableOn hρ hρ1 fun n ↦ ?_
  obtain ⟨g, hg, hg0, hle, heq⟩ := exists_zeroFree_majorant hf.differentiableOn (hρ n) (hρ0 n)
  have hgd : DifferentiableOn ℂ g (ball 0 1) := hg.differentiableOn.mono ball_subset_closedBall
  have hgn : hardyNorm 2 g ≤ hardyNorm 2 f := by
    rw [hardyNorm_eq_eLpNorm_of_analyticOnNhd hg two_ne_zero]
    refine le_trans (le_of_eq (eLpNorm_congr_norm_ae ?_ ?_ (.of_forall fun t ↦
      (heq _ (mem_sphere_zero_iff_norm.2 (Circle.norm_coe _))).symm)))
      (le_iSup₂ (f := fun r (_ : r ∈ Ioo (0 : ℝ) 1) ↦
        eLpNorm (fun t : UnitAddCircle ↦ f (r * toCircle t)) 2 haarAddCircle) (ρ n) (hρ n))
    · exact (hg.continuousOn.comp_continuous (continuous_subtypeVal.comp continuous_toCircle)
        fun t ↦ mem_closedBall_zero_iff.2 (Circle.norm_coe _).le).aestronglyMeasurable
    · refine (hf.differentiableOn.continuousOn.comp_continuous
        (continuous_const.mul (continuous_subtypeVal.comp continuous_toCircle))
        fun t ↦ ?_).aestronglyMeasurable
      change (ρ n : ℂ) * (toCircle t : ℂ) ∈ ball (0 : ℂ) 1
      rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (hρ n).1.le]
      exact (hρ n).2
  have hN0 : hardyNorm 2 g ≠ 0 := fun h0 ↦ hg0 0 (mem_closedBall_self zero_le_one)
    ((hardyNorm_eq_zero_iff hgd two_ne_zero).1 h0 (mem_ball_self one_pos))
  have hNtop : hardyNorm 2 g ≠ ∞ := ne_top_of_le_ne_top hf.hardyNorm_lt_top.ne hgn
  set N := (hardyNorm 2 g).toReal with hN
  have hNpos : 0 < N := ENNReal.toReal_pos hN0 hNtop
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
  set u : ℂ → ℂ := fun z ↦ (N : ℂ)⁻¹ * g z with hu
  have hua : AnalyticOnNhd ℂ u (closedBall 0 1) := fun z hz ↦ analyticAt_const.mul (hg z hz)
  have hNe : ‖(N : ℂ)‖ₑ = hardyNorm 2 g := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hNpos.le, hN,
      ENNReal.ofReal_toReal hNtop]
  have hu1 : hardyNorm 2 u = 1 := by
    rw [hu, hardyNorm_const_mul, eNorm_inv hNc, hNe, ENNReal.inv_mul_cancel hN0 hNtop]
  have hum : MemHardy 2 u := ⟨hua.differentiableOn.mono ball_subset_closedBall,
    hu1 ▸ ENNReal.one_lt_top⟩
  have hout : IsOuter u := isOuter_of_analyticOnNhd hua fun z hz ↦
    mul_ne_zero (inv_ne_zero hNc) (hg0 z hz)
  have hub := bergmanNorm_le_one_of_deriv_nonpos hum hu1 (h u hum hout hu1) hα
  have hgu : g = fun z ↦ (N : ℂ) * u z := funext fun z ↦ (mul_inv_cancel_left₀ hNc _).symm
  have hgb : bergmanNorm (ENNReal.ofReal (2 * α)) α g ≤ hardyNorm 2 g := by
    have he : bergmanNorm (ENNReal.ofReal (2 * α)) α g =
        ‖(N : ℂ)‖ₑ * bergmanNorm (ENNReal.ofReal (2 * α)) α u := by
      rw [bergmanNorm, ite_eq_right hα.ne', bergmanNorm, ite_eq_right hα.ne']
      conv_lhs => rw [hgu]
      exact eLpNorm_const_smul (N : ℂ) u _ _
    rw [he, hNe]
    exact mul_le_of_le_one_right zero_le hub
  refine le_trans ?_ (hgb.trans hgn)
  rw [bergmanNorm, ite_eq_right hα.ne', bergmanNorm, ite_eq_right hα.ne']
  refine eLpNorm_mono_ae (aestronglyMeasurable_bergmanMeasure α ?_) ?_
  · refine hf.differentiableOn.comp (differentiableOn_id.const_mul _) fun z hz ↦ ?_
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ n).1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hρ n).2.le).trans_lt hz
  · have hball : ∀ᵐ z ∂bergmanMeasure α, z ∈ ball (0 : ℂ) 1 :=
      (withDensity_absolutelyContinuous _ _).ae_le ae_mem_ball_mobiusMeasure
    exact hball.mono fun z hz ↦ hle z (ball_subset_closedBall hz)

/-- **An affirmative answer to Question 1 implies Conjecture 1.** -/
theorem conjecture1_of_question1 (h : Question1) : Conjecture1 := by
  intro p hp hp2
  have hα : 1 ≤ 2 / p := by rwa [one_le_div hp]
  have hpp : 2 / (2 / p) = p := by field_simp
  have hB : HardyBergman 2 (2 / p) 1 := by
    obtain h1 | h1 := hα.eq_or_lt
    swap
    · exact hardyBergman_two_of_question1 h h1
    intro f _
    rw [← h1, mul_one, ENNReal.coe_one, ENNReal.one_rpow, one_mul, bergmanNorm, ite_eq_left rfl]
  have h1 := (conjecture1At_iff hα hp).2 ((hardyBergman_iff hα two_pos hp _).1 hB)
  rwa [hpp] at h1

end ContractiveHardy
