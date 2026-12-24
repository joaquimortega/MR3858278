/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ContractiveHardy.Hardy.Basic
import AnalysisToolkit.Complex.LocalEstimates
import AnalysisToolkit.Complex.Polar

/-!
# Bergman spaces

The norm of `A^p_α` in polar coordinates, the identity between the left-hand side of (3) and the
norm of `A²_α`, the comparison with the Hardy norms, density of the polynomials and completeness.

## Implementation notes

* Fatou's lemma is applied directly on the circles for `α = 1` in `bergmanNorm_le_of_dilate`:
  pointwise convergence is enough, uniform convergence is not used.
* Point evaluations (for completeness) come from the sub-mean-value inequality on discs for the area
  measure.
* `lintegral_bergmanMeasure_eq` does not use `1 < α`, and `bergmanNorm_le_of_dilate` does not use
  `0 < p`. The statements are frozen, so the linter reports the two unused variables.
-/

open MeasureTheory Metric Set Filter Topology AddCircle
open scoped ENNReal NNReal Real

public section

namespace ContractiveHardy

variable {f : ℂ → ℂ} {α p : ℝ}

omit f in
private lemma mul_toCircle_mem_ball {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) (t : UnitAddCircle) :
    (r : ℂ) * toCircle t ∈ ball (0 : ℂ) 1 := by
  simpa [abs_of_nonneg hr.1] using hr.2

private lemma continuous_circle (hf : DifferentiableOn ℂ f (ball 0 1)) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) : Continuous fun t : UnitAddCircle ↦ f (r * toCircle t) :=
  hf.continuousOn.comp_continuous
    (continuous_const.mul (continuous_subtypeVal.comp continuous_toCircle))
    (mul_toCircle_mem_ball hr)

private lemma measurable_indicator_ball (hf : DifferentiableOn ℂ f (ball 0 1)) :
    Measurable ((ball (0 : ℂ) 1).indicator f) := by
  classical
  exact hf.continuousOn.measurable_piecewise continuousOn_const measurableSet_ball

omit f in
private lemma bergmanMeasure_absolutelyContinuous (α : ℝ) :
    bergmanMeasure α ≪ volume.restrict (ball (0 : ℂ) 1) :=
  (withDensity_absolutelyContinuous _ _).trans (withDensity_absolutelyContinuous _ _)

omit f in
private lemma ae_mem_ball_bergmanMeasure (α : ℝ) :
    ∀ᵐ z ∂bergmanMeasure α, z ∈ ball (0 : ℂ) 1 :=
  (bergmanMeasure_absolutelyContinuous α).ae_le (ae_restrict_mem measurableSet_ball)

omit f in
private lemma lintegral_circleMap_eq {F : ℂ → ℝ≥0∞} (hF : Measurable F) (r : ℝ) :
    ∫⁻ θ in Ioc 0 (2 * π), F (circleMap 0 r θ) =
      ENNReal.ofReal (2 * π) * ∫⁻ t : UnitAddCircle, F (r * toCircle t) ∂haarAddCircle := by
  set H : ℝ → ℝ≥0∞ := fun θ ↦ F (circleMap 0 r θ)
  have hH : Measurable H := hF.comp (continuous_circleMap 0 r).measurable
  have h1 : ∫⁻ t : UnitAddCircle, F (r * toCircle t) ∂haarAddCircle =
      ∫⁻ x in Ioc (0 : ℝ) 1, H (2 * π * x) := by
    have hv : (volume : Measure UnitAddCircle) = haarAddCircle := by
      rw [volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
    rw [← hv, ← UnitAddCircle.lintegral_preimage 0, zero_add]
    refine lintegral_congr fun x ↦ ?_
    simp [H, toCircle_apply_mk, circleMap_zero, Circle.coe_exp]
  have h2 : ∫⁻ x in Ioc (0 : ℝ) 1, H (2 * π * x) =
      ENNReal.ofReal (2 * π)⁻¹ * ∫⁻ θ in Ioc 0 (2 * π), H θ := by
    have hpi : (0 : ℝ) < 2 * π := by positivity
    have he : (Ioc (0 : ℝ) 1).indicator (fun x ↦ H (2 * π * x)) =
        fun x ↦ (Ioc 0 (2 * π)).indicator H (2 * π * x) := by
      ext x
      have : 2 * π * x ∈ Ioc 0 (2 * π) ↔ x ∈ Ioc (0 : ℝ) 1 := by
        simp only [mem_Ioc, mul_pos_iff_of_pos_left hpi, mul_le_iff_le_one_right hpi]
      simp only [indicator, this]
    rw [← lintegral_indicator measurableSet_Ioc, he, ← lintegral_indicator measurableSet_Ioc,
      ← lintegral_map (hH.indicator measurableSet_Ioc) (measurable_const_mul (2 * π)),
      Real.map_volume_mul_left hpi.ne', lintegral_smul_measure, smul_eq_mul,
      abs_of_pos (inv_pos.2 hpi)]
  rw [h1, h2, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

/-- The Möbius invariant measure in polar coordinates. -/
theorem lintegral_mobiusMeasure_eq {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂mobiusMeasure =
      ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * r / (1 - r ^ 2) ^ 2) *
        ∫⁻ t : UnitAddCircle, F (r * toCircle t) ∂haarAddCircle := by
  have hw : Measurable fun z : ℂ ↦ ENNReal.ofReal (1 / (1 - ‖z‖ ^ 2) ^ 2 / π) := by fun_prop
  rw [mobiusMeasure, lintegral_withDensity_eq_lintegral_mul _ hw hF,
    AnalysisToolkit.setLIntegral_ball_eq_lintegral_circleMap 0 1 (hw.mul hF)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  have hn (θ : ℝ) : ‖circleMap 0 r θ‖ = r := by simp [abs_of_pos hr.1]
  simp only [Pi.mul_apply, hn]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_circleMap_eq hF, ← mul_assoc,
    ← mul_assoc, ← ENNReal.ofReal_mul hr.1.le, ← ENNReal.ofReal_mul]
  · congr 2
    have : (1 : ℝ) - r ^ 2 ≠ 0 := by nlinarith [hr.1, hr.2]
    field_simp
  · exact mul_nonneg hr.1.le (by positivity)

omit f in
/-- The radial integral of the weight of the Bergman measure. -/
private lemma lintegral_radial_weight (hα : 1 < α) {a : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) :
    ∫⁻ r in Ioo a 1, ENNReal.ofReal (2 * r * ((α - 1) * (1 - r ^ 2) ^ (α - 2))) =
      ENNReal.ofReal ((1 - a ^ 2) ^ (α - 1)) := by
  set G : ℝ → ℝ := fun r ↦ -(1 - r ^ 2) ^ (α - 1)
  set w : ℝ → ℝ := fun r ↦ 2 * r * ((α - 1) * (1 - r ^ 2) ^ (α - 2))
  have hG : ContinuousOn G (Icc a 1) := by
    refine (ContinuousOn.rpow_const (by fun_prop) fun x _ ↦ Or.inr ?_).neg
    linarith
  have hpos : ∀ r ∈ Ioo a 1, 0 < 1 - r ^ 2 := fun r hr ↦ by
    nlinarith [ha.1, hr.1, hr.2]
  have hd : ∀ r ∈ Ioo a 1, HasDerivAt G (w r) r := fun r hr ↦ by
    have h := ((((hasDerivAt_pow 2 r).const_sub 1).rpow_const (p := α - 1)
      (Or.inl (hpos r hr).ne'))).neg
    refine h.congr_deriv ?_
    rw [show α - 1 - 1 = α - 2 by ring]
    simp only [w]
    push_cast
    ring
  have hw : ∀ r ∈ Ioo a 1, 0 ≤ w r := fun r hr ↦ by
    have := ha.1.trans hr.1.le
    have := (hpos r hr).le
    have : 0 ≤ α - 1 := by linarith
    positivity
  have hint : IntegrableOn w (Ioc a 1) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hG hd hw
  have heq : ∫ r in a..1, w r = G 1 - G a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.2.le hG hd
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha.2.le).2 hint)
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.mono_set Ioo_subset_Ioc_self)
    ((ae_restrict_mem measurableSet_Ioo).mono hw), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ha.2.le, heq]
  have : α - 1 ≠ 0 := by linarith
  simp [G, Real.zero_rpow this]

omit f in
private lemma lintegral_bergmanMeasure_of_measurable {F : ℂ → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ z, F z ∂bergmanMeasure α =
      ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * r * ((α - 1) * (1 - r ^ 2) ^ (α - 2))) *
        ∫⁻ t : UnitAddCircle, F (r * toCircle t) ∂haarAddCircle := by
  have hw : Measurable fun z : ℂ ↦ ENNReal.ofReal ((α - 1) * (1 - ‖z‖ ^ 2) ^ α) := by fun_prop
  rw [bergmanMeasure, lintegral_withDensity_eq_lintegral_mul _ hw hF,
    lintegral_mobiusMeasure_eq (hw.mul hF)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  have h1 : (0 : ℝ) < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hn (t : UnitAddCircle) : ‖(r : ℂ) * toCircle t‖ = r := by simp [abs_of_pos hr.1]
  simp only [Pi.mul_apply, hn]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul (div_nonneg (by linarith [hr.1]) (sq_nonneg _))]
  congr 2
  rw [Real.rpow_sub h1, Real.rpow_two]
  ring

/-- `(α - 1) (1 - |z|²)^α dμ` is a probability measure for `α > 1`. -/
theorem isProbabilityMeasure_bergmanMeasure (hα : 1 < α) :
    IsProbabilityMeasure (bergmanMeasure α) := by
  constructor
  have h := lintegral_bergmanMeasure_of_measurable (α := α) (F := 1) measurable_one
  simp only [Pi.one_apply, lintegral_const, one_mul, measure_univ, mul_one] at h
  rw [h, lintegral_radial_weight hα ⟨le_rfl, one_pos⟩]
  simp

/-- Analytic functions in the disc are measurable for the measures of the Bergman spaces. -/
theorem aestronglyMeasurable_bergmanMeasure (α : ℝ) (hf : DifferentiableOn ℂ f (ball 0 1)) :
    AEStronglyMeasurable f (bergmanMeasure α) := by
  exact (hf.continuousOn.aestronglyMeasurable measurableSet_ball).mono_ac
    (bergmanMeasure_absolutelyContinuous α)

omit f in
private lemma eLpNorm_rpow_eq_lintegral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : X → ℂ} (hg : AEStronglyMeasurable g μ) {p : ℝ} (hp : 0 < p) :
    eLpNorm g (ENNReal.ofReal p) μ ^ p = ∫⁻ x, ‖g x‖ₑ ^ p ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top hg,
    ENNReal.toReal_ofReal hp.le, one_div, ENNReal.rpow_inv_rpow hp.ne']

/-- The Bergman norm in polar coordinates. -/
theorem lintegral_bergmanMeasure_eq (hα : 1 < α) (hp : 0 < p)
    (hf : DifferentiableOn ℂ f (ball 0 1)) :
    ∫⁻ z, ‖f z‖ₑ ^ p ∂bergmanMeasure α =
      ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * r * ((α - 1) * (1 - r ^ 2) ^ (α - 2))) *
        eLpNorm (fun t : UnitAddCircle ↦ f (r * toCircle t))
          (ENNReal.ofReal p) haarAddCircle ^ p := by
  set F := (ball (0 : ℂ) 1).indicator f with hF
  have hFm : Measurable F := measurable_indicator_ball hf
  have h1 : ∫⁻ z, ‖f z‖ₑ ^ p ∂bergmanMeasure α = ∫⁻ z, ‖F z‖ₑ ^ p ∂bergmanMeasure α :=
    lintegral_congr_ae ((ae_mem_ball_bergmanMeasure α).mono fun z hz ↦ by
      simp only [hF, indicator_of_mem hz])
  rw [h1, lintegral_bergmanMeasure_of_measurable (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  have hr' : r ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self hr
  rw [eLpNorm_rpow_eq_lintegral (continuous_circle hf hr').aestronglyMeasurable hp]
  simp only [hF, indicator_of_mem (mul_toCircle_mem_ball hr' _)]

/-- The norm (4), as it is written in the paper. -/
theorem bergmanNorm_eq_lintegral (hα : 1 < α) (hp : 0 < p)
    (hf : AEStronglyMeasurable f (bergmanMeasure α)) :
    bergmanNorm (ENNReal.ofReal p) α f =
      (∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖f z‖ ^ p * ((α - 1) * (1 - ‖z‖ ^ 2) ^ α))
        ∂mobiusMeasure) ^ (1 / p) := by
  have hw : Measurable fun z : ℂ ↦ ENNReal.ofReal ((α - 1) * (1 - ‖z‖ ^ 2) ^ α) := by fun_prop
  have hres : mobiusMeasure.restrict (ball (0 : ℂ) 1) = mobiusMeasure := by
    rw [mobiusMeasure, restrict_withDensity measurableSet_ball,
      Measure.restrict_restrict measurableSet_ball, inter_self]
  rw [bergmanNorm, ite_eq_right hα.ne',
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp.le, hres]
  congr 1
  rw [bergmanMeasure, lintegral_withDensity_eq_lintegral_mul_non_measurable _ hw
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine lintegral_congr fun z ↦ ?_
  rw [Pi.mul_apply, ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg (f z)) p),
    ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, ofReal_norm, mul_comm]

/-- Fatou's lemma for the dilations `f(ρ_n ·)`, for a measure carried by the disc. -/
private lemma eLpNorm_le_of_dilate {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (hf : DifferentiableOn ℂ f (ball 0 1)) {ρ : ℕ → ℝ} (hρ1 : Tendsto ρ atTop (𝓝 1))
    {g : X → ℂ} (hg : ∀ᵐ x ∂μ, g x ∈ ball (0 : ℂ) 1)
    (hm : ∀ n, AEStronglyMeasurable (fun x ↦ f (ρ n * g x)) μ)
    (hm' : AEStronglyMeasurable (fun x ↦ f (g x)) μ) {q K : ℝ≥0∞}
    (h : ∀ n, eLpNorm (fun x ↦ f (ρ n * g x)) q μ ≤ K) :
    eLpNorm (fun x ↦ f (g x)) q μ ≤ K := by
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm hm _ hm' (hg.mono fun x hx ↦ ?_)).trans
    (liminf_le_of_frequently_le' (Frequently.of_forall h))
  have h1 : Tendsto (fun n ↦ (ρ n : ℂ) * g x) atTop (𝓝 (g x)) := by
    simpa using ((Complex.continuous_ofReal.tendsto 1).comp hρ1).mul_const (g x)
  exact (hf.continuousOn.continuousAt (isOpen_ball.mem_nhds hx)).tendsto.comp h1

private lemma differentiableOn_dilate (hf : DifferentiableOn ℂ f (ball 0 1)) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) : DifferentiableOn ℂ (fun z ↦ f (r * z)) (ball 0 1) := by
  refine hf.comp (by fun_prop) fun z hz ↦ ?_
  rw [mem_ball_zero_iff] at hz ⊢
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
  exact (mul_le_of_le_one_right hr.1.le hz.le).trans_lt hr.2

omit f in
private lemma lintegral_radial_weight_mul_pow (hα : 1 < α) (n : ℕ) :
    ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * r * ((α - 1) * (1 - r ^ 2) ^ (α - 2))) *
        ENNReal.ofReal ((r ^ 2) ^ n) = ENNReal.ofReal (binomCoeff α n)⁻¹ := by
  set g : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal ((α - 1) * (s ^ n * (1 - s) ^ (α - 2)))
  have himage : (fun r : ℝ ↦ r ^ 2) '' Ioo 0 1 = Ioo 0 1 := by
    ext s
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨pow_pos hr.1 2, pow_lt_one₀ hr.1.le hr.2 two_ne_zero⟩
    · intro hs
      exact ⟨√s, ⟨Real.sqrt_pos.2 hs.1, (Real.sqrt_lt' one_pos).2 (by simpa using hs.2)⟩,
        Real.sq_sqrt hs.1.le⟩
  have hsub := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioo (0 : ℝ) 1)
    (f := fun r ↦ r ^ 2) (f' := fun r ↦ 2 * r) measurableSet_Ioo
    (fun r _ ↦ (by simpa using (hasDerivAt_pow 2 r).hasDerivWithinAt))
    (fun a ha b hb h ↦ (pow_left_inj₀ ha.1.le hb.1.le two_ne_zero).1 h) g
  rw [himage] at hsub
  have h1 : ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * r * ((α - 1) * (1 - r ^ 2) ^ (α - 2))) *
      ENNReal.ofReal ((r ^ 2) ^ n) = ∫⁻ s in Ioo (0 : ℝ) 1, g s := by
    rw [hsub]
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have h2 : (0 : ℝ) ≤ 2 * r := by linarith [hr.1]
    simp only [g, abs_of_nonneg h2]
    rw [← ENNReal.ofReal_mul' (by positivity), ← ENNReal.ofReal_mul h2]
    ring_nf
  have hI := inv_binomCoeff_eq_integral hα n
  have hne : ∫ s in (0 : ℝ)..1, s ^ n * (1 - s) ^ (α - 2) ≠ 0 := fun h ↦ by
    rw [h, mul_zero, inv_eq_zero] at hI
    exact (binomCoeff_pos (by linarith) n).ne' hI
  have hint : IntegrableOn (fun s : ℝ ↦ (α - 1) * (s ^ n * (1 - s) ^ (α - 2))) (Ioo 0 1) := by
    refine Integrable.const_mul ?_ _
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      (by_contra fun h ↦ hne (intervalIntegral.integral_undef h)))
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint, hI, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_
  have : 0 ≤ α - 1 := by linarith
  have : 0 ≤ 1 - s := by linarith [hs.2]
  have := hs.1.le
  dsimp
  positivity

/-- Parseval on the circle of radius `r`. -/
private lemma eLpNorm_circle_two_sq (hf : DifferentiableOn ℂ f (ball 0 1)) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    eLpNorm (fun t : UnitAddCircle ↦ f (r * toCircle t)) (ENNReal.ofReal 2) haarAddCircle
        ^ (2 : ℝ) =
      ∑' n, ENNReal.ofReal (‖taylorCoeff f n‖ ^ 2) * ENNReal.ofReal ((r ^ 2) ^ n) := by
  have hfr := differentiableOn_dilate hf hr
  rw [ENNReal.ofReal_ofNat, ← hardyNorm_dilate hf two_ne_zero hr,
    ← coeffNorm_one_eq_hardyNorm hfr, coeffNorm, one_div, ENNReal.rpow_inv_rpow two_ne_zero]
  refine tsum_congr fun n ↦ ?_
  rw [taylorCoeff_dilate, binomCoeff_one, div_one, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hr.1.le, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- **The left-hand side of (3) is the norm of `A²_α`**, `α = 2 / p`. -/
theorem coeffNorm_eq_bergmanNorm (hα : 1 ≤ α) (hf : DifferentiableOn ℂ f (ball 0 1)) :
    coeffNorm α f = bergmanNorm 2 α f := by
  rcases hα.eq_or_lt with rfl | hα'
  · rw [coeffNorm_one_eq_hardyNorm hf, bergmanNorm, ite_eq_left rfl]
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  have hm := aestronglyMeasurable_bergmanMeasure α hf
  rw [bergmanNorm, ite_eq_right hα'.ne', coeffNorm, h2,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp) ENNReal.ofReal_ne_top hm,
    ENNReal.toReal_ofReal zero_le_two, lintegral_bergmanMeasure_eq hα' two_pos hf]
  congr 1
  set w : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (2 * r * ((α - 1) * (1 - r ^ 2) ^ (α - 2)))
  have hw : Measurable w := by fun_prop
  have h3 : ∫⁻ r in Ioo (0 : ℝ) 1, w r *
        eLpNorm (fun t : UnitAddCircle ↦ f (r * toCircle t)) (ENNReal.ofReal 2) haarAddCircle
          ^ (2 : ℝ) =
      ∫⁻ r in Ioo (0 : ℝ) 1, ∑' n, ENNReal.ofReal (‖taylorCoeff f n‖ ^ 2) *
        (w r * ENNReal.ofReal ((r ^ 2) ^ n)) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    rw [eLpNorm_circle_two_sq hf hr, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun n ↦ by ring
  rw [h3, lintegral_tsum fun n ↦ by fun_prop]
  refine tsum_congr fun n ↦ ?_
  rw [lintegral_const_mul _ (by fun_prop), lintegral_radial_weight_mul_pow hα',
    ← ENNReal.ofReal_mul (by positivity), div_eq_mul_inv]

/-- The Bergman norms are at most the Hardy norm with the same exponent. -/
theorem bergmanNorm_le_hardyNorm (hα : 1 ≤ α) (hp : 0 < p) (hf : DifferentiableOn ℂ f (ball 0 1)) :
    bergmanNorm (ENNReal.ofReal p) α f ≤ hardyNorm (ENNReal.ofReal p) f := by
  rcases hα.eq_or_lt with rfl | hα'
  · rw [bergmanNorm, ite_eq_left rfl]
  set H := hardyNorm (ENNReal.ofReal p) f
  rw [bergmanNorm, ite_eq_right hα'.ne', ← ENNReal.rpow_le_rpow_iff hp,
    eLpNorm_rpow_eq_lintegral (aestronglyMeasurable_bergmanMeasure α hf) hp,
    lintegral_bergmanMeasure_eq hα' hp hf]
  calc _ ≤ ∫⁻ r in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (2 * r * ((α - 1) * (1 - r ^ 2) ^ (α - 2))) * H ^ p := by
        refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_
        gcongr
        exact le_iSup₂ (f := fun r (_ : r ∈ Ioo (0 : ℝ) 1) ↦ eLpNorm
          (fun t : UnitAddCircle ↦ f (r * toCircle t)) (ENNReal.ofReal p) haarAddCircle) r hr
    _ = H ^ p := by
        rw [lintegral_mul_const _ (by fun_prop), lintegral_radial_weight hα' ⟨le_rfl, one_pos⟩]
        simp

/-- The Bergman norms of the dilations tend to the Bergman norm; here, the lower bound. -/
theorem bergmanNorm_le_of_dilate (hα : 1 ≤ α) (hp : 0 < p) (hf : DifferentiableOn ℂ f (ball 0 1))
    {ρ : ℕ → ℝ} (hρ : ∀ n, ρ n ∈ Ioo (0 : ℝ) 1) (hρ1 : Tendsto ρ atTop (𝓝 1)) {K : ℝ≥0∞}
    (h : ∀ n, bergmanNorm (ENNReal.ofReal p) α (fun z ↦ f (ρ n * z)) ≤ K) :
    bergmanNorm (ENNReal.ofReal p) α f ≤ K := by
  rcases hα.eq_or_lt with rfl | hα'
  · simp only [bergmanNorm, ite_eq_left] at h ⊢
    refine iSup₂_le fun r hr ↦ ?_
    have hr' : r ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self hr
    refine eLpNorm_le_of_dilate hf hρ1 (g := fun t : UnitAddCircle ↦ (r : ℂ) * toCircle t)
      (Eventually.of_forall (mul_toCircle_mem_ball hr')) (fun n ↦ ?_)
      (continuous_circle hf hr').aestronglyMeasurable fun n ↦ ?_
    · exact (continuous_circle (differentiableOn_dilate hf (hρ n)) hr').aestronglyMeasurable
    · exact (le_iSup₂ (f := fun r (_ : r ∈ Ioo (0 : ℝ) 1) ↦ eLpNorm
        (fun t : UnitAddCircle ↦ f (ρ n * (r * toCircle t))) (ENNReal.ofReal p)
        haarAddCircle) r hr).trans (h n)
  simp only [bergmanNorm, ite_eq_right hα'.ne'] at h ⊢
  exact eLpNorm_le_of_dilate hf hρ1 (g := id) (ae_mem_ball_bergmanMeasure α)
    (fun n ↦ aestronglyMeasurable_bergmanMeasure α (differentiableOn_dilate hf (hρ n)))
    (aestronglyMeasurable_bergmanMeasure α hf) h

/-- **`H^p` is the limit of `A^p_α` as `α → 1⁺`.** -/
theorem tendsto_bergmanNorm_nhdsGT_one (hp : 0 < p) (hf : DifferentiableOn ℂ f (ball 0 1)) :
    Tendsto (fun α ↦ bergmanNorm (ENNReal.ofReal p) α f) (𝓝[>] 1)
      (𝓝 (hardyNorm (ENNReal.ofReal p) f)) := by
  set q := ENNReal.ofReal p
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  swap
  · filter_upwards [self_mem_nhdsWithin] with α (hα : 1 < α)
    exact (bergmanNorm_le_hardyNorm hα.le hp hf).trans_lt ha
  obtain ⟨r₀, hr₀, hM⟩ : ∃ r₀ ∈ Ioo (0 : ℝ) 1,
      a < eLpNorm (fun t : UnitAddCircle ↦ f (r₀ * toCircle t)) q haarAddCircle := by
    simpa only [hardyNorm, lt_iSup_iff, exists_prop] using ha
  set M := eLpNorm (fun t : UnitAddCircle ↦ f (r₀ * toCircle t)) q haarAddCircle
  have hr₀' : r₀ ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self hr₀
  have hb : 0 < 1 - r₀ ^ 2 := by nlinarith [hr₀.1, hr₀.2]
  have hlim : Tendsto (fun α : ℝ ↦ M * ENNReal.ofReal ((1 - r₀ ^ 2) ^ (α - 1)) ^ (1 / p))
      (𝓝[>] 1) (𝓝 M) := by
    have h1 : Tendsto (fun α : ℝ ↦ (1 - r₀ ^ 2) ^ (α - 1)) (𝓝 1) (𝓝 1) := by
      have : Continuous fun α : ℝ ↦ (1 - r₀ ^ 2) ^ (α - 1) :=
        (Real.continuous_const_rpow hb.ne').comp (by fun_prop)
      simpa using this.tendsto 1
    have h2 := ((ENNReal.tendsto_ofReal h1).ennrpow_const (1 / p)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 1))
    rw [ENNReal.ofReal_one, ENNReal.one_rpow] at h2
    simpa using ENNReal.Tendsto.const_mul h2 (Or.inl one_ne_zero) (a := M)
  filter_upwards [hlim.eventually_const_lt hM, self_mem_nhdsWithin] with α hα (h1 : 1 < α)
  refine hα.trans_le ?_
  rw [bergmanNorm, ite_eq_right h1.ne', ← ENNReal.rpow_le_rpow_iff hp,
    eLpNorm_rpow_eq_lintegral (aestronglyMeasurable_bergmanMeasure α hf) hp,
    lintegral_bergmanMeasure_eq h1 hp hf, ENNReal.mul_rpow_of_nonneg _ _ hp.le, one_div,
    ENNReal.rpow_inv_rpow hp.ne', ← lintegral_radial_weight h1 hr₀', mul_comm,
    ← lintegral_mul_const _ (by fun_prop)]
  refine le_trans (setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_)
    (lintegral_mono_set (Ioo_subset_Ioo_left hr₀.1.le))
  gcongr
  exact monotoneOn_eLpNorm_circle hf (by simpa [q] using hp) hr₀'
    ⟨hr₀.1.le.trans hr.1.le, hr.2⟩ hr.1.le

omit f p in
private lemma enorm_sub_rpow_le (a b : ℂ) {p : ℝ} (hp : 0 ≤ p) :
    ‖a - b‖ₑ ^ p ≤ 2 ^ p * (‖a‖ₑ ^ p + ‖b‖ₑ ^ p) := by
  have h1 : ‖a - b‖ₑ ≤ 2 * max ‖a‖ₑ ‖b‖ₑ := by
    rw [two_mul]
    exact eNorm_sub_le.trans (add_le_add (le_max_left _ _) (le_max_right _ _))
  refine (ENNReal.rpow_le_rpow h1 hp).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp]
  gcongr
  rcases max_cases ‖a‖ₑ ‖b‖ₑ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  exacts [le_self_add, le_add_self]

omit f p in
private lemma dilate_radius {ρ r : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hr : r ∈ Ioo (0 : ℝ) 1) :
    ρ * r ∈ Ico (0 : ℝ) 1 ∧ ρ * r ≤ r := by
  have h1 : ρ * r ≤ r := mul_le_of_le_one_left hr.1.le hρ.2.le
  exact ⟨⟨mul_nonneg hρ.1.le hr.1.le, h1.trans_lt hr.2⟩, h1⟩

/-- On a circle, the distance to a dilation is at most twice the norm of the circle. -/
private lemma lintegral_circle_sub_dilate_le (hf : DifferentiableOn ℂ f (ball 0 1)) (hp : 0 < p)
    {ρ r : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∫⁻ t : UnitAddCircle, ‖f (r * toCircle t) - f ((ρ * r : ℝ) * toCircle t)‖ₑ ^ p
        ∂haarAddCircle ≤
      2 ^ p * 2 * eLpNorm (fun t : UnitAddCircle ↦ f (r * toCircle t)) (ENNReal.ofReal p)
        haarAddCircle ^ p := by
  have hr' : r ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self hr
  have hρr := dilate_radius hρ hr
  set M : ℝ → ℝ≥0∞ := fun s ↦ eLpNorm (fun t : UnitAddCircle ↦ f (s * toCircle t))
    (ENNReal.ofReal p) haarAddCircle ^ p
  have hMs : ∀ s ∈ Ico (0 : ℝ) 1, M s = ∫⁻ t : UnitAddCircle, ‖f (s * toCircle t)‖ₑ ^ p
      ∂haarAddCircle := fun s hs ↦
    eLpNorm_rpow_eq_lintegral (continuous_circle hf hs).aestronglyMeasurable hp
  have hmono : M (ρ * r) ≤ M r := ENNReal.rpow_le_rpow
    (monotoneOn_eLpNorm_circle hf (by simpa using hp) hρr.1 hr' hρr.2) hp.le
  calc _ ≤ ∫⁻ t : UnitAddCircle, 2 ^ p * (‖f (r * toCircle t)‖ₑ ^ p
          + ‖f ((ρ * r : ℝ) * toCircle t)‖ₑ ^ p) ∂haarAddCircle :=
        lintegral_mono fun t ↦ enorm_sub_rpow_le _ _ hp.le
    _ = 2 ^ p * (M r + M (ρ * r)) := by
        rw [lintegral_const_mul' _ _ (by simp), hMs r hr', hMs _ hρr.1, lintegral_add_left]
        exact (continuous_circle hf hr').eNorm.measurable.pow_const p
    _ ≤ 2 ^ p * 2 * M r := by
        rw [mul_assoc, two_mul]
        gcongr

/-- On a circle, the dilations converge in the mean. -/
private lemma tendsto_lintegral_circle_sub_dilate (hf : DifferentiableOn ℂ f (ball 0 1))
    (hp : 0 < p) {ρ : ℕ → ℝ} (hρ : ∀ n, ρ n ∈ Ioo (0 : ℝ) 1) (hρ1 : Tendsto ρ atTop (𝓝 1))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n ↦ ∫⁻ t : UnitAddCircle,
      ‖f (r * toCircle t) - f ((ρ n * r : ℝ) * toCircle t)‖ₑ ^ p ∂haarAddCircle)
      atTop (𝓝 0) := by
  have hr' : r ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self hr
  have hρr := fun n ↦ dilate_radius (hρ n) hr
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    (hf.continuousOn.mono (closedBall_subset_ball hr.2))
  have hBz : ∀ s ∈ Ico (0 : ℝ) 1, s ≤ r → ∀ t : UnitAddCircle,
      ‖f (s * toCircle t)‖ₑ ≤ ENNReal.ofReal B := fun s hs hsr t ↦ by
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal (hB _ ?_)
    simpa [abs_of_nonneg hs.1] using hsr
  rw [← lintegral_zero (μ := (haarAddCircle : Measure UnitAddCircle))]
  refine tendsto_lintegral_of_dominated_convergence
    (fun _ ↦ 2 ^ p * (ENNReal.ofReal B ^ p + ENNReal.ofReal B ^ p))
    (fun n ↦ ?_) (fun n ↦ Eventually.of_forall fun t ↦ ?_)
    (by rw [lintegral_const, measure_univ, mul_one]
        finiteness) (Eventually.of_forall fun t ↦ ?_)
  · exact ((continuous_circle hf hr').sub
      (continuous_circle hf (hρr n).1)).eNorm.measurable.pow_const p
  · dsimp only
    refine (enorm_sub_rpow_le _ _ hp.le).trans ?_
    gcongr
    exacts [hBz r hr' le_rfl t, hBz _ (hρr n).1 (hρr n).2 t]
  · have h1 : Tendsto (fun n ↦ ((ρ n * r : ℝ) : ℂ) * toCircle t) atTop (𝓝 (r * toCircle t)) := by
      have := (Complex.continuous_ofReal.tendsto _).comp (hρ1.mul_const r)
      rw [one_mul] at this
      exact this.mul_const _
    have h2 := (hf.continuousOn.continuousAt
      (isOpen_ball.mem_nhds (mul_toCircle_mem_ball hr' t))).tendsto.comp h1
    have h3 := ((h2.const_sub (f (r * toCircle t))).eNorm).ennrpow_const p
    rwa [sub_self, eNorm_zero, ENNReal.zero_rpow_of_pos hp] at h3

/-- The dilations of a function of `A^p_α` converge to it in the norm. -/
private lemma tendsto_lintegral_sub_dilate (hα : 1 < α) (hp : 0 < p)
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hfin : ∫⁻ z, ‖f z‖ₑ ^ p ∂bergmanMeasure α ≠ ∞)
    {ρ : ℕ → ℝ} (hρ : ∀ n, ρ n ∈ Ioo (0 : ℝ) 1) (hρ1 : Tendsto ρ atTop (𝓝 1)) :
    Tendsto (fun n ↦ ∫⁻ z, ‖f z - f (ρ n * z)‖ₑ ^ p ∂bergmanMeasure α) atTop (𝓝 0) := by
  set F := (ball (0 : ℂ) 1).indicator f with hF
  have hFm : Measurable F := measurable_indicator_ball hf
  set w : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (2 * r * ((α - 1) * (1 - r ^ 2) ^ (α - 2)))
  have hw : Measurable w := by fun_prop
  set I : ℕ → ℝ → ℝ≥0∞ := fun n r ↦
    ∫⁻ t : UnitAddCircle, ‖F (r * toCircle t) - F (ρ n * (r * toCircle t))‖ₑ ^ p ∂haarAddCircle
  set M : ℝ → ℝ≥0∞ := fun r ↦ eLpNorm (fun t : UnitAddCircle ↦ f (r * toCircle t))
    (ENNReal.ofReal p) haarAddCircle ^ p with hM
  have hIm : ∀ n, Measurable (I n) := fun n ↦ by
    have : Measurable fun t : UnitAddCircle ↦ (toCircle t : ℂ) :=
      (continuous_subtypeVal.comp continuous_toCircle).measurable
    exact Measurable.lintegral_prod_right (by fun_prop)
  have hmem : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, (ρ n : ℂ) * z ∈ ball (0 : ℂ) 1 := fun n z hz ↦ by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ n).1.le]
    exact (mul_le_of_le_one_right (hρ n).1.le hz.le).trans_lt (hρ n).2
  have heq : ∀ n, ∫⁻ z, ‖f z - f (ρ n * z)‖ₑ ^ p ∂bergmanMeasure α =
      ∫⁻ r in Ioo (0 : ℝ) 1, w r * I n r := fun n ↦ by
    rw [← lintegral_bergmanMeasure_of_measurable (α := α)
      (F := fun z ↦ ‖F z - F (ρ n * z)‖ₑ ^ p) (by fun_prop)]
    refine lintegral_congr_ae ((ae_mem_ball_bergmanMeasure α).mono fun z hz ↦ ?_)
    simp only [hF, indicator_of_mem hz, indicator_of_mem (hmem n z hz)]
  have hI : ∀ n, ∀ r ∈ Ioo (0 : ℝ) 1, I n r = ∫⁻ t : UnitAddCircle,
      ‖f (r * toCircle t) - f ((ρ n * r : ℝ) * toCircle t)‖ₑ ^ p ∂haarAddCircle :=
    fun n r hr ↦ lintegral_congr fun t ↦ by
      have hshift : (ρ n : ℂ) * (r * toCircle t) = ((ρ n * r : ℝ) : ℂ) * toCircle t := by
        push_cast; ring
      simp only [hF, hshift, indicator_of_mem (mul_toCircle_mem_ball (Ioo_subset_Ico_self hr) t),
        indicator_of_mem (mul_toCircle_mem_ball (dilate_radius (hρ n) hr).1 t)]
  have hbound : ∀ n, ∀ r ∈ Ioo (0 : ℝ) 1, I n r ≤ 2 ^ p * 2 * M r := fun n r hr ↦
    (hI n r hr).trans_le (lintegral_circle_sub_dilate_le hf hp (hρ n) hr)
  have hlim : ∀ r ∈ Ioo (0 : ℝ) 1, Tendsto (fun n ↦ I n r) atTop (𝓝 0) := fun r hr ↦
    (tendsto_lintegral_circle_sub_dilate hf hp hρ hρ1 hr).congr fun n ↦ (hI n r hr).symm
  simp only [heq]
  rw [← lintegral_zero (μ := volume.restrict (Ioo (0 : ℝ) 1))]
  refine tendsto_lintegral_of_dominated_convergence (fun r ↦ 2 ^ p * 2 * (w r * M r))
    (fun n ↦ hw.mul (hIm n)) (fun n ↦ ?_) ?_ ?_
  · refine (ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ ?_
    dsimp only
    rw [mul_left_comm]
    gcongr
    exact hbound n r hr
  · rw [lintegral_const_mul' _ _ (by finiteness)]
    simp only [w, hM]
    rw [← lintegral_bergmanMeasure_eq hα hp hf]
    exact ENNReal.mul_ne_top (by finiteness) hfin
  · refine (ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ ?_
    simpa using ENNReal.Tendsto.const_mul (hlim r hr) (Or.inr ENNReal.ofReal_ne_top) (a := w r)

/-- A dilation of an analytic function is uniformly close to a polynomial in the disc. -/
private lemma exists_polynomial_dilate (hf : DifferentiableOn ℂ f (ball 0 1)) {ρ : ℝ}
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Polynomial ℂ, ∀ z ∈ ball (0 : ℂ) 1, ‖f (ρ * z) - q.eval z‖ ≤ ε := by
  set a : ℕ → ℂ := fun k ↦ taylorCoeff f k * (ρ : ℂ) ^ k with ha
  have hsum : Summable fun k ↦ ‖a k‖ := by
    refine (hasSum_taylorCoeff hf (z := (ρ : ℂ)) ?_).summable.norm
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hρ.1.le]
    exact hρ.2
  obtain ⟨N, hN⟩ := ((tendsto_sum_nat_add fun k ↦ ‖a k‖).eventually_lt_const hε).exists
  refine ⟨∑ k ∈ Finset.range N, Polynomial.monomial k (a k), fun z hz ↦ ?_⟩
  rw [mem_ball_zero_iff] at hz
  have hz' : (ρ : ℂ) * z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.1.le]
    exact (mul_le_of_le_one_right hρ.1.le hz.le).trans_lt hρ.2
  have h1 : HasSum (fun k ↦ a k * z ^ k) (f (ρ * z)) := by
    refine (hasSum_taylorCoeff hf hz').congr_fun fun k ↦ ?_
    rw [ha, mul_pow, mul_assoc]
  have hle : ∀ k, ‖a k * z ^ k‖ ≤ ‖a k‖ := fun k ↦ by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz.le)
  have h2 := (hasSum_nat_add_iff' N).2 h1
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  rw [← h2.tsum_eq]
  exact (tsum_of_norm_bounded ((summable_nat_add_iff N).2 hsum).hasSum
    fun k ↦ hle (k + N)).trans hN.le

/-- The polynomials are dense in the Bergman space. -/
theorem exists_polynomial_bergmanNorm_sub_lt (hα : 1 < α) (hp : 0 < p)
    (hf : MemBergman (ENNReal.ofReal p) α f) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ q : Polynomial ℂ, bergmanNorm (ENNReal.ofReal p) α (fun z ↦ f z - q.eval z) < ε := by
  have hfd := hf.differentiableOn
  set μ := bergmanMeasure α with hμ
  have := isProbabilityMeasure_bergmanMeasure hα
  rw [← hμ] at this
  set P := ENNReal.ofReal p
  have hnorm : ∀ g : ℂ → ℂ, bergmanNorm P α g = eLpNorm g P μ := fun g ↦ by
    rw [bergmanNorm, ite_eq_right hα.ne']
  set ρ : ℕ → ℝ := fun n ↦ 1 - 1 / (n + 2)
  have hρ : ∀ n, ρ n ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
    have h1 : (1 : ℝ) / (n + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith [n.cast_nonneg (α := ℝ)]
    have h2 : (0 : ℝ) < 1 / (n + 2) := by positivity
    exact ⟨by simp only [ρ]; linarith, by simp only [ρ]; linarith⟩
  have hρ1 : Tendsto ρ atTop (𝓝 1) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    have h' := h.const_sub 1
    rw [sub_zero] at h'
    refine h'.congr fun n ↦ ?_
    simp only [ρ, Function.comp_apply]
    push_cast
    ring
  have hm : ∀ n, AEStronglyMeasurable (fun z ↦ f (ρ n * z)) μ := fun n ↦
    aestronglyMeasurable_bergmanMeasure α (differentiableOn_dilate hfd (hρ n))
  have hmf : AEStronglyMeasurable f μ := aestronglyMeasurable_bergmanMeasure α hfd
  have hfin : ∫⁻ z, ‖f z‖ₑ ^ p ∂μ ≠ ∞ := by
    rw [← eLpNorm_rpow_eq_lintegral hmf hp, ← hnorm]
    exact ENNReal.rpow_ne_top_of_nonneg hp.le hf.bergmanNorm_lt_top.ne
  have h1 : Tendsto (fun n ↦ eLpNorm (fun z ↦ f z - f (ρ n * z)) P μ) atTop (𝓝 0) := by
    have h := (tendsto_lintegral_sub_dilate hα hp hfd hfin hρ hρ1).ennrpow_const (1 / p)
    rw [ENNReal.zero_rpow_of_pos (one_div_pos.2 hp)] at h
    refine h.congr fun n ↦ ?_
    rw [← hμ, ← eLpNorm_rpow_eq_lintegral (hmf.fun_sub (hm n)) hp, one_div,
      ENNReal.rpow_rpow_inv hp.ne']
  choose q hq using fun n : ℕ ↦ exists_polynomial_dilate hfd (hρ n)
    (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  have hqm : ∀ n, AEStronglyMeasurable (fun z ↦ (q n).eval z) μ := fun n ↦
    aestronglyMeasurable_bergmanMeasure α (q n).differentiable.differentiableOn
  have h2 : Tendsto (fun n ↦ eLpNorm (fun z ↦ f (ρ n * z) - (q n).eval z) P μ) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [ENNReal.ofReal_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
      fun n ↦ ?_
    refine (eLpNorm_le_of_ae_bound ((hm n).fun_sub (hqm n))
      ((ae_mem_ball_bergmanMeasure α).mono (hq n))).trans_eq ?_
    rw [measure_univ, ENNReal.one_rpow, one_mul]
  have h3 : Tendsto (fun n ↦ eLpNorm (fun z ↦ f z - (q n).eval z) P μ) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (h1.add h2) (Or.inr (ENNReal.LpAddConst_lt_top P).ne)
    rw [add_zero, mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
      fun n ↦ ?_
    refine le_of_eq_of_le (congrArg (fun g ↦ eLpNorm g P μ) ?_) (eLpNorm_add_le' P)
    ext z
    simp
  obtain ⟨n, hn⟩ := (h3.eventually_lt_const hε).exists
  exact ⟨q n, (hnorm _).trans_lt hn⟩

/-- Point evaluations are bounded on the Bergman spaces, uniformly on compact sets. -/
private lemma exists_enorm_le_mul_eLpNorm (hα : 1 < α) (hp : 0 < p) {R : ℝ} (hR : R < 1)
    (hR0 : 0 ≤ R) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) →
      ∀ z ∈ closedBall (0 : ℂ) R,
        ‖g z‖ₑ ≤ C * eLpNorm g (ENNReal.ofReal p) (bergmanMeasure α) := by
  set δ := (1 - R) / 2 with hδdef
  have hδ : 0 < δ := by linarith
  have hb : (0 : ℝ) < 1 - (R + δ) ^ 2 := by
    have h1 : R + δ < 1 := by linarith
    have h2 : 0 ≤ R + δ := by linarith
    nlinarith [h1, h2]
  set m : ℝ≥0∞ := ENNReal.ofReal (1 / π) * ENNReal.ofReal ((α - 1) * (1 - (R + δ) ^ 2) ^ α)
    with hmdef
  have hm0 : m ≠ 0 := by
    have : 0 < α - 1 := by linarith
    have h2 : 0 < (α - 1) * (1 - (R + δ) ^ 2) ^ α := mul_pos this (Real.rpow_pos_of_pos hb α)
    exact mul_ne_zero (by simp [Real.pi_pos]) (by simpa using h2)
  have hmt : m ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  set c : ℝ≥0∞ := ENNReal.ofReal (π * δ ^ 2) * m with hcdef
  have hc0 : c ≠ 0 := mul_ne_zero (by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    positivity) hm0
  have hct : c ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmt
  refine ⟨c⁻¹ ^ (1 / p), ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.2 hp.le)
    (ENNReal.inv_ne_top.2 hc0), fun g hg z hz ↦ ?_⟩
  rw [mem_closedBall_zero_iff] at hz
  have hnorm : ∀ w ∈ ball z δ, ‖w‖ < R + δ := fun w hw ↦ by
    rw [mem_ball_iff_norm] at hw
    linarith [norm_le_norm_add_norm_sub' w z]
  have hsub : ball z δ ⊆ ball (0 : ℂ) 1 := fun w hw ↦ by
    rw [mem_ball_zero_iff]
    linarith [hnorm w hw]
  set d : ℂ → ℝ≥0∞ := (fun w ↦ ENNReal.ofReal (1 / (1 - ‖w‖ ^ 2) ^ 2 / π)) *
    fun w ↦ ENNReal.ofReal ((α - 1) * (1 - ‖w‖ ^ 2) ^ α) with hd
  have hμ : bergmanMeasure α = (volume.restrict (ball (0 : ℂ) 1)).withDensity d := by
    rw [bergmanMeasure, mobiusMeasure, hd, withDensity_mul _ (by fun_prop) (by fun_prop)]
  have hmeas : m • volume.restrict (ball z δ) ≤ bergmanMeasure α := by
    have h1 : (volume.restrict (ball z δ)).withDensity d ≤ bergmanMeasure α := by
      have h2 : (volume.restrict (ball z δ)).withDensity d =
          (bergmanMeasure α).restrict (ball z δ) := by
        rw [hμ, restrict_withDensity measurableSet_ball,
          Measure.restrict_restrict measurableSet_ball, inter_eq_left.2 hsub]
      exact h2.trans_le Measure.restrict_le_self
    rw [← withDensity_const]
    refine le_trans (withDensity_mono ?_) h1
    refine (ae_restrict_mem measurableSet_ball).mono fun w hw ↦ ?_
    have h1 : ‖w‖ < R + δ := hnorm w hw
    have h2 : (0 : ℝ) < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have h3 : 1 - (R + δ) ^ 2 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have h4 : (1 - ‖w‖ ^ 2) ^ 2 ≤ 1 := by
      have : 1 - ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
      exact pow_le_one₀ h2.le this
    have : 0 ≤ α - 1 := by linarith
    simp only [hmdef, hd, Pi.mul_apply]
    gcongr
    exact (one_le_div (pow_pos h2 2)).2 h4
  have h1 := AnalysisToolkit.ofReal_pi_mul_sq_mul_norm_rpow_le_setLIntegral_ball (a := z) hδ
    (hg.mono hsub) hp.le
  have h2 : ∫⁻ w in ball z δ, ENNReal.ofReal (‖g w‖ ^ p) = ∫⁻ w in ball z δ, ‖g w‖ₑ ^ p :=
    lintegral_congr fun w ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  have h3 : c * ‖g z‖ₑ ^ p ≤
      eLpNorm g (ENNReal.ofReal p) (bergmanMeasure α) ^ p := by
    rw [eLpNorm_rpow_eq_lintegral (aestronglyMeasurable_bergmanMeasure α hg) hp]
    refine le_trans ?_ (lintegral_mono' hmeas le_rfl)
    rw [lintegral_smul_measure, smul_eq_mul, ← h2, hcdef, mul_comm _ m, mul_assoc]
    gcongr
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,
      ← ENNReal.ofReal_mul (by positivity)]
    exact h1
  have h4 := ENNReal.rpow_le_rpow ((ENNReal.mul_le_iff_le_inv hc0 hct).1 h3)
    (one_div_nonneg.2 hp.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hp.le), one_div, ENNReal.rpow_rpow_inv
    hp.ne', ENNReal.rpow_rpow_inv hp.ne'] at h4
  simpa only [one_div] using h4

/-- A sequence of analytic functions which is Cauchy in the Bergman norm converges at every point,
and the limit is analytic. -/
private lemma exists_differentiableOn_tendsto (hα : 1 < α) (hp : 0 < p) {F : ℕ → ℂ → ℂ}
    (hF : ∀ n, DifferentiableOn ℂ (F n) (ball 0 1))
    (hc : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      eLpNorm (fun z ↦ F m z - F n z) (ENNReal.ofReal p) (bergmanMeasure α) < ε) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n ↦ F n z) atTop (𝓝 (f z)) := by
  have huc : ∀ R : ℝ, 0 ≤ R → R < 1 → UniformCauchySeqOn F atTop (closedBall 0 R) := by
    intro R hR0 hR
    obtain ⟨C, hC, hle⟩ := exists_enorm_le_mul_eLpNorm hα hp hR hR0
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨d, hd0, hd⟩ : ∃ d : ℝ≥0∞, 0 < d ∧ C * d < ENNReal.ofReal ε := by
      refine ⟨ENNReal.ofReal ε / (C + 1), ENNReal.div_pos (by simpa using hε) (by finiteness), ?_⟩
      rw [mul_comm]
      refine ENNReal.mul_lt_of_lt_div (ENNReal.div_lt_div_left ?_ ENNReal.ofReal_ne_top ?_)
      · simpa using hε
      · exact ENNReal.lt_add_right hC one_ne_zero
    obtain ⟨N, hN⟩ := hc d hd0
    refine ⟨N, fun m hm n hn z hz ↦ ?_⟩
    have h := (hle _ ((hF m).sub (hF n)) z hz).trans_lt
      ((mul_le_mul_right (hN m hm n hn).le C).trans_lt hd)
    rwa [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hε, Pi.sub_apply, ← dist_eq_norm] at h
  set f : ℂ → ℂ := fun z ↦ limUnder atTop fun n ↦ F n z
  have hlim : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n ↦ F n z) atTop (𝓝 (f z)) := fun z hz ↦ by
    rw [mem_ball_zero_iff] at hz
    exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
      ((huc ‖z‖ (norm_nonneg z) hz).cauchySeq (mem_closedBall_zero_iff.2 le_rfl)))
  refine ⟨f, ?_, hlim⟩
  refine TendstoLocallyUniformlyOn.differentiableOn (F := F) (φ := atTop) ?_
    (Eventually.of_forall hF) isOpen_ball
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
  intro K hK hKc
  obtain ⟨R, hR, hKR⟩ := exists_lt_subset_ball hKc.isClosed hK
  have hR' : max R 0 < 1 := max_lt hR one_pos
  have hsub : K ⊆ closedBall (0 : ℂ) (max R 0) :=
    hKR.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall (le_max_left _ _)))
  refine ((huc _ (le_max_right _ _) hR').tendstoUniformlyOn_of_tendsto fun z hz ↦ ?_).mono hsub
  exact hlim z (closedBall_subset_ball hR' hz)

/-- The Bergman space is complete. With `exists_polynomial_bergmanNorm_sub_lt`: it is the closure of
the polynomials, which is its definition in the paper. -/
theorem exists_tendsto_bergmanNorm_sub (hα : 1 < α) (hp : 0 < p) {F : ℕ → ℂ → ℂ}
    (hF : ∀ n, MemBergman (ENNReal.ofReal p) α (F n))
    (hc : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      bergmanNorm (ENNReal.ofReal p) α (fun z ↦ F m z - F n z) < ε) :
    ∃ f : ℂ → ℂ, MemBergman (ENNReal.ofReal p) α f ∧
      Tendsto (fun n ↦ bergmanNorm (ENNReal.ofReal p) α (fun z ↦ F n z - f z)) atTop (𝓝 0) := by
  set μ := bergmanMeasure α
  set P := ENNReal.ofReal p
  have hnorm : ∀ g : ℂ → ℂ, bergmanNorm P α g = eLpNorm g P μ := fun g ↦ by
    rw [bergmanNorm, ite_eq_right hα.ne']
  simp only [hnorm] at hc ⊢
  have hFd := fun n ↦ (hF n).differentiableOn
  obtain ⟨f, hfd, hlim⟩ := exists_differentiableOn_tendsto hα hp hFd hc
  have hm : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) → AEStronglyMeasurable g μ :=
    fun g hg ↦ aestronglyMeasurable_bergmanMeasure α hg
  have hfatou : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ n ≥ N, eLpNorm (fun z ↦ F n z - f z) P μ ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hc ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (f := fun m z ↦ F n z - F m z)
      (fun m ↦ hm _ ((hFd n).sub (hFd m))) _ (hm _ ((hFd n).sub hfd))
      ((ae_mem_ball_bergmanMeasure α).mono fun z hz ↦ (hlim z hz).const_sub _)).trans
      (liminf_le_of_frequently_le' (Eventually.frequently ?_))
    exact (eventually_ge_atTop N).mono fun m hm ↦ (hN n hn m hm).le
  refine ⟨f, ⟨hfd, ?_⟩, ENNReal.tendsto_atTop_zero.2 hfatou⟩
  obtain ⟨N, hN⟩ := hfatou 1 one_pos
  have hFN : eLpNorm (F N) P μ < ∞ := (hnorm _).symm.trans_lt (hF N).bergmanNorm_lt_top
  rw [hnorm]
  have heq : f = F N + fun z ↦ -(F N z - f z) := by
    ext z
    simp
  calc eLpNorm f P μ = eLpNorm (F N + fun z ↦ -(F N z - f z)) P μ := by rw [← heq]
    _ ≤ ENNReal.LpAddConst P * (eLpNorm (F N) P μ + eLpNorm (fun z ↦ -(F N z - f z)) P μ) :=
        eLpNorm_add_le' P
    _ < ∞ := by
        refine ENNReal.mul_lt_top (ENNReal.LpAddConst_lt_top P) (ENNReal.add_lt_top.2 ⟨hFN, ?_⟩)
        rw [show (fun z ↦ -(F N z - f z)) = -(fun z ↦ F N z - f z) from rfl, eLpNorm_neg]
        exact (hN N le_rfl).trans_lt ENNReal.one_lt_top

/-- A Bergman norm is monotone in the modulus of the function. -/
theorem bergmanNorm_mono_norm (hα : 1 ≤ α) {P : ℝ≥0∞} {u g : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (ball 0 1)) (h : ∀ z ∈ ball (0 : ℂ) 1, ‖u z‖ ≤ ‖g z‖) :
    bergmanNorm P α u ≤ bergmanNorm P α g := by
  rcases hα.eq_or_lt with rfl | hα'
  · simp only [bergmanNorm, ite_eq_left]
    refine iSup₂_mono fun r hr ↦ ?_
    have hr' : r ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self hr
    exact eLpNorm_mono_ae (continuous_circle hu hr').aestronglyMeasurable
      (Eventually.of_forall fun t ↦ h _ (mul_toCircle_mem_ball hr' t))
  simp only [bergmanNorm, ite_eq_right hα'.ne']
  exact eLpNorm_mono_ae (aestronglyMeasurable_bergmanMeasure α hu)
    ((ae_mem_ball_bergmanMeasure α).mono h)

/-- **Changing the exponent by a power**: if `|G| = |g|^{P'/P}`, then
`‖G‖_{A^{Pq}_α} = ‖g‖_{A^{P'q}_α}^{P'/P}`. -/
theorem bergmanNorm_eq_rpow_of_norm_eq (hα : 1 ≤ α) {P P' q : ℝ} (hP : 0 < P) (hP' : 0 < P')
    (hq : 0 < q) {g G : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g (closedBall 0 1))
    (hG : AnalyticOnNhd ℂ G (closedBall 0 1))
    (h : ∀ z ∈ closedBall (0 : ℂ) 1, ‖G z‖ = ‖g z‖ ^ (P' / P)) :
    bergmanNorm (ENNReal.ofReal (P * q)) α G =
      bergmanNorm (ENNReal.ofReal (P' * q)) α g ^ (P' / P) := by
  have key : ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) (u : X → ℂ),
      (∀ᵐ x ∂μ, u x ∈ closedBall (0 : ℂ) 1) → AEStronglyMeasurable (fun x ↦ g (u x)) μ →
      AEStronglyMeasurable (fun x ↦ G (u x)) μ →
      eLpNorm (fun x ↦ G (u x)) (ENNReal.ofReal (P * q)) μ =
        eLpNorm (fun x ↦ g (u x)) (ENNReal.ofReal (P' * q)) μ ^ (P' / P) := by
    intro X _ μ u hu hgm hGm
    have hpos : 0 < P' / P := div_pos hP' hP
    have he : ENNReal.ofReal (P * q) * ENNReal.ofReal (P' / P) = ENNReal.ofReal (P' * q) := by
      rw [← ENNReal.ofReal_mul (mul_pos hP hq).le]
      congr 1
      field_simp
    rw [← he, ← eLpNorm_norm_rpow _ hgm hpos]
    refine eLpNorm_congr_norm_ae hGm
      (hgm.norm.aemeasurable.pow_const _).aestronglyMeasurable (hu.mono fun x hx ↦ ?_)
    rw [h _ hx, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  rcases hα.eq_or_lt with rfl | hα'
  · have hmem (t : UnitAddCircle) : (toCircle t : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
    have hc : ∀ v : ℂ → ℂ, AnalyticOnNhd ℂ v (closedBall 0 1) →
        AEStronglyMeasurable (fun t : UnitAddCircle ↦ v (toCircle t)) haarAddCircle :=
      fun v hv ↦ (hv.continuousOn.comp_continuous
        (continuous_subtypeVal.comp continuous_toCircle) hmem).aestronglyMeasurable
    simp only [bergmanNorm, ite_eq_left]
    rw [hardyNorm_eq_eLpNorm_of_analyticOnNhd hG (by simpa using mul_pos hP hq),
      hardyNorm_eq_eLpNorm_of_analyticOnNhd hg (by simpa using mul_pos hP' hq)]
    exact key _ _ (Eventually.of_forall hmem) (hc g hg) (hc G hG)
  simp only [bergmanNorm, ite_eq_right hα'.ne']
  refine key _ id ((ae_mem_ball_bergmanMeasure α).mono fun z hz ↦ ball_subset_closedBall hz)
    (aestronglyMeasurable_bergmanMeasure α (hg.differentiableOn.mono ball_subset_closedBall))
    (aestronglyMeasurable_bergmanMeasure α (hG.differentiableOn.mono ball_subset_closedBall))

end ContractiveHardy
