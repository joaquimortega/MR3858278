/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ContractiveHardy.Defs
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Circles in the unit disc

The points `r e(t)` of the circle of radius `r`, with `t` in `UnitAddCircle`, the restriction of a
function to these circles, and the dilations `z ↦ f(ρz)`.
-/

open MeasureTheory Metric Set AddCircle
open scoped ENNReal

public section

namespace ContractiveHardy

variable {X : Type*} [TopologicalSpace X] {r : ℝ}

/-- The point `r e(t)` has modulus `r`. -/
theorem norm_mul_toCircle (hr : 0 ≤ r) (t : UnitAddCircle) : ‖(r : ℂ) * toCircle t‖ = r := by
  simp [abs_of_nonneg hr]

/-- The circle of radius `r < 1` lies in the unit disc. -/
theorem mul_toCircle_mem_ball (hr : r ∈ Ico (0 : ℝ) 1) (t : UnitAddCircle) :
    (r : ℂ) * toCircle t ∈ ball (0 : ℂ) 1 := by
  simpa [abs_of_nonneg hr.1] using hr.2

/-- The parametrization `t ↦ e(t)` of the unit circle is continuous. -/
theorem continuous_toCircle_coe : Continuous fun t : UnitAddCircle ↦ (toCircle t : ℂ) :=
  continuous_subtypeVal.comp continuous_toCircle

/-- The parametrization `t ↦ r e(t)` of a circle is continuous. -/
theorem continuous_mul_toCircle (r : ℝ) :
    Continuous fun t : UnitAddCircle ↦ (r : ℂ) * toCircle t :=
  continuous_const.mul continuous_toCircle_coe

/-- A function continuous in the unit disc is continuous along the circles of radius `r < 1`. -/
theorem continuous_comp_mul_toCircle {f : ℂ → X} (hf : ContinuousOn f (ball 0 1))
    (hr : r ∈ Ico (0 : ℝ) 1) : Continuous fun t : UnitAddCircle ↦ f (r * toCircle t) :=
  hf.comp_continuous (continuous_mul_toCircle r) (mul_toCircle_mem_ball hr)

/-- A function continuous on the closed unit disc is continuous along the unit circle. -/
theorem continuous_comp_toCircle {f : ℂ → X} (hf : ContinuousOn f (closedBall 0 1)) :
    Continuous fun t : UnitAddCircle ↦ f (toCircle t) :=
  hf.comp_continuous continuous_toCircle_coe fun t ↦ by simp

/-- Circle averages centred at `0` as integrals for the Haar measure. -/
theorem circleAverage_eq_integral_toCircle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℂ → E) (r : ℝ) :
    Real.circleAverage h 0 r = ∫ t : UnitAddCircle, h (r * toCircle t) ∂haarAddCircle := by
  simpa only [add_zero] using (integral_haarAddCircle_comp_toCircle (T := 1) h 0 r).symm

/-- The denominators `1 - wz` do not vanish for `|w| < 1` and `|z| ≤ 1`. -/
theorem one_sub_mul_ne_zero {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) : 1 - w * z ≠ 0 := by
  refine (isUnit_one_sub_of_norm_lt_one ?_).ne_zero
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg w) hz).trans_lt hw

/-- The dilation `z ↦ ρz` with `0 ≤ ρ ≤ 1` maps the unit disc into itself. -/
theorem mul_mem_ball {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (ρ : ℂ) * z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff] at hz ⊢
  rw [norm_mul, Complex.norm_of_nonneg hρ.1]
  exact (mul_le_of_le_one_left (norm_nonneg z) hρ.2).trans_lt hz

/-- For `ρ < 1` the dilation `z ↦ ρ z` maps the closed unit disc into the open one. -/
theorem mul_mem_ball_of_mem_closedBall {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) : (ρ : ℂ) * z ∈ ball (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff] at hz
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hρ.1]
  exact (mul_le_of_le_one_right hρ.1 hz).trans_lt hρ.2

/-- For `ρ < 1` the dilation `z ↦ f(ρz)` of a function continuous in the unit disc is continuous on
the closed disc. -/
theorem continuousOn_dilate {f : ℂ → X} (hf : ContinuousOn f (ball 0 1)) {ρ : ℝ}
    (hρ : ρ ∈ Ico (0 : ℝ) 1) : ContinuousOn (fun z : ℂ ↦ f (ρ * z)) (closedBall 0 1) :=
  hf.comp (by fun_prop) fun _ hz ↦ mul_mem_ball_of_mem_closedBall hρ hz

/-- For `ρ < 1` the dilation `z ↦ f(ρz)` of a function analytic in the unit disc is analytic on the
closed disc. -/
theorem analyticOnNhd_dilate {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) {ρ : ℝ}
    (hρ : ρ ∈ Ico (0 : ℝ) 1) : AnalyticOnNhd ℂ (fun z : ℂ ↦ f (ρ * z)) (closedBall 0 1) :=
  fun _ hz ↦ AnalyticAt.comp (g := f) (f := fun z : ℂ ↦ (ρ : ℂ) * z)
    (hf.analyticOnNhd isOpen_ball _ (mul_mem_ball_of_mem_closedBall hρ hz))
    (analyticAt_const.mul analyticAt_id)

/-- The mean value property on the circle of radius `ρ < 1`. -/
theorem integral_comp_mul_toCircle {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) {ρ : ℝ}
    (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    ∫ t : UnitAddCircle, f (ρ * toCircle t) ∂haarAddCircle = f 0 := by
  have hd : DiffContOnCl ℂ (fun z : ℂ ↦ f (ρ * z)) (ball 0 |(1 : ℝ)|) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [abs_one]
    exact hf.comp (differentiableOn_id.const_mul _) fun z hz ↦
      mul_mem_ball_of_mem_closedBall hρ (closure_ball_subset_closedBall hz)
  simpa using integral_haarAddCircle_comp_toCircle_eq_apply (T := 1) hd

/-- The dilations of a function analytic in the unit disc are analytic there. -/
theorem differentiableOn_dilate {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) {ρ : ℝ}
    (hρ : ρ ∈ Icc (0 : ℝ) 1) : DifferentiableOn ℂ (fun z ↦ f (ρ * z)) (ball 0 1) :=
  hf.comp (differentiableOn_id.const_mul _) fun _ hz ↦ mul_mem_ball hρ hz

/-- The `p`-th power of the `L^p` norm as an integral, for a real exponent `p > 0`. -/
theorem eLpNorm_ofReal_rpow_eq_lintegral {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {f : α → E} (hf : AEStronglyMeasurable f μ) {p : ℝ} (hp : 0 < p) :
    eLpNorm f (ENNReal.ofReal p) μ ^ p = ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  rw [TauCeti.lintegral_rpow_eq_eLpNorm_ofReal_rpow hf.eNorm hp, eLpNorm_eNorm f hf]

/-- The integral of `|f|^p` over a circle of radius `r < 1` as a power of a norm. -/
theorem eLpNorm_circle_rpow_eq_lintegral {f : ℂ → ℂ} (hf : ContinuousOn f (ball 0 1))
    (hr : r ∈ Ico (0 : ℝ) 1) {p : ℝ} (hp : 0 < p) :
    eLpNorm (fun t : UnitAddCircle ↦ f (r * toCircle t)) (ENNReal.ofReal p) haarAddCircle ^ p =
      ∫⁻ t : UnitAddCircle, ‖f (r * toCircle t)‖ₑ ^ p ∂haarAddCircle :=
  eLpNorm_ofReal_rpow_eq_lintegral (continuous_comp_mul_toCircle hf hr).aestronglyMeasurable hp

end ContractiveHardy
