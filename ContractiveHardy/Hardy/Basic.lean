/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ContractiveHardy.Coefficients

/-!
# Hardy norms
-/

open MeasureTheory Metric Set Filter Topology AddCircle
open scoped ENNReal NNReal Real

public section

namespace ContractiveHardy

variable {f : ℂ → ℂ} {p : ℝ≥0∞}

/-- The norm of the paper: `‖f‖_{H^p} = sup_{0<r<1} (∫₀^{2π} |f(re^{iθ})|^p dθ / 2π)^{1/p}`. -/
theorem hardyNorm_ofReal_eq_iSup (hf : DifferentiableOn ℂ f (ball 0 1)) {p : ℝ} (hp : 0 < p) :
    hardyNorm (ENNReal.ofReal p) f = ⨆ r ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (((∫ θ in (0 : ℝ)..2 * π, ‖f (r * Complex.exp (θ * Complex.I))‖ ^ p) / (2 * π))
        ^ (1 / p)) := by
  sorry

/-- The `L^p` norm on a circle in terms of circle averages. -/
theorem eLpNorm_circle_eq {p : ℝ} (hp : 0 < p) {r : ℝ} (hf : ContinuousOn f (sphere 0 |r|)) :
    eLpNorm (fun t : UnitAddCircle ↦ f (r * toCircle t)) (ENNReal.ofReal p) haarAddCircle =
      ENNReal.ofReal (Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r) ^ (1 / p) := by
  sorry

/-- The `L^p` norms on the circles increase with the radius. -/
theorem monotoneOn_eLpNorm_circle (hf : DifferentiableOn ℂ f (ball 0 1)) (hp : p ≠ 0) :
    MonotoneOn (fun r : ℝ ↦ eLpNorm (fun t : UnitAddCircle ↦ f (r * toCircle t)) p haarAddCircle)
      (Ico 0 1) := by
  sorry

/-- The supremum in the Hardy norm is a limit. -/
theorem tendsto_eLpNorm_circle (hf : DifferentiableOn ℂ f (ball 0 1)) (hp : p ≠ 0) :
    Tendsto (fun r : ℝ ↦ eLpNorm (fun t : UnitAddCircle ↦ f (r * toCircle t)) p haarAddCircle)
      (𝓝[<] 1) (𝓝 (hardyNorm p f)) := by
  sorry

/-- The Hardy norm of a function analytic in a larger disc is its norm on the circle. -/
theorem hardyNorm_eq_eLpNorm {R : ℝ} (hR : 1 < R) (hf : DifferentiableOn ℂ f (ball 0 R))
    (hp : p ≠ 0) :
    hardyNorm p f = eLpNorm (fun t : UnitAddCircle ↦ f (toCircle t)) p haarAddCircle := by
  sorry

/-- The same for a function analytic in a neighbourhood of the closed disc. -/
theorem hardyNorm_eq_eLpNorm_of_analyticOnNhd (hf : AnalyticOnNhd ℂ f (closedBall 0 1))
    (hp : p ≠ 0) :
    hardyNorm p f = eLpNorm (fun t : UnitAddCircle ↦ f (toCircle t)) p haarAddCircle := by
  sorry

/-- The Hardy norm of a dilation. -/
theorem hardyNorm_dilate (hf : DifferentiableOn ℂ f (ball 0 1)) (hp : p ≠ 0) {ρ : ℝ}
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) : hardyNorm p (fun z ↦ f (ρ * z)) =
      eLpNorm (fun t : UnitAddCircle ↦ f (ρ * toCircle t)) p haarAddCircle := by
  sorry

/-- The Hardy norms increase with the exponent. -/
theorem hardyNorm_mono_exponent {q : ℝ≥0∞} (hpq : p ≤ q) (f : ℂ → ℂ) :
    hardyNorm p f ≤ hardyNorm q f := by
  sorry

/-- The Hardy norm vanishes only for the zero function. -/
theorem hardyNorm_eq_zero_iff (hf : DifferentiableOn ℂ f (ball 0 1)) (hp : p ≠ 0) :
    hardyNorm p f = 0 ↔ EqOn f 0 (ball 0 1) := by
  sorry

/-- `‖f‖_{H²}² = ∑ |a_n|²`; this is the case `p = 2` of (3), where `c_1(n) = 1`. -/
theorem coeffNorm_one_eq_hardyNorm (hf : DifferentiableOn ℂ f (ball 0 1)) :
    coeffNorm 1 f = hardyNorm 2 f := by
  sorry

/-- The point evaluations of `H²`: `|f(z)|² (1 - |z|²) ≤ ‖f‖²`. -/
theorem norm_sq_mul_le (hf : MemHardy 2 f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ^ 2 * (1 - ‖z‖ ^ 2) ≤ (hardyNorm 2 f).toReal ^ 2 := by
  sorry

end ContractiveHardy
