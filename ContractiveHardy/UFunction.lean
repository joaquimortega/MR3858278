/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ContractiveHardy.WeakType.Main

/-!
# The function `U_f` and Question 1
-/

open MeasureTheory Metric Set Filter Topology AddCircle
open scoped ENNReal NNReal Real

public section

namespace ContractiveHardy

variable {f : ℂ → ℂ} {α β : ℝ}

/-- `U_f(α) = ‖f‖_{A^{2α}_α}^{2α}`, the definition (11). -/
theorem ofReal_uFun (hα : 1 < α) (hf : MemHardy 2 f) :
    ENNReal.ofReal (uFun f α) = bergmanNorm (ENNReal.ofReal (2 * α)) α f ^ (2 * α) := by
  sorry

/-- For complex `γ` with `re γ > 1`, the integral of `|f|^{2γ} (γ - 1) (1 - |z|²)^γ` is analytic,
and
so its real part `U_f(γ)` is harmonic. -/
theorem differentiableOn_uFun_complex (hf : MemHardy 2 f) :
    DifferentiableOn ℂ (fun γ : ℂ ↦ ∫ z, ((‖f z‖ ^ 2 : ℝ) : ℂ) ^ γ *
      ((γ - 1) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ γ) ∂mobiusMeasure) {γ | 1 < γ.re} := by
  sorry

/-- The derivative of `U_f`. -/
theorem hasDerivAt_uFun (hα : 1 < α) (hf : MemHardy 2 f) :
    HasDerivAt (uFun f) (∫ z, ‖f z‖ ^ (2 * α) * (1 - ‖z‖ ^ 2) ^ α ∂mobiusMeasure -
      (α - 1) * ∫ z, ‖f z‖ ^ (2 * α) * (1 - ‖z‖ ^ 2) ^ α *
        Real.log (1 / (‖f z‖ ^ 2 * (1 - ‖z‖ ^ 2))) ∂mobiusMeasure) α := by
  sorry

/-- `U_f(α + β) ≤ U_f(α) U_f(β)`, for `α, β > 1`. -/
theorem uFun_add_le (hα : 1 < α) (hβ : 1 < β) (hf : MemHardy 2 f)
    (h0 : ∀ z ∈ ball (0 : ℂ) 1, f z ≠ 0) : uFun f (α + β) ≤ uFun f α * uFun f β := by
  sorry

/-- `U_f(α + 1) ≤ U_f(α)` if `‖f‖₂ = 1`: the previous inequality for `β = 1`, `U_f(1) = 1`.
(For `α = β = 1`, `U_f(2) ≤ 1` is `theorem1` with `k = 2`.) -/
theorem uFun_add_one_le (hα : 1 < α) (hf : MemHardy 2 f) (hf1 : hardyNorm 2 f = 1)
    (h0 : ∀ z ∈ ball (0 : ℂ) 1, f z ≠ 0) : uFun f (α + 1) ≤ uFun f α := by
  sorry

/-- `U_f(1) = 1`, as a limit. -/
theorem tendsto_uFun_one (hf : MemHardy 2 f) (hf1 : hardyNorm 2 f = 1) :
    Tendsto (uFun f) (𝓝[>] 1) (𝓝 1) := by
  sorry

/-- `U_f' ≤ 0` somewhere in every interval of length `1`. -/
theorem exists_deriv_uFun_nonpos (hα : 1 ≤ α) (hf : MemHardy 2 f) (hf1 : hardyNorm 2 f = 1)
    (h0 : ∀ z ∈ ball (0 : ℂ) 1, f z ≠ 0) : ∃ a ∈ Ioo α (α + 1), deriv (uFun f) a ≤ 0 := by
  sorry

/-- If `f` is a normalized reproducing kernel, then `U_f = 1`. -/
theorem uFun_kernel (hα : 1 < α) {w c : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (hc : ‖c‖ ^ 2 = 1 - ‖w‖ ^ 2) : uFun (fun z ↦ c / (1 - w * z)) α = 1 := by
  sorry

/-- If `f` is not a reproducing kernel, then `|f(z)|² (1 - |z|²) < ‖f‖²` for every `z`. -/
theorem norm_sq_mul_lt (hf : MemHardy 2 f)
    (hk : ¬ ∃ w ∈ ball (0 : ℂ) 1, ∃ c : ℂ, EqOn f (fun z ↦ c / (1 - w * z)) (ball 0 1)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : ‖f z‖ ^ 2 * (1 - ‖z‖ ^ 2) < (hardyNorm 2 f).toReal ^ 2 := by
  sorry

/-- If `f` is not a reproducing kernel, then `U_f` is eventually decreasing. -/
theorem exists_forall_deriv_uFun_neg (hf : MemHardy 2 f) (hf1 : hardyNorm 2 f = 1)
    (hk : ¬ ∃ w ∈ ball (0 : ℂ) 1, ∃ c : ℂ, EqOn f (fun z ↦ c / (1 - w * z)) (ball 0 1)) :
    ∃ A : ℝ, ∀ a > A, deriv (uFun f) a < 0 := by
  sorry

/-- A function that is analytic and without zeros in a neighbourhood of the closed disc is outer. -/
theorem isOuter_of_analyticOnNhd (hf : AnalyticOnNhd ℂ f (closedBall 0 1))
    (h0 : ∀ z ∈ closedBall (0 : ℂ) 1, f z ≠ 0) : IsOuter f := by
  sorry

/-- **An affirmative answer to Question 1 implies Conjecture 1.** -/
theorem conjecture1_of_question1 (h : Question1) : Conjecture1 := by
  sorry

end ContractiveHardy
