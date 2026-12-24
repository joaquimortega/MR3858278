/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ContractiveHardy.WeakType.Maximal
public import ContractiveHardy.Interpolation

/-!
# Theorem 6 and Conjecture 2
-/

open MeasureTheory Metric Set Filter Topology AddCircle
open scoped ENNReal NNReal Real

public section

namespace ContractiveHardy

variable {f : ℂ → ℂ} {α : ℝ}

/-- `|f(z)|² (1 - |z|²)` tends to `0` at the boundary for `f ∈ H²`. -/
theorem exists_radius_norm_sq_mul_lt (hf : MemHardy 2 f) {ε : ℝ} (hε : 0 < ε) :
    ∃ r ∈ Ioo (0 : ℝ) 1, ∀ z ∈ ball (0 : ℂ) 1, r ≤ ‖z‖ → ‖f z‖ ^ 2 * (1 - ‖z‖ ^ 2) < ε := by
  sorry

/-- The superlevel sets are open. -/
theorem isOpen_superlevel (hf : DifferentiableOn ℂ f (ball 0 1)) (l : ℝ) :
    IsOpen (superlevel f l) := by
  sorry

/-- The formula (12): `U_f` in distributional form. -/
theorem bergmanNorm_rpow_eq_superlevel (hα : 1 < α) (hf : MemHardy 2 f) (hf1 : hardyNorm 2 f = 1) :
    bergmanNorm (ENNReal.ofReal (2 * α)) α f ^ (2 * α) =
      ENNReal.ofReal (α * (α - 1)) *
        ∫⁻ l in Ioo (0 : ℝ) 1, ENNReal.ofReal (l ^ (α - 1)) * mobiusMeasure (superlevel f l) := by
  sorry

/-- **Möbius invariance**: the maximum of `|f(z)|² (1 - |z|²)` can be moved to the origin. -/
theorem exists_max_at_zero (hf : MemHardy 2 f) :
    ∃ g : ℂ → ℂ, MemHardy 2 g ∧ hardyNorm 2 g = hardyNorm 2 f ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ^ 2 * (1 - ‖z‖ ^ 2) ≤ ‖g 0‖ ^ 2) ∧
      ∀ l : ℝ, 0 < l → mobiusMeasure (superlevel g l) = mobiusMeasure (superlevel f l) := by
  sorry

/-- The inequality (14), with `-1` on the other side. The paper assumes, without loss of generality,
that `|f(z)|² (1 - |z|²)` is largest at `0`; this is not needed here. -/
theorem measure_superlevel_add_one_le (hf : MemHardy 2 f) {l : ℝ} (hl : 0 < l)
    (hl0 : l < ‖f 0‖ ^ 2) :
    mobiusMeasure (superlevel f l) + 1 ≤
      ENNReal.ofReal (1 / l) * ∫⁻ t, ENNReal.ofReal (rayMax f l t) ∂haarAddCircle := by
  sorry

/-- **Theorem 6.** -/
theorem theorem6 : ∃ C : ℝ, ∀ f : ℂ → ℂ, MemHardy 2 f → hardyNorm 2 f = 1 →
    ∀ l ∈ Ioo (0 : ℝ) 1, mobiusMeasure (superlevel f l) ≤ ENNReal.ofReal (C * (1 / l - 1)) := by
  sorry

/-- The consequence `U_f(α) ≤ C` of Theorem 6: **the inequality (6) of Hardy and Littlewood** holds
for
all `α ≥ 1` and `p > 0` with the same constant `C_α = C`. -/
theorem exists_hardyBergman : ∃ C : ℝ≥0, ∀ α p : ℝ, 1 ≤ α → 0 < p → HardyBergman p α C := by
  sorry

/-- **Hardy and Littlewood**: the inequality (3) holds for `0 < p ≤ 2` with a constant. -/
theorem exists_coeffNorm_le : ∃ C : ℝ≥0, ∀ p : ℝ, 0 < p → p ≤ 2 → ∀ f : ℂ → ℂ,
    DifferentiableOn ℂ f (ball 0 1) →
      coeffNorm (2 / p) f ≤ C * hardyNorm (ENNReal.ofReal p) f := by
  sorry

/-- **Conjecture 2 implies Conjecture 1.** -/
theorem conjecture1_of_conjecture2 (h : Conjecture2) : Conjecture1 := by
  sorry

/-- **An affirmative answer to Question 2 implies Conjecture 2.** -/
theorem conjecture2_of_question2 (h : Question2) : Conjecture2 := by
  sorry

/-- The integral in (14) tends to `‖f‖²` as `l → 0`. -/
theorem tendsto_lintegral_rayMax (hf : MemHardy 2 f) :
    Tendsto (fun l : ℝ ↦ ∫⁻ t, ENNReal.ofReal (rayMax f l t) ∂haarAddCircle) (𝓝[>] 0)
      (𝓝 (hardyNorm 2 f ^ 2)) := by
  sorry

/-- The remark after Question 2: if the integral in (14) increases with `1 / l`, then (16) holds. -/
theorem lintegral_rayMax_le_of_antitoneOn (hf : MemHardy 2 f) {b : ℝ}
    (h : AntitoneOn (fun l : ℝ ↦ ∫⁻ t, ENNReal.ofReal (rayMax f l t) ∂haarAddCircle) (Ioo 0 b))
    {l : ℝ} (hl : l ∈ Ioo 0 b) :
    ∫⁻ t, ENNReal.ofReal (rayMax f l t) ∂haarAddCircle ≤ hardyNorm 2 f ^ 2 := by
  sorry

end ContractiveHardy
