/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ContractiveHardy.Hardy.Factorization

/-!
# The radial maximal function and radial limits
-/

open MeasureTheory Metric Set Filter Topology AddCircle
open scoped ENNReal NNReal Real

public section

namespace ContractiveHardy

variable {f : ℂ → ℂ} {p : ℝ}

/-- **The maximal theorem of Hardy and Littlewood** for the radial maximal function on `H²`. -/
theorem exists_lintegral_radial_max_le : ∃ C : ℝ≥0, ∀ f : ℂ → ℂ, MemHardy 2 f →
    ∫⁻ t : UnitAddCircle, (⨆ r ∈ Ico (0 : ℝ) 1, ‖f (r * toCircle t)‖ₑ) ^ 2 ∂haarAddCircle ≤
      C * hardyNorm 2 f ^ 2 := by
  sorry

/-- The maximal theorem on `H^p`, `0 < p < ∞`. -/
theorem lintegral_radial_max_lt_top (hp : 0 < p) (hf : MemHardy (ENNReal.ofReal p) f) :
    ∫⁻ t : UnitAddCircle, (⨆ r ∈ Ico (0 : ℝ) 1, ‖f (r * toCircle t)‖ₑ) ^ p ∂haarAddCircle < ∞ := by
  sorry

/-- **Fatou's theorem**: the functions of `H^p`, `0 < p < ∞`, have radial limits almost everywhere.
-/
theorem ae_tendsto_radialLimit (hp : 0 < p) (hf : MemHardy (ENNReal.ofReal p) f) :
    ∀ᵐ t : UnitAddCircle ∂haarAddCircle,
      Tendsto (fun r : ℝ ↦ f (r * toCircle t)) (𝓝[<] 1) (𝓝 (radialLimit f t)) := by
  sorry

/-- The Hardy norm is the norm of the radial limits. -/
theorem eLpNorm_radialLimit (hp : 0 < p) (hf : MemHardy (ENNReal.ofReal p) f) :
    eLpNorm (radialLimit f) (ENNReal.ofReal p) haarAddCircle = hardyNorm (ENNReal.ofReal p) f := by
  sorry

/-- The radial limits are measurable. -/
theorem aestronglyMeasurable_radialLimit (hp : 0 < p) (hf : MemHardy (ENNReal.ofReal p) f) :
    AEStronglyMeasurable (radialLimit f) haarAddCircle := by
  sorry

end ContractiveHardy
