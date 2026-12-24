/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ContractiveHardy.Bergman.Basic

/-!
# The exponents in (6) and (17) cannot be improved
-/

open MeasureTheory Metric Set Filter Topology AddCircle
open scoped ENNReal NNReal Real

public section

namespace ContractiveHardy

variable {α β p q : ℝ}

/-- **(6) is best possible**: if (7) holds with some constant `C`, then `β ≥ α`. In particular this
is
so if it holds with `C = 1`. -/
theorem le_of_forall_bergmanNorm_le (hα : 1 < α) (hp : 0 < p) (hβ : 1 ≤ β) {C : ℝ≥0}
    (h : ∀ f : ℂ → ℂ, MemHardy (ENNReal.ofReal p) f →
      bergmanNorm (ENNReal.ofReal (p * α)) β f ≤ C * hardyNorm (ENNReal.ofReal p) f) : α ≤ β := by
  sorry

/-- If (17) holds, then `β ≥ q / 2`. -/
theorem half_le_of_forall_hardyNorm_le (hq : 0 < q) (hβ : 0 < β)
    (h : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) →
      hardyNorm (ENNReal.ofReal q) f ≤ dirichletNorm β f) : q / 2 ≤ β := by
  sorry

end ContractiveHardy
