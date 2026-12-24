/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ContractiveHardy.LogConvex

/-!
# Lemma 4 and Theorem 5
-/

open MeasureTheory Metric Set Filter Topology AddCircle
open scoped ENNReal NNReal Real

public section

namespace ContractiveHardy

variable {f : ℂ → ℂ} {α p : ℝ}

/-- **Lemma 4.** -/
theorem lemma4 (hα : 2 ≤ α) (hf : MemHardy 2 f) :
    bergmanNorm (ENNReal.ofReal (2 * α)) α f ≤
      ENNReal.ofReal (interpConst α ^ (1 / (2 * α))) * hardyNorm 2 f := by
  sorry

/-- The limit (10). -/
theorem tendsto_interpConst : Tendsto interpConst atTop (𝓝 1) := by
  sorry

/-- The bound of the constant of Lemma 4 in the proof of Theorem 5. -/
theorem interpConst_le (hα : 2 ≤ α) : interpConst α ≤ 2 / (Real.exp 1 * Real.log 2) := by
  sorry

/-- Lemma 4 in terms of the coefficients, as in the proof of Theorem 5; `p = 2 / α`. -/
theorem coeffNorm_le_interpConst (hα : 2 ≤ α) (hf : DifferentiableOn ℂ f (ball 0 1)) :
    coeffNorm α f ≤
      ENNReal.ofReal (√(interpConst α)) * hardyNorm (ENNReal.ofReal (2 / α)) f := by
  sorry

/-- **Theorem 5.** -/
theorem theorem5 (hp : 0 < p) (hp1 : p < 1) (hf : DifferentiableOn ℂ f (ball 0 1)) :
    coeffNorm (2 / p) f ≤
      ENNReal.ofReal (√(2 / (Real.exp 1 * Real.log 2))) * hardyNorm (ENNReal.ofReal p) f := by
  sorry

/-- The decimals of the constant of Theorem 5: `C = 1.030279…`. -/
theorem theorem5_const : 1.030279 < √(2 / (Real.exp 1 * Real.log 2)) ∧
    √(2 / (Real.exp 1 * Real.log 2)) < 1.030280 := by
  sorry

end ContractiveHardy
