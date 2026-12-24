/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ContractiveHardy.Bergman.Basic
public import ContractiveHardy.Hardy.Factorization

/-!
# The equivalence of (3), (5) and (6)
-/

open MeasureTheory Metric Set Filter Topology AddCircle
open scoped ENNReal NNReal Real

public section

namespace ContractiveHardy

variable {α p p' : ℝ}

/-- An inequality between `H^p` and a Bergman space with the exponent `p s` for one `p` gives all
the
others: replace `f` by a power of `f`, after removing its zeros. -/
theorem bergmanNorm_le_of_exponent {s β : ℝ} (hs : 0 < s) (hβ : 1 ≤ β) (hp : 0 < p) (hp' : 0 < p')
    {C : ℝ≥0} (h : ∀ f : ℂ → ℂ, MemHardy (ENNReal.ofReal p) f →
      bergmanNorm (ENNReal.ofReal (p * s)) β f ≤ (C : ℝ≥0∞) ^ (2 / p) * hardyNorm
        (ENNReal.ofReal p) f)
    {f : ℂ → ℂ} (hf : MemHardy (ENNReal.ofReal p') f) :
    bergmanNorm (ENNReal.ofReal (p' * s)) β f ≤
      (C : ℝ≥0∞) ^ (2 / p') * hardyNorm (ENNReal.ofReal p') f := by
  sorry

/-- The inequality (6) does not depend on `p`. For `p = 2` it is (5). -/
theorem hardyBergman_iff (hα : 1 ≤ α) (hp : 0 < p) (hp' : 0 < p') (C : ℝ≥0) :
    HardyBergman p α C ↔ HardyBergman p' α C := by
  sorry

/-- The inequality (3) for `α = 2 / p` with the constant `C^α` is equivalent to (6) with `C_α = C`.
-/
theorem forall_coeffNorm_le_iff (hα : 1 ≤ α) (hp : 0 < p) (C : ℝ≥0) :
    (∀ f : ℂ → ℂ, MemHardy (ENNReal.ofReal (2 / α)) f →
      coeffNorm α f ≤ (C : ℝ≥0∞) ^ α * hardyNorm (ENNReal.ofReal (2 / α)) f) ↔
    HardyBergman p α C := by
  sorry

/-- **Conjecture 1 is equivalent to (5) and to (6) with `C_α = 1`**, `α = 2 / p`. -/
theorem conjecture1At_iff (hα : 1 ≤ α) (hp : 0 < p) :
    Conjecture1At (2 / α) ↔ HardyBergman p α 1 := by
  sorry

end ContractiveHardy
