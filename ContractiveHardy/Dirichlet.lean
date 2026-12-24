/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ContractiveHardy.Hardy.Factorization
public import ContractiveHardy.Necessity

/-!
# Lemma 7 and Conjecture 3 for even integers
-/

open MeasureTheory Metric Set Filter Topology AddCircle
open scoped ENNReal NNReal Real

public section

namespace ContractiveHardy

variable {q β : ℝ}

/-- **Lemma 7.** If (17) holds for `q` and `β`, then it holds for `k q` and `k β`. -/
theorem lemma7 (hq : 0 < q) (hβ : 1 ≤ β)
    (h : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) →
      hardyNorm (ENNReal.ofReal q) f ≤ dirichletNorm β f) {k : ℕ} (hk : 1 ≤ k) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) :
    hardyNorm (ENNReal.ofReal (k * q)) f ≤ dirichletNorm (k * β) f := by
  sorry

/-- For `q = 2`, (18) is an identity. -/
theorem hardyNorm_two_eq_dirichletNorm {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) :
    hardyNorm 2 f = dirichletNorm 1 f := by
  sorry

/-- **Conjecture 3 holds for the even integers.** -/
theorem conjecture3At_two_mul {k : ℕ} (hk : 1 ≤ k) : Conjecture3At (2 * k) := by
  sorry

end ContractiveHardy
