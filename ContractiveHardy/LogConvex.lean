/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ContractiveHardy.Bergman.Transfer

/-!
# Lemma 2, Theorem 1 and Corollary 3
-/

open MeasureTheory Metric Set Filter Topology AddCircle
open scoped ENNReal NNReal Real

public section

namespace ContractiveHardy

variable {f g : ℂ → ℂ} {α β p : ℝ}

/-- The inequality (8) for two functions. -/
theorem coeffNorm_mul_le (hα : 1 ≤ α) (hβ : 1 ≤ β) (hf : DifferentiableOn ℂ f (ball 0 1))
    (hg : DifferentiableOn ℂ g (ball 0 1)) :
    coeffNorm (α + β) (fun z ↦ f z * g z) ≤ coeffNorm α f * coeffNorm β g := by
  sorry

/-- **Lemma 2**, the inequality (8). -/
theorem lemma2 {ι : Type*} [Fintype ι] [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 1 ≤ α i) {f : ι → ℂ → ℂ}
    (hf : ∀ i, DifferentiableOn ℂ (f i) (ball 0 1)) :
    bergmanNorm 2 (∑ i, α i) (fun z ↦ ∏ i, f i z) ≤ ∏ i, bergmanNorm 2 (α i) (f i) := by
  sorry

/-- **Lemma 2**, the case of equality in (8), for at least two functions. The paper does not mention
that there is equality if one of the functions is zero. -/
theorem lemma2_eq_iff {ι : Type*} [Fintype ι] [Nontrivial ι] {α : ι → ℝ} (hα : ∀ i, 1 ≤ α i)
    {f : ι → ℂ → ℂ} (hf : ∀ i, MemBergman 2 (α i) (f i)) :
    bergmanNorm 2 (∑ i, α i) (fun z ↦ ∏ i, f i z) = ∏ i, bergmanNorm 2 (α i) (f i) ↔
      (∃ i, EqOn (f i) 0 (ball 0 1)) ∨
        ∃ c : ι → ℂ, ∃ w ∈ ball (0 : ℂ) 1, ∀ i,
          EqOn (f i) (fun z ↦ c i * (1 - w * z) ^ (-(α i) : ℂ)) (ball 0 1) := by
  sorry

/-- **Corollary 3.** If (6) holds for one pair `p, α`, then `‖f‖_{A^{kpα}_{kα}} ≤ C_α^{2/p}
‖f‖_{H^p}`
for every `p` and every positive integer `k`. -/
theorem corollary3 {p' : ℝ} (hp : 0 < p) (hα : 1 ≤ α) {C : ℝ≥0} (h : HardyBergman p α C)
    (hp' : 0 < p') {k : ℕ} (hk : 1 ≤ k) : HardyBergman p' (k * α) C := by
  sorry

/-- **Theorem 1 (Carleman–Burbea).** The inequality (6) holds with `C_α = 1` if `α = k` is a
positive
integer. -/
theorem theorem1 (hp : 0 < p) {k : ℕ} (hk : 1 ≤ k) : HardyBergman p k 1 := by
  sorry

/-- Conjecture 1 holds for `p = 2 / k`, `k` a positive integer. -/
theorem conjecture1At_two_div {k : ℕ} (hk : 1 ≤ k) : Conjecture1At (2 / k) := by
  sorry

/-- **Burbea's inequality**: (3) holds for `p = 1 / k`, `k` a positive integer. -/
theorem burbea {k : ℕ} (hk : 1 ≤ k) : Conjecture1At (1 / k) := by
  sorry

/-- **Carleman's inequality** (1). -/
theorem carleman (hf : DifferentiableOn ℂ f (ball 0 1)) :
    (∑' n : ℕ, ENNReal.ofReal (‖taylorCoeff f n‖ ^ 2 / (n + 1))) ^ (1 / 2 : ℝ) ≤ hardyNorm 1 f := by
  sorry

end ContractiveHardy
