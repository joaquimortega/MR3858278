/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ContractiveHardy.Hardy.Basic

/-!
# Bergman spaces
-/

open MeasureTheory Metric Set Filter Topology AddCircle
open scoped ENNReal NNReal Real

public section

namespace ContractiveHardy

variable {f : ℂ → ℂ} {α p : ℝ}

/-- `(α - 1) (1 - |z|²)^α dμ` is a probability measure for `α > 1`. -/
theorem isProbabilityMeasure_bergmanMeasure (hα : 1 < α) :
    IsProbabilityMeasure (bergmanMeasure α) := by
  sorry

/-- Analytic functions in the disc are measurable for the measures of the Bergman spaces. -/
theorem aestronglyMeasurable_bergmanMeasure (α : ℝ) (hf : DifferentiableOn ℂ f (ball 0 1)) :
    AEStronglyMeasurable f (bergmanMeasure α) := by
  sorry

/-- The norm (4), as it is written in the paper. -/
theorem bergmanNorm_eq_lintegral (hα : 1 < α) (hp : 0 < p)
    (hf : AEStronglyMeasurable f (bergmanMeasure α)) :
    bergmanNorm (ENNReal.ofReal p) α f =
      (∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖f z‖ ^ p * ((α - 1) * (1 - ‖z‖ ^ 2) ^ α))
        ∂mobiusMeasure) ^ (1 / p) := by
  sorry

/-- The Möbius invariant measure in polar coordinates. -/
theorem lintegral_mobiusMeasure_eq {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂mobiusMeasure =
      ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * r / (1 - r ^ 2) ^ 2) *
        ∫⁻ t : UnitAddCircle, F (r * toCircle t) ∂haarAddCircle := by
  sorry

/-- The Bergman norm in polar coordinates. -/
theorem lintegral_bergmanMeasure_eq (hα : 1 < α) (hp : 0 < p)
    (hf : DifferentiableOn ℂ f (ball 0 1)) :
    ∫⁻ z, ‖f z‖ₑ ^ p ∂bergmanMeasure α =
      ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * r * ((α - 1) * (1 - r ^ 2) ^ (α - 2))) *
        eLpNorm (fun t : UnitAddCircle ↦ f (r * toCircle t))
          (ENNReal.ofReal p) haarAddCircle ^ p := by
  sorry

/-- **The left-hand side of (3) is the norm of `A²_α`**, `α = 2 / p`. -/
theorem coeffNorm_eq_bergmanNorm (hα : 1 ≤ α) (hf : DifferentiableOn ℂ f (ball 0 1)) :
    coeffNorm α f = bergmanNorm 2 α f := by
  sorry

/-- The Bergman norms are at most the Hardy norm with the same exponent. -/
theorem bergmanNorm_le_hardyNorm (hα : 1 ≤ α) (hp : 0 < p) (hf : DifferentiableOn ℂ f (ball 0 1)) :
    bergmanNorm (ENNReal.ofReal p) α f ≤ hardyNorm (ENNReal.ofReal p) f := by
  sorry

/-- The Bergman norms of the dilations tend to the Bergman norm; here, the lower bound. -/
theorem bergmanNorm_le_of_dilate (hα : 1 ≤ α) (hp : 0 < p) (hf : DifferentiableOn ℂ f (ball 0 1))
    {ρ : ℕ → ℝ} (hρ : ∀ n, ρ n ∈ Ioo (0 : ℝ) 1) (hρ1 : Tendsto ρ atTop (𝓝 1)) {K : ℝ≥0∞}
    (h : ∀ n, bergmanNorm (ENNReal.ofReal p) α (fun z ↦ f (ρ n * z)) ≤ K) :
    bergmanNorm (ENNReal.ofReal p) α f ≤ K := by
  sorry

/-- **`H^p` is the limit of `A^p_α` as `α → 1⁺`.** -/
theorem tendsto_bergmanNorm_nhdsGT_one (hp : 0 < p) (hf : DifferentiableOn ℂ f (ball 0 1)) :
    Tendsto (fun α ↦ bergmanNorm (ENNReal.ofReal p) α f) (𝓝[>] 1)
      (𝓝 (hardyNorm (ENNReal.ofReal p) f)) := by
  sorry

/-- The polynomials are dense in the Bergman space. -/
theorem exists_polynomial_bergmanNorm_sub_lt (hα : 1 < α) (hp : 0 < p)
    (hf : MemBergman (ENNReal.ofReal p) α f) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ q : Polynomial ℂ, bergmanNorm (ENNReal.ofReal p) α (fun z ↦ f z - q.eval z) < ε := by
  sorry

/-- The Bergman space is complete. With `exists_polynomial_bergmanNorm_sub_lt`: it is the closure of
the polynomials, which is its definition in the paper. -/
theorem exists_tendsto_bergmanNorm_sub (hα : 1 < α) (hp : 0 < p) {F : ℕ → ℂ → ℂ}
    (hF : ∀ n, MemBergman (ENNReal.ofReal p) α (F n))
    (hc : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      bergmanNorm (ENNReal.ofReal p) α (fun z ↦ F m z - F n z) < ε) :
    ∃ f : ℂ → ℂ, MemBergman (ENNReal.ofReal p) α f ∧
      Tendsto (fun n ↦ bergmanNorm (ENNReal.ofReal p) α (fun z ↦ F n z - f z)) atTop (𝓝 0) := by
  sorry

end ContractiveHardy
