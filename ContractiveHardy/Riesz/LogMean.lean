/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ContractiveHardy.Riesz.Contractive
public import ContractiveHardy.WeakType.Maximal

/-!
# The endpoint `r = 1` of Conjecture 4
-/

open MeasureTheory Metric Set Filter Topology AddCircle
open scoped ENNReal NNReal Real

public section

namespace ContractiveHardy

variable {f : UnitAddCircle → ℂ}

/-- **Kolmogorov's theorem** (20). -/
theorem exists_hardyNorm_rieszProj_le : ∃ C : ℝ, 1 ≤ C ∧ ∀ q ∈ Ioo (0 : ℝ) 1,
    ∀ f : UnitAddCircle → ℂ, Integrable f haarAddCircle →
      hardyNorm (ENNReal.ofReal q) (rieszProj f) ≤
        ENNReal.ofReal (C / (1 - q)) * eLpNorm f 1 haarAddCircle := by
  sorry

/-- The logarithm of the radial limits of a nonzero function of `H^q` is integrable. -/
theorem integrable_log_radialLimit {g : ℂ → ℂ} {q : ℝ} (hq : 0 < q)
    (hg : MemHardy (ENNReal.ofReal q) g) (hg0 : ¬ EqOn g 0 (ball 0 1)) :
    Integrable (fun t ↦ Real.log ‖radialLimit g t‖) haarAddCircle ∧
      ∀ᵐ t ∂haarAddCircle, radialLimit g t ≠ 0 := by
  sorry

/-- The limit (21), as `q → 0⁺`. -/
theorem tendsto_hardyNorm_nhdsGT_zero {g : ℂ → ℂ} {q : ℝ} (hq : 0 < q)
    (hg : MemHardy (ENNReal.ofReal q) g) (hg0 : ¬ EqOn g 0 (ball 0 1)) :
    Tendsto (fun s : ℝ ↦ hardyNorm (ENNReal.ofReal s) g) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (Real.exp (∫ t, Real.log ‖radialLimit g t‖ ∂haarAddCircle)))) := by
  sorry

/-- The inequality (19) on the circles of radius `ρ < 1`, for every `f ∈ L¹(𝕋)`. -/
theorem logInequality_circle (hf : Integrable f haarAddCircle) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (h0 : ¬ EqOn (rieszProj f) 0 (ball 0 1)) :
    Real.exp (∫ t : UnitAddCircle, Real.log ‖rieszProj f (ρ * toCircle t)‖ ∂haarAddCircle) ≤
      ∫ t, ‖f t‖ ∂haarAddCircle := by
  sorry

/-- **The inequality (19) holds for every `f ∈ L¹(𝕋)` with `P f ∈ H¹`.** In the paper (19) is the
second part of Conjecture 4; Brevig, Llinares and Seip (2024) proved it for all `f ∈ L¹(𝕋)`. -/
theorem logInequality_of_hardyNorm_one (hf : Integrable f haarAddCircle)
    (h : hardyNorm 1 (rieszProj f) < ∞) : LogInequality f := by
  sorry

/-- The inequality (19) holds for every `f ∈ L^r(𝕋)`, `r > 1`. -/
theorem logInequality_of_memLp {r : ℝ≥0∞} (hr : 1 < r) (hf : MemLp f r haarAddCircle) :
    LogInequality f := by
  sorry

/-- For integrable `f` the hypotheses in the definition of `LogInequality` hold if `P f ≠ 0`. -/
theorem logInequality_iff (hf : Integrable f haarAddCircle) :
    LogInequality f ↔ (¬ EqOn (rieszProj f) 0 (ball 0 1) →
      Real.exp (∫ t, Real.log ‖radialLimit (rieszProj f) t‖ ∂haarAddCircle) ≤
        ∫ t, ‖f t‖ ∂haarAddCircle) := by
  sorry

end ContractiveHardy
