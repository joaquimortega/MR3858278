/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ContractiveHardy.Hardy.Basic

/-!
# The Riesz projection
-/

open MeasureTheory Metric Set Filter Topology AddCircle
open scoped ENNReal NNReal Real

public section

namespace ContractiveHardy

variable {f g : UnitAddCircle → ℂ} {r r' q q' : ℝ≥0∞}

/-- The Riesz projection of an integrable function is analytic in the disc. -/
theorem differentiableOn_rieszProj (hf : Integrable f haarAddCircle) :
    DifferentiableOn ℂ (rieszProj f) (ball 0 1) := by
  sorry

/-- The coefficients of the Riesz projection. -/
theorem taylorCoeff_rieszProj (hf : Integrable f haarAddCircle) (n : ℕ) :
    taylorCoeff (rieszProj f) n = AddCircle.fourierCoeff f n := by
  sorry

/-- The Poisson means of `f`: an analytic part, which is `P f`, and an antianalytic part without
constant term, with a norm that is at most that of `f`. -/
theorem exists_poisson_split (hr : 1 ≤ r) (hf : MemLp f r haarAddCircle) :
    ∃ k : ℂ → ℂ, DifferentiableOn ℂ k (ball 0 1) ∧ k 0 = 0 ∧ ∀ ρ ∈ Ioo (0 : ℝ) 1,
      eLpNorm (fun t : UnitAddCircle ↦ rieszProj f (ρ * toCircle t) +
        starRingEnd ℂ (k (ρ * toCircle t))) r haarAddCircle ≤ eLpNorm f r haarAddCircle := by
  sorry

/-- The Riesz projection is self-adjoint. -/
theorem integral_rieszProj_mul_conj (hf : Integrable f haarAddCircle)
    (hg : Integrable g haarAddCircle)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    ∫ t, rieszProj f (ρ * toCircle t) * starRingEnd ℂ (g t) ∂haarAddCircle =
      ∫ t, f t * starRingEnd ℂ (rieszProj g (ρ * toCircle t)) ∂haarAddCircle := by
  sorry

/-- **The duality of Lemma 8**: `P : L^r → H^q` is contractive if and only if `P : L^{q*} → H^{r*}`
is. -/
theorem rieszContractive_iff_conj [r.HolderConjugate r'] [q.HolderConjugate q'] :
    RieszContractive r q ↔ RieszContractive q' r' := by
  sorry

/-- **The theorem of M. Riesz**: `P` is bounded from `L^q(𝕋)` to `H^q`, `1 < q < ∞`. -/
theorem exists_hardyNorm_rieszProj_le_mul {q : ℝ} (hq : 1 < q) : ∃ C : ℝ≥0,
    ∀ g : UnitAddCircle → ℂ, MemLp g (ENNReal.ofReal q) haarAddCircle →
      hardyNorm (ENNReal.ofReal q) (rieszProj g) ≤ C * eLpNorm g
        (ENNReal.ofReal q) haarAddCircle := by
  sorry

end ContractiveHardy
