/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ContractiveHardy.Riesz.Contractive
public import ContractiveHardy.Dirichlet
public import ContractiveHardy.WeakType.Main

/-!
# Duality and Theorem 10
-/

open MeasureTheory Metric Set Filter Topology AddCircle
open scoped ENNReal NNReal Real

public section

namespace ContractiveHardy

variable {f : ℂ → ℂ} {p r : ℝ≥0∞}

/-- **The dual of `H^p` is a quotient of `L^r`**, `1 ≤ p < ∞`, `1 / p + 1 / r = 1`: the norm of `f`
in
`(H^p)^*` is the infimum of the norms of the `g ∈ L^r(𝕋)` with `P g = f`, and it is attained. -/
theorem exists_rieszProj_eq_of_hardyDualNorm (hp : p ≠ ∞) [p.HolderConjugate r]
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hfin : hardyDualNorm p f < ∞) :
    ∃ g : UnitAddCircle → ℂ, MemLp g r haarAddCircle ∧ EqOn (rieszProj g) f (ball 0 1) ∧
      eLpNorm g r haarAddCircle = hardyDualNorm p f := by
  sorry

/-- The easy half: `‖f‖_{(H^p)^*} ≤ ‖g‖_r` if `P g = f`. -/
theorem hardyDualNorm_le_eLpNorm [p.HolderConjugate r] {g : UnitAddCircle → ℂ}
    (hg : MemLp g r haarAddCircle) (hgf : EqOn (rieszProj g) f (ball 0 1)) :
    hardyDualNorm p f ≤ eLpNorm g r haarAddCircle := by
  sorry

/-- The norm of `(H^p)^*` is at most the norm of `H^r`. -/
theorem hardyDualNorm_le_hardyNorm [p.HolderConjugate r] (hf : DifferentiableOn ℂ f (ball 0 1)) :
    hardyDualNorm p f ≤ hardyNorm r f := by
  sorry

/-- **The dual of `A²_α` is `D_α`**, isometrically, for the pairing of `L²(𝕋)`. -/
theorem iSup_pairing_bergman_eq {α : ℝ} (hα : 1 ≤ α) (f : ℂ → ℂ) :
    ⨆ (h : Polynomial ℂ) (_ : bergmanNorm 2 α (fun z ↦ h.eval z) ≤ 1),
      ‖∑ n ∈ h.support, h.coeff n * starRingEnd ℂ (taylorCoeff f n)‖ₑ = dirichletNorm α f := by
  sorry

/-- The dual of (3): `‖f‖_{(H^p)^*} ≤ ‖f‖_{D_{2/p}}`, `1 ≤ p ≤ 2`. -/
theorem hardyDualNorm_le_dirichletNorm {p : ℝ} (hp : 1 ≤ p) (hp2 : p ≤ 2) (h : Conjecture1At p)
    (f : ℂ → ℂ) : hardyDualNorm (ENNReal.ofReal p) f ≤ dirichletNorm (2 / p) f := by
  sorry

/-- **The theorem of M. Riesz**: `P` is bounded from `L^q(𝕋)` to `H^q`, `1 < q < ∞`. -/
theorem exists_hardyNorm_rieszProj_le_mul {q : ℝ} (hq : 1 < q) : ∃ C : ℝ≥0,
    ∀ g : UnitAddCircle → ℂ, MemLp g (ENNReal.ofReal q) haarAddCircle →
      hardyNorm (ENNReal.ofReal q) (rieszProj g) ≤ C * eLpNorm g
        (ENNReal.ofReal q) haarAddCircle := by
  sorry

/-- (17) holds for `β = 2 (1 - 1 / q)`, `2 ≤ q < ∞`, with a constant. -/
theorem exists_hardyNorm_le_dirichletNorm {q : ℝ} (hq : 2 ≤ q) : ∃ C : ℝ≥0, ∀ f : ℂ → ℂ,
    DifferentiableOn ℂ f (ball 0 1) →
      hardyNorm (ENNReal.ofReal q) f ≤ C * dirichletNorm (2 * (1 - 1 / q)) f := by
  sorry

/-- (17) is not contractive for `β = 2 (1 - 1 / q)` unless `q = 2`. -/
theorem not_forall_hardyNorm_le_dirichletNorm {q : ℝ} (hq : 2 < q) :
    ¬ ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) →
      hardyNorm (ENNReal.ofReal q) f ≤ dirichletNorm (2 * (1 - 1 / q)) f := by
  sorry

/-- **Theorem 10.** Conjecture 1 for `1 < p < 2` and Conjecture 4 for `2 < r < ∞` imply Conjecture 3
for `2 < q < ∞`. -/
theorem theorem10 (h1 : ∀ p : ℝ, 1 < p → p < 2 → Conjecture1At p)
    (h4 : ∀ r : ℝ, 2 < r → Conjecture4At (ENNReal.ofReal r)) {q : ℝ} (hq : 2 < q) :
    Conjecture3At q := by
  sorry

end ContractiveHardy
