/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ContractiveHardy.Riesz.Basic

/-!
# Contractive Riesz projections
-/

open MeasureTheory Metric Set Filter Topology AddCircle
open scoped ENNReal NNReal Real

public section

namespace ContractiveHardy

/-- **The theorem of Marzo and Seip**: `P : L^∞(𝕋) → H⁴` is contractive. -/
theorem marzoSeip : RieszContractive ∞ 4 := by
  sorry

/-- `P : L^{4/3}(𝕋) → H¹` is contractive, (22). -/
theorem rieszContractive_four_thirds : RieszContractive (4 / 3) 1 := by
  sorry

/-- **Lemma 8.** If Conjecture 4 holds for `r` and `q = 4 (1 - 1 / r) ≥ 1`, then it holds for `q*`.
The instance contains the condition `q ≥ 1`. -/
theorem lemma8 {r q' : ℝ≥0∞}
    [(4 * (1 - r⁻¹)).HolderConjugate q'] (h : Conjecture4At r) : Conjecture4At q' := by
  sorry

/-- **Lemma 8**, second part. -/
theorem lemma8_interval :
    (∀ r : ℝ≥0∞, 2 ≤ r → Conjecture4At r) ↔
      ∀ r : ℝ≥0∞, 4 / 3 ≤ r → r ≤ 2 → Conjecture4At r := by
  sorry

/-- **Interpolation** (Marzo and Seip): `P : L^r(𝕋) → H^{4r/(r+2)}` is contractive for
`2 ≤ r < ∞`. For `r = ∞` see `marzoSeip`. -/
theorem rieszContractive_interpolation {r : ℝ} (hr : 2 ≤ r) :
    RieszContractive (ENNReal.ofReal r) (ENNReal.ofReal (4 * r / (r + 2))) := by
  sorry

/-- `P : L^r(𝕋) → H^{2r/(4-r)}` is contractive for `4/3 ≤ r ≤ 2`. -/
theorem rieszContractive_interpolation_dual {r : ℝ} (hr : 4 / 3 ≤ r) (hr2 : r ≤ 2) :
    RieszContractive (ENNReal.ofReal r) (ENNReal.ofReal (2 * r / (4 - r))) := by
  sorry

/-- The exponents given by interpolation are smaller than those of Conjecture 4. -/
theorem interpolation_exponent_lt {r : ℝ} :
    (2 < r → 4 * r / (r + 2) < 4 * (1 - 1 / r)) ∧
      (4 / 3 < r → r < 2 → 2 * r / (4 - r) < 4 * (1 - 1 / r)) := by
  sorry

/-- **Theorem 9**, for `1 ≤ r ≤ ∞`: if `P : L^r(𝕋) → H^q` is contractive, then `q ≤ 4 (1 - 1 / r)`.
For
`r = 1` this says that `P` is not contractive from `L¹(𝕋)` to `H^q` for any `q > 0`, and for `r =
∞` that
the exponent `4` of Marzo and Seip is sharp. -/
theorem theorem9 {r q : ℝ≥0∞} (hr : 1 ≤ r) (h : RieszContractive r q) : q ≤ 4 * (1 - r⁻¹) := by
  sorry

end ContractiveHardy
