/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ContractiveHardy.Hardy.Basic

/-!
# Removing the zeros
-/

open MeasureTheory Metric Set Filter Topology AddCircle
open scoped ENNReal NNReal Real

public section

namespace ContractiveHardy

variable {f g : ℂ → ℂ}

/-- **Removing the zeros on a smaller disc**: the dilation `f(ρ ·)` is a finite Blaschke product
times
a function `g` without zeros in the closed disc. -/
theorem exists_zeroFree_majorant (hf : DifferentiableOn ℂ f (ball 0 1)) {ρ : ℝ}
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) (h0 : ∀ z ∈ sphere (0 : ℂ) ρ, f z ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall 0 1) ∧ (∀ z ∈ closedBall (0 : ℂ) 1, g z ≠ 0) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ‖f (ρ * z)‖ ≤ ‖g z‖) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, ‖f (ρ * z)‖ = ‖g z‖ := by
  sorry

/-- There are radii tending to `1` such that `f` has no zeros on the circles of these radii. -/
theorem exists_seq_radius (hf : DifferentiableOn ℂ f (ball 0 1)) (hf0 : ¬ EqOn f 0 (ball 0 1)) :
    ∃ ρ : ℕ → ℝ, (∀ n, ρ n ∈ Ioo (0 : ℝ) 1) ∧ Tendsto ρ atTop (𝓝 1) ∧
      ∀ n, ∀ z ∈ sphere (0 : ℂ) (ρ n), f z ≠ 0 := by
  sorry

/-- Real powers of a function without zeros in the closed disc. -/
theorem exists_norm_eq_rpow_closedBall (hg : AnalyticOnNhd ℂ g (closedBall 0 1))
    (h0 : ∀ z ∈ closedBall (0 : ℂ) 1, g z ≠ 0) (s : ℝ) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (closedBall 0 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, G z ≠ 0 ∧ ‖G z‖ = ‖g z‖ ^ s := by
  sorry

/-- Real powers of a function without zeros in the open disc. -/
theorem exists_norm_eq_rpow (hg : DifferentiableOn ℂ g (ball 0 1))
    (h0 : ∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0) (s : ℝ) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, G z ≠ 0 ∧ ‖G z‖ = ‖g z‖ ^ s := by
  sorry

/-- **Factorization of F. Riesz**: `|f| = |B| |G|^{2/p}` with `|B| ≤ 1` and `G ∈ H²` without zeros,
`‖G‖₂² ≤ ‖f‖_p^p`. -/
theorem exists_riesz_factorization {p : ℝ} (hp : 0 < p) (hf : MemHardy (ENNReal.ofReal p) f)
    (hf0 : ¬ EqOn f 0 (ball 0 1)) :
    ∃ B G : ℂ → ℂ, DifferentiableOn ℂ B (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ) 1, ‖B z‖ ≤ 1) ∧
      MemHardy 2 G ∧ (∀ z ∈ ball (0 : ℂ) 1, G z ≠ 0) ∧
      (∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ) 1, f z = B z * g z) ∧
        ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ = ‖G z‖ ^ (2 / p)) ∧
      hardyNorm 2 G ^ (2 : ℝ) ≤ hardyNorm (ENNReal.ofReal p) f ^ p := by
  sorry

end ContractiveHardy
