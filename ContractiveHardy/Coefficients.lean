/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ContractiveHardy.Defs

/-!
# Taylor coefficients and the numbers `c_α(n)`
-/

open MeasureTheory Metric Set Filter Topology AddCircle
open scoped ENNReal NNReal Real

public section

namespace ContractiveHardy

variable {f g : ℂ → ℂ} {α β : ℝ}

/-- An analytic function in the disc is the sum of its Taylor series. -/
theorem hasSum_taylorCoeff (hf : DifferentiableOn ℂ f (ball 0 1)) {z : ℂ} (hz : z ∈ ball
    (0 : ℂ) 1) :
    HasSum (fun n ↦ taylorCoeff f n * z ^ n) (f z) := by
  sorry

/-- Uniqueness of the coefficients of a power series. -/
theorem taylorCoeff_eq_of_hasSum {a : ℕ → ℂ}
    (h : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ a n * z ^ n) (f z))
      (n : ℕ) : taylorCoeff f n = a n := by
  sorry

/-- A power series that converges in the disc has an analytic sum. -/
theorem differentiableOn_of_hasSum {a : ℕ → ℂ}
    (h : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ a n * z ^ n) (f z)) :
    DifferentiableOn ℂ f (ball 0 1) := by
  sorry

/-- The coefficients of a product. -/
theorem taylorCoeff_mul (hf : DifferentiableOn ℂ f (ball 0 1)) (hg : DifferentiableOn ℂ g
    (ball 0 1))
    (n : ℕ) : taylorCoeff (fun z ↦ f z * g z) n =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, taylorCoeff f ij.1 * taylorCoeff g ij.2 := by
  sorry

/-- The coefficients of a dilation. -/
theorem taylorCoeff_dilate (hf : DifferentiableOn ℂ f (ball 0 1)) {ρ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) 1)
    (n : ℕ) : taylorCoeff (fun z ↦ f (ρ * z)) n = ρ ^ n * taylorCoeff f n := by
  sorry

/-- All the coefficients vanish only for the zero function. -/
theorem forall_taylorCoeff_eq_zero_iff (hf : DifferentiableOn ℂ f (ball 0 1)) :
    (∀ n, taylorCoeff f n = 0) ↔ EqOn f 0 (ball 0 1) := by
  sorry

/-- `c_α(n) = ∏_{j < n} (α + j) / (j + 1)`. -/
theorem binomCoeff_eq_prod (α : ℝ) (n : ℕ) :
    binomCoeff α n = ∏ j ∈ Finset.range n, (α + j) / (j + 1) := by
  sorry

/-- `c_α(0) = 1`. -/
@[simp] theorem binomCoeff_zero (α : ℝ) : binomCoeff α 0 = 1 := by
  sorry

/-- `c_α(1) = α`. -/
@[simp] theorem binomCoeff_index_one (α : ℝ) : binomCoeff α 1 = α := by
  sorry

/-- `c_1(n) = 1`. -/
@[simp] theorem binomCoeff_one (n : ℕ) : binomCoeff 1 n = 1 := by
  sorry

/-- `c_2(n) = n + 1`. -/
theorem binomCoeff_two (n : ℕ) : binomCoeff 2 n = n + 1 := by
  sorry

/-- `c_α(n) > 0` for `α > 0`. -/
theorem binomCoeff_pos (hα : 0 < α) (n : ℕ) : 0 < binomCoeff α n := by
  sorry

/-- `c_α(n) ≥ 1` for `α ≥ 1`. -/
theorem one_le_binomCoeff (hα : 1 ≤ α) (n : ℕ) : 1 ≤ binomCoeff α n := by
  sorry

/-- The binomial series (2). -/
theorem hasSum_binomCoeff (α : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n ↦ (binomCoeff α n : ℂ) * z ^ n) (1 / (1 - z) ^ (α : ℂ)) := by
  sorry

/-- The convolution formula (9) for two factors. -/
theorem binomCoeff_add (α β : ℝ) (n : ℕ) :
    binomCoeff
      (α + β) n = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, binomCoeff α ij.1 * binomCoeff β
        ij.2 := by
  sorry

/-- The convolution formula (9). -/
theorem binomCoeff_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (α : ι → ℝ) (n : ℕ) :
    binomCoeff (∑ i ∈ s, α i) n = ∑ m ∈ s.piAntidiag n, ∏ i ∈ s, binomCoeff (α i) (m i) := by
  sorry

/-- `c_β(m + n) ≤ c_β(m) c_β(n)` for `β ≥ 1` (proof of Lemma 7). -/
theorem binomCoeff_add_index_le (hβ : 1 ≤ β) (m n : ℕ) :
    binomCoeff β (m + n) ≤ binomCoeff β m * binomCoeff β n := by
  sorry

/-- `c_α(n)` is comparable to `(n + 1)^{α - 1}`. -/
theorem exists_binomCoeff_bounds (hα : 0 < α) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, c * ((n : ℝ) + 1) ^ (α - 1) ≤ binomCoeff α n ∧
      binomCoeff α n ≤ C * ((n : ℝ) + 1) ^ (α - 1) := by
  sorry

/-- `1 / c_α(n) = (α - 1) ∫₀¹ s^n (1 - s)^{α - 2} ds` for `α > 1`. -/
theorem inv_binomCoeff_eq_integral (hα : 1 < α) (n : ℕ) :
    (binomCoeff α n)⁻¹ = (α - 1) * ∫ s in (0 : ℝ)..1, s ^ n * (1 - s) ^ (α - 2) := by
  sorry

end ContractiveHardy
