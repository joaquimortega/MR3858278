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

The paper replaces `f` by a power of `f` after factoring out the inner part. Here the zeros are
removed from the dilations `f(ρ ·)`, where they are finitely many, and one passes to the limit with
`bergmanNorm_le_of_dilate`.
-/

open MeasureTheory Metric Set Filter Topology AddCircle
open scoped ENNReal NNReal Real

public section

namespace ContractiveHardy

variable {α p p' : ℝ}

/-- An inequality between `H^p` and a Bergman space with the exponent `p s` for one `p` gives all
the others: replace `f` by a power of `f`, after removing its zeros. -/
theorem bergmanNorm_le_of_exponent {s β : ℝ} (hs : 0 < s) (hβ : 1 ≤ β) (hp : 0 < p) (hp' : 0 < p')
    {C : ℝ≥0} (h : ∀ f : ℂ → ℂ, MemHardy (ENNReal.ofReal p) f →
      bergmanNorm (ENNReal.ofReal (p * s)) β f ≤ (C : ℝ≥0∞) ^ (2 / p) * hardyNorm
        (ENNReal.ofReal p) f)
    {f : ℂ → ℂ} (hf : MemHardy (ENNReal.ofReal p') f) :
    bergmanNorm (ENNReal.ofReal (p' * s)) β f ≤
      (C : ℝ≥0∞) ^ (2 / p') * hardyNorm (ENNReal.ofReal p') f := by
  by_cases hf0 : EqOn f 0 (ball 0 1)
  · rw [bergmanNorm_eq_zero _ _ hf0]
    exact zero_le
  obtain ⟨ρ, hρ, hρ1, hρ0⟩ := exists_seq_radius hf.differentiableOn hf0
  refine bergmanNorm_le_of_dilate hβ hf.differentiableOn hρ hρ1 fun n ↦ ?_
  obtain ⟨g, hg, hg0, hle, heq⟩ :=
    exists_zeroFree_majorant hf.differentiableOn (hρ n) (hρ0 n)
  obtain ⟨G, hG, hGg⟩ := exists_norm_eq_rpow_closedBall hg hg0 (p' / p)
  have hrpow := fun {β : ℝ} (hβ : 1 ≤ β) {q : ℝ} (hq : 0 < q) ↦
    bergmanNorm_eq_rpow_of_norm_eq hβ hp hp' hq hg hG fun z hz ↦ (hGg z hz).2
  have hY : hardyNorm (ENNReal.ofReal p') g ≤ hardyNorm (ENNReal.ofReal p') f := by
    rw [hardyNorm_eq_eLpNorm_of_analyticOnNhd hg (by simpa using hp')]
    refine (eLpNorm_congr_norm_ae
      (continuous_comp_toCircle hg.continuousOn).aestronglyMeasurable
      (continuous_comp_mul_toCircle hf.differentiableOn.continuousOn
        (Ioo_subset_Ico_self (hρ n))).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ (heq _ (by simp)).symm)).trans_le ?_
    exact eLpNorm_circle_le_hardyNorm _ f (hρ n)
  have hGH : hardyNorm (ENNReal.ofReal p) G = hardyNorm (ENNReal.ofReal p') g ^ (p' / p) := by
    simpa only [mul_one, bergmanNorm_one] using hrpow le_rfl one_pos
  have hGmem : MemHardy (ENNReal.ofReal p) G := by
    refine ⟨hG.differentiableOn.mono ball_subset_closedBall, ?_⟩
    rw [hGH]
    exact ENNReal.rpow_lt_top_of_nonneg (div_pos hp' hp).le
      (hY.trans_lt hf.hardyNorm_lt_top).ne
  have hfg : bergmanNorm (ENNReal.ofReal (p' * s)) β (fun z ↦ f (ρ n * z)) ≤
      bergmanNorm (ENNReal.ofReal (p' * s)) β g :=
    bergmanNorm_mono_norm hβ
      (differentiableOn_dilate hf.differentiableOn (Ioo_subset_Icc_self (hρ n)))
      fun z hz ↦ hle z (ball_subset_closedBall hz)
  have hX := h G hGmem
  rw [hrpow hβ hs, hGH] at hX
  have hX' := ENNReal.rpow_le_rpow hX (div_pos hp hp').le
  have h1 : p' / p * (p / p') = 1 := by field_simp
  have h2 : 2 / p * (p / p') = 2 / p' := by field_simp
  rw [ENNReal.mul_rpow_of_nonneg _ _ (div_pos hp hp').le, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, h1, h2, ENNReal.rpow_one, ENNReal.rpow_one] at hX'
  exact hfg.trans (hX'.trans (mul_le_mul_right hY _))

/-- The inequality (6) does not depend on `p`. For `p = 2` it is (5). -/
theorem hardyBergman_iff (hα : 1 ≤ α) (hp : 0 < p) (hp' : 0 < p') (C : ℝ≥0) :
    HardyBergman p α C ↔ HardyBergman p' α C :=
  ⟨fun h _ hf ↦ bergmanNorm_le_of_exponent (by linarith) hα hp hp' h hf,
    fun h _ hf ↦ bergmanNorm_le_of_exponent (by linarith) hα hp' hp h hf⟩

/-- The inequality (3) for `α = 2 / p` with the constant `C^α` is equivalent to (6) with `C_α = C`.
-/
theorem forall_coeffNorm_le_iff (hα : 1 ≤ α) (hp : 0 < p) (C : ℝ≥0) :
    (∀ f : ℂ → ℂ, MemHardy (ENNReal.ofReal (2 / α)) f →
      coeffNorm α f ≤ (C : ℝ≥0∞) ^ α * hardyNorm (ENNReal.ofReal (2 / α)) f) ↔
    HardyBergman p α C := by
  have hα0 : 0 < α := by linarith
  have h2α : (0 : ℝ) < 2 / α := div_pos two_pos hα0
  rw [hardyBergman_iff hα hp h2α]
  refine forall₂_congr fun f hf ↦ ?_
  have h1 : ENNReal.ofReal (2 / α * α) = 2 := by
    rw [div_mul_cancel₀ _ hα0.ne', ENNReal.ofReal_ofNat]
  have h2 : 2 / (2 / α) = α := by field_simp
  rw [coeffNorm_eq_bergmanNorm hα hf.differentiableOn, h1, h2]

/-- **Conjecture 1 is equivalent to (5) and to (6) with `C_α = 1`**, `α = 2 / p`. -/
theorem conjecture1At_iff (hα : 1 ≤ α) (hp : 0 < p) :
    Conjecture1At (2 / α) ↔ HardyBergman p α 1 := by
  have h2 : 2 / (2 / α) = α := by
    have : α ≠ 0 := by linarith
    field_simp
  rw [← forall_coeffNorm_le_iff hα hp 1]
  simp only [ENNReal.coe_one, ENNReal.one_rpow, one_mul, Conjecture1At, h2]
  refine ⟨fun h f hf ↦ h f hf.differentiableOn, fun h f hf ↦ ?_⟩
  rcases eq_top_or_lt_top (hardyNorm (ENNReal.ofReal (2 / α)) f) with htop | htop
  · rw [htop]
    exact le_top
  · exact h f ⟨hf, htop⟩

end ContractiveHardy
