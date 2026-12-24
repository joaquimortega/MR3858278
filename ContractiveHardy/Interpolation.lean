/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ContractiveHardy.LogConvex
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# Lemma 4 and Theorem 5

The inequality between `H²` and `A^{2α}_α` with the constant of the paper, for real `α ≥ 2`, by the
Riesz–Thorin theorem between the integers of Theorem 1, and the bound of this constant.

## Implementation notes

The weight of the Bergman norms is put into the operator, `a ↦ (∑ a_n z^n) (1 - |z|²)^{1/2}`, so
that the measure `μ` is the same at both ends and no interpolation with change of measure is needed.
-/

open MeasureTheory Metric Set Filter Topology AddCircle
open scoped ENNReal NNReal Real

public section

namespace ContractiveHardy

variable {f : ℂ → ℂ} {α p : ℝ}

/-- The function `z ↦ g(z) (1 - |z|²)^{1/2}`, which carries the weight of the Bergman norms. -/
private noncomputable def weighted (g : ℂ → ℂ) (z : ℂ) : ℂ := g z * (√(1 - ‖z‖ ^ 2) : ℝ)

/-- The weighted function is measurable for the Möbius invariant measure. -/
private lemma aestronglyMeasurable_weighted {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1)) :
    AEStronglyMeasurable (weighted g) mobiusMeasure := by
  refine AEStronglyMeasurable.mono_ac (withDensity_absolutelyContinuous _ _) ?_
  exact (hg.continuousOn.aestronglyMeasurable measurableSet_ball).mul
    (by fun_prop : Continuous fun z : ℂ ↦ ((√(1 - ‖z‖ ^ 2) : ℝ) : ℂ)).aestronglyMeasurable

/-- The Bergman norm `A^{2α}_α` is the `L^{2α}(μ)` norm of the weighted function. -/
private lemma bergmanNorm_eq_weighted (hα : 1 < α) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) :
    bergmanNorm (ENNReal.ofReal (2 * α)) α g =
      ENNReal.ofReal (α - 1) ^ (1 / (2 * α)) *
        eLpNorm (weighted g) (ENNReal.ofReal (2 * α)) mobiusMeasure := by
  have h2α : 0 < 2 * α := by linarith
  have hp0 : ENNReal.ofReal (2 * α) ≠ 0 := by simpa using h2α
  have hgm : AEStronglyMeasurable g mobiusMeasure :=
    AEStronglyMeasurable.mono_ac (withDensity_absolutelyContinuous _ _)
      (hg.continuousOn.aestronglyMeasurable measurableSet_ball)
  have hρ : Measurable fun z : ℂ ↦ ENNReal.ofReal ((α - 1) * (1 - ‖z‖ ^ 2) ^ α) :=
    (by fun_prop : Measurable fun z : ℂ ↦ (α - 1) * (1 - ‖z‖ ^ 2) ^ α).ennreal_ofReal
  rw [bergmanNorm_of_one_lt hα, bergmanMeasure,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
      (hgm.mono_ac (withDensity_absolutelyContinuous _ _)),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
      (aestronglyMeasurable_weighted hg),
    ENNReal.toReal_ofReal h2α.le, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ hρ
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  refine lintegral_congr_ae (ae_mem_ball_mobiusMeasure.mono fun z hz ↦ ?_)
  have hz' : 0 < 1 - ‖z‖ ^ 2 := by
    rw [mem_ball_zero_iff] at hz
    nlinarith [norm_nonneg z]
  have hw : ‖((√(1 - ‖z‖ ^ 2) : ℝ) : ℂ)‖ₑ ^ (2 * α) = ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α) := by
    rw [← ofReal_norm, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) h2α.le, Real.rpow_mul (Real.sqrt_nonneg _),
      Real.rpow_two, Real.sq_sqrt hz'.le]
  simp only [Pi.mul_apply, weighted, eNorm_mul]
  rw [ENNReal.mul_rpow_of_nonneg _ _ h2α.le, hw, ENNReal.ofReal_mul (by linarith)]
  ring

/-- `m - 1 ≠ 0` in `ℝ≥0` for an integer `m ≥ 2`. -/
private lemma natCast_sub_one_ne_zero {m : ℕ} (hm : 2 ≤ m) : (m : ℝ≥0) - 1 ≠ 0 :=
  (tsub_pos_of_lt (by exact_mod_cast hm)).ne'

/-- `theorem1` for `p = 2`, as a bound for the weighted function. -/
private lemma eLpNorm_weighted_le {m : ℕ} (hm : 2 ≤ m) {g : ℂ → ℂ} (hg : MemHardy 2 g) :
    eLpNorm (weighted g) (ENNReal.ofReal (2 * m)) mobiusMeasure ≤
      ↑(((m : ℝ≥0) - 1) ^ (-(1 / (2 * m)) : ℝ)) * hardyNorm 2 g := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 := theorem1 two_pos (show 1 ≤ m by lia) g (by simpa using hg)
  rw [bergmanNorm_eq_weighted (by linarith) hg.differentiableOn] at h1
  simp only [ENNReal.coe_one, ENNReal.one_rpow, one_mul, ENNReal.ofReal_ofNat] at h1
  have hc := natCast_sub_one_ne_zero hm
  have he : ENNReal.ofReal ((m : ℝ) - 1) = (((m : ℝ≥0) - 1 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.ofReal_sub _ zero_le_one]
    simp
  rw [he] at h1
  rw [ENNReal.coe_rpow_of_ne_zero hc, ENNReal.rpow_neg]
  exact (ENNReal.mul_le_iff_le_inv
    (ENNReal.rpow_pos (ENNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)) ENNReal.coe_ne_top).ne'
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top)).1 h1

/-- The power series with the coefficients `a`. -/
private noncomputable def series (a : ℕ → ℂ) (z : ℂ) : ℂ := ∑' n, a n * z ^ n

/-- The power series with bounded coefficients converges in the disc. -/
private lemma hasSum_series (a : SimpleFunc ℕ ℂ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n ↦ a n * z ^ n) (series a z) := by
  obtain ⟨M, hM⟩ := a.exists_forall_norm_le
  rw [mem_ball_zero_iff] at hz
  refine (Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left M)
    fun n ↦ ?_).hasSum
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (hM n) (by positivity)

/-- The sum of the power series is analytic in the disc. -/
private lemma differentiableOn_series (a : SimpleFunc ℕ ℂ) :
    DifferentiableOn ℂ (series a) (ball 0 1) :=
  differentiableOn_of_hasSum fun _ hz ↦ hasSum_series a hz

/-- The operator `a ↦ (∑ a_n z^n) (1 - |z|²)^{1/2}` on the simple functions of `ℕ`. -/
private noncomputable def seriesOp : SimpleFunc ℕ ℂ →ₗ[ℂ] (ℂ →ₘ[mobiusMeasure] ℂ) where
  toFun a := AEEqFun.mk (weighted (series a))
    (aestronglyMeasurable_weighted (differentiableOn_series a))
  map_add' a b := by
    rw [AEEqFun.mk_add_mk, AEEqFun.mk_eq_mk]
    filter_upwards [ae_mem_ball_mobiusMeasure] with z hz
    have h : series (a + b) z = series a z + series b z := by
      refine (hasSum_series (a + b) hz).unique ?_
      simpa [add_mul] using (hasSum_series a hz).add (hasSum_series b hz)
    simp [weighted, h, add_mul]
  map_smul' c a := by
    rw [RingHom.id_apply, AEEqFun.smul_mk, AEEqFun.mk_eq_mk]
    filter_upwards [ae_mem_ball_mobiusMeasure] with z hz
    have h : series (c • a) z = c * series a z := by
      refine (hasSum_series (c • a) hz).unique ?_
      simpa [mul_assoc] using (hasSum_series a hz).mul_left c
    simp [weighted, h, mul_assoc]

/-- The norm of the operator is that of the weighted power series. -/
private lemma eLpNorm_seriesOp (a : SimpleFunc ℕ ℂ) (q : ℝ≥0∞) :
    eLpNorm (seriesOp a) q mobiusMeasure = eLpNorm (weighted (series a)) q mobiusMeasure :=
  eLpNorm_congr_ae (AEEqFun.coeFn_mk _ _)

/-- The norm of `ℓ²` as a sum. -/
private lemma eLpNorm_two_count (a : ℕ → ℂ) :
    eLpNorm a 2 Measure.count = (∑' n, ENNReal.ofReal (‖a n‖ ^ 2)) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (measurable_of_countable a).aestronglyMeasurable, lintegral_count]
  simp [ENNReal.ofReal_pow]

/-- The endpoint bounds of the interpolation. -/
private lemma eLpNorm_seriesOp_le {m : ℕ} (hm : 2 ≤ m) (a : SimpleFunc ℕ ℂ) :
    eLpNorm (seriesOp a) (ENNReal.ofReal (2 * m)) mobiusMeasure ≤
      ↑(((m : ℝ≥0) - 1) ^ (-(1 / (2 * m)) : ℝ)) * eLpNorm a 2 Measure.count := by
  by_cases ha : eLpNorm a 2 Measure.count = ∞
  · have hc := natCast_sub_one_ne_zero hm
    rw [ha, ENNReal.mul_top (by simpa [NNReal.rpow_eq_zero_iff] using fun h ↦ absurd h hc)]
    exact le_top
  have hcoeff : ∀ n, taylorCoeff (series a) n = a n :=
    taylorCoeff_eq_of_hasSum fun _ hz ↦ hasSum_series a hz
  have hnorm : hardyNorm 2 (series a) = eLpNorm a 2 Measure.count := by
    rw [hardyNorm_two_eq_tsum (differentiableOn_series a), eLpNorm_two_count]
    simp only [hcoeff]
  rw [eLpNorm_seriesOp, ← hnorm]
  exact eLpNorm_weighted_le hm ⟨differentiableOn_series a, hnorm ▸ Ne.lt_top ha⟩

/-- Riesz–Thorin between the integers `k` and `k + 1`; `t = θ (k + 1) / (k + θ)`. -/
private lemma eLpNorm_seriesOp_interp {k : ℕ} (hk : 2 ≤ k) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (a : SimpleFunc ℕ ℂ) :
    eLpNorm (seriesOp a) (ENNReal.ofReal (2 * (k + θ))) mobiusMeasure ≤
      ↑((((k : ℝ≥0) - 1) ^ (-(1 / (2 * k)) : ℝ)) ^ (1 - θ * (k + 1) / (k + θ)) *
        ((((k + 1 : ℕ) : ℝ≥0) - 1) ^ (-(1 / (2 * (k + 1 : ℕ))) : ℝ)) ^ (θ * (k + 1) / (k + θ))) *
        eLpNorm a 2 Measure.count := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨h0, h1⟩ := hθ
  have hp : 0 < (k : ℝ) + θ := by linarith
  have ht : θ * (k + 1) / (k + θ) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, by rw [div_lt_one hp]; nlinarith⟩
  refine TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_ne_top (p₀ := 2) (p₁ := 2)
    (q₀ := ENNReal.ofReal (2 * k)) (q₁ := ENNReal.ofReal (2 * (k + 1 : ℕ))) ?_ ?_ ht ?_ ?_
    ENNReal.ofReal_ne_top (eLpNorm_seriesOp_le hk) (eLpNorm_seriesOp_le (by lia)) a
  · rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  · rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by push_cast; linarith)
  · rw [← add_mul, ← ENNReal.ofReal_add (by linarith [ht.2]) ht.1.le]; simp
  · push_cast
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_inv_of_pos (by positivity),
      ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by linarith [ht.2]),
      ← ENNReal.ofReal_mul ht.1.le, ← ENNReal.ofReal_add
        (mul_nonneg (by linarith [ht.2]) (by positivity)) (mul_nonneg ht.1.le (by positivity))]
    congr 1
    field_simp
    ring

/-- From the finite sequences to all of `H²`, by Fatou. -/
private lemma eLpNorm_weighted_le_of_seriesOp {q C : ℝ≥0∞}
    (h : ∀ a, eLpNorm (seriesOp a) q mobiusMeasure ≤ C * eLpNorm a 2 Measure.count)
    (hf : MemHardy 2 f) : eLpNorm (weighted f) q mobiusMeasure ≤ C * hardyNorm 2 f := by
  let a (N : ℕ) : SimpleFunc ℕ ℂ :=
    ⟨fun n ↦ if n < N then taylorCoeff f n else 0, fun _ ↦ .of_discrete,
      (((Finset.range N).finite_toSet.image (taylorCoeff f)).insert 0).subset <| by
        rintro _ ⟨n, rfl⟩
        dsimp only
        split_ifs with hn
        · exact .inr ⟨n, by simpa using hn, rfl⟩
        · exact .inl rfl⟩
  have ha (N n : ℕ) : a N n = if n < N then taylorCoeff f n else 0 := rfl
  have hle (N : ℕ) : eLpNorm (weighted (series (a N))) q mobiusMeasure ≤ C * hardyNorm 2 f := by
    rw [← eLpNorm_seriesOp]
    refine (h (a N)).trans (mul_le_mul_right ?_ C)
    rw [eLpNorm_two_count, hardyNorm_two_eq_tsum hf.differentiableOn]
    refine ENNReal.rpow_le_rpow (tsum_le_tsum fun n ↦ ?_) (by norm_num)
    rw [ha]
    split_ifs
    · exact le_rfl
    · simp
  have hlim : ∀ᵐ z ∂mobiusMeasure,
      Tendsto (fun N ↦ weighted (series (a N)) z) atTop (𝓝 (weighted f z)) := by
    filter_upwards [ae_mem_ball_mobiusMeasure] with z hz
    refine Tendsto.mul_const _ ?_
    refine (hasSum_taylorCoeff hf.differentiableOn hz).tendsto_sum_nat.congr fun N ↦ ?_
    refine (HasSum.unique ?_ (hasSum_series (a N) hz))
    have h0 : ∀ n ∉ Finset.range N, a N n * z ^ n = 0 := fun n hn ↦ by
      rw [ha, ite_eq_right (by simpa using hn), zero_mul]
    have h1 : ∑ n ∈ Finset.range N, a N n * z ^ n =
        ∑ n ∈ Finset.range N, taylorCoeff f n * z ^ n :=
      Finset.sum_congr rfl fun n hn ↦ by rw [ha, ite_eq_left (by simpa using hn)]
    exact h1 ▸ hasSum_sum_of_ne_finset_zero h0
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun N ↦ aestronglyMeasurable_weighted (differentiableOn_series (a N))) _
    (aestronglyMeasurable_weighted hf.differentiableOn) hlim).trans ?_
  exact liminf_le_of_frequently_le' (Frequently.of_forall hle)

/-- `interpConst α` with the integer and fractional parts of `α` named. -/
private lemma interpConst_eq {k : ℕ} {θ : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1) :
    interpConst (k + θ) = (k + θ - 1) / (((k : ℝ) - 1) ^ (1 - θ) * (k : ℝ) ^ θ) := by
  have h1 : ⌊(k : ℝ) + θ⌋ = k := by
    rw [Int.floor_eq_iff]
    push_cast
    exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have h2 : Int.fract ((k : ℝ) + θ) = θ := by
    rw [Int.fract, h1]
    push_cast
    ring
  rw [interpConst, h1, h2, Int.cast_natCast]

/-- The integer and fractional parts of `α ≥ 2`. -/
private lemma exists_nat_add_fract (hα : 2 ≤ α) :
    ∃ k : ℕ, ∃ θ ∈ Ico (0 : ℝ) 1, 2 ≤ k ∧ α = k + θ := by
  have h0 : 0 ≤ α := by linarith
  refine ⟨⌊α⌋₊, α - ⌊α⌋₊, ⟨?_, ?_⟩, Nat.le_floor (by simpa using hα), by ring⟩
  · linarith [Nat.floor_le h0]
  · linarith [Nat.lt_floor_add_one α]

/-- The constant of Lemma 4 is positive. -/
theorem interpConst_pos (hα : 2 ≤ α) : 0 < interpConst α := by
  obtain ⟨k, θ, hθ, hk, rfl⟩ := exists_nat_add_fract hα
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : (0 : ℝ) < k - 1 := by linarith
  rw [interpConst_eq hθ]
  exact div_pos (by linarith [hθ.1]) (by positivity)

/-- The constant of the interpolation is `interpConst^{1/(2α)}`. -/
private lemma rpow_mul_interp_eq {k : ℕ} (hk : 2 ≤ k) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    ENNReal.ofReal (k + θ - 1) ^ (1 / (2 * (k + θ))) *
      ↑((((k : ℝ≥0) - 1) ^ (-(1 / (2 * k)) : ℝ)) ^ (1 - θ * (k + 1) / (k + θ)) *
        ((((k + 1 : ℕ) : ℝ≥0) - 1) ^ (-(1 / (2 * (k + 1 : ℕ))) : ℝ)) ^ (θ * (k + 1) / (k + θ))) =
      ENNReal.ofReal (interpConst (k + θ) ^ (1 / (2 * (k + θ)))) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (0 : ℝ) < k - 1 := by linarith
  have hp : 0 < (k : ℝ) + θ := by linarith [hθ.1]
  have hn : 0 ≤ (k : ℝ) + θ - 1 := by linarith [hθ.1]
  have e1 : (((k : ℝ≥0) - 1 : ℝ≥0) : ℝ) = (k : ℝ) - 1 := by
    rw [NNReal.coe_sub (by exact_mod_cast (show 1 ≤ k by lia))]
    simp
  have e2 : (((k + 1 : ℕ) : ℝ≥0) - 1) = (k : ℝ≥0) := by simp
  rw [ENNReal.ofReal_rpow_of_nonneg hn (by positivity), ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [e2, NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_rpow, NNReal.coe_rpow, NNReal.coe_rpow, e1,
    NNReal.coe_natCast, ← Real.rpow_mul hk1.le, ← Real.rpow_mul (by positivity),
    interpConst_eq (Ioo_subset_Ico_self hθ),
    Real.div_rpow hn (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hk1.le, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ k),
    div_eq_mul_inv (((k : ℝ) + θ - 1) ^ _), mul_inv, ← Real.rpow_neg hk1.le,
    ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ k)]
  congr 3
  · field_simp
    ring
  · push_cast
    field_simp

/-- **Lemma 4.** -/
theorem lemma4 (hα : 2 ≤ α) (hf : MemHardy 2 f) :
    bergmanNorm (ENNReal.ofReal (2 * α)) α f ≤
      ENNReal.ofReal (interpConst α ^ (1 / (2 * α))) * hardyNorm 2 f := by
  obtain ⟨k, θ, hθ, hk, rfl⟩ := exists_nat_add_fract hα
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  rcases hθ.1.eq_or_lt with rfl | h0
  · have h1 := theorem1 two_pos (show 1 ≤ k by lia) f (by simpa using hf)
    have h2 : interpConst k = 1 := by
      have := interpConst_eq (k := k) (θ := 0) ⟨le_rfl, one_pos⟩
      rw [add_zero] at this
      rw [this, sub_zero, Real.rpow_one, Real.rpow_zero, mul_one, div_self (by linarith)]
    simpa [h2] using h1
  have hθ' : θ ∈ Ioo (0 : ℝ) 1 := ⟨h0, hθ.2⟩
  rw [bergmanNorm_eq_weighted (by linarith) hf.differentiableOn, ← rpow_mul_interp_eq hk hθ',
    mul_assoc]
  exact mul_le_mul_right
    (eLpNorm_weighted_le_of_seriesOp (eLpNorm_seriesOp_interp hk hθ') hf) _

/-- The limit (10). -/
theorem tendsto_interpConst : Tendsto interpConst atTop (𝓝 1) := by
  have hlow : Tendsto (fun α : ℝ ↦ 1 - α⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_inv_atTop_zero.const_sub (1 : ℝ)
  have hupp : Tendsto (fun α : ℝ ↦ 1 + (α - 2)⁻¹) atTop (𝓝 1) := by
    simpa [Function.comp_def, ← sub_eq_add_neg] using
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (-2 : ℝ)
        tendsto_id)).const_add (1 : ℝ)
  have hbounds : ∀ α : ℝ, 3 ≤ α → 1 - α⁻¹ ≤ interpConst α ∧ interpConst α ≤ 1 + (α - 2)⁻¹ := by
    intro α hα
    obtain ⟨k, θ, hθ, hk, rfl⟩ := exists_nat_add_fract (show 2 ≤ α by linarith)
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hk1 : (0 : ℝ) < k - 1 := by linarith
    have hθ1 : 0 ≤ 1 - θ := by linarith [hθ.2]
    have hD : 0 < ((k : ℝ) - 1) ^ (1 - θ) * (k : ℝ) ^ θ := by positivity
    have hDk : ((k : ℝ) - 1) ^ (1 - θ) * (k : ℝ) ^ θ ≤ k := by
      calc _ ≤ (k : ℝ) ^ (1 - θ) * (k : ℝ) ^ θ := by gcongr; linarith
        _ = k := by rw [← Real.rpow_add (by positivity), sub_add_cancel, Real.rpow_one]
    have hkD : (k : ℝ) - 1 ≤ ((k : ℝ) - 1) ^ (1 - θ) * (k : ℝ) ^ θ := by
      calc (k : ℝ) - 1 = ((k : ℝ) - 1) ^ (1 - θ) * ((k : ℝ) - 1) ^ θ := by
            rw [← Real.rpow_add hk1, sub_add_cancel, Real.rpow_one]
        _ ≤ _ := by gcongr <;> linarith [hθ.1]
    have hn : 0 ≤ (k : ℝ) + θ - 1 := by linarith [hθ.1]
    have h2 : 0 < (k : ℝ) + θ - 2 := by linarith [hθ.1]
    rw [interpConst_eq hθ]
    constructor
    · refine le_trans ?_ (div_le_div_of_nonneg_left hn hD hDk)
      have h3 : 0 < (k : ℝ) + θ := by linarith
      rw [inv_eq_one_div, one_sub_div h3.ne', div_le_div_iff₀ h3 (by positivity)]
      exact mul_le_mul_of_nonneg_left (by linarith [hθ.1]) hn
    · refine (div_le_div_of_nonneg_left hn hk1 hkD).trans ?_
      rw [inv_eq_one_div, one_add_div h2.ne', div_le_div_iff₀ hk1 h2]
      nlinarith [hθ.2]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp
    ((eventually_ge_atTop 3).mono fun α hα ↦ (hbounds α hα).1)
    ((eventually_ge_atTop 3).mono fun α hα ↦ (hbounds α hα).2)

/-- `k log (k / (k - 1)) ≥ 1`. -/
private lemma one_le_mul_log_sub_log {k : ℝ} (hk : 1 < k) :
    1 ≤ k * (Real.log k - Real.log (k - 1)) := by
  have hk1 : 0 < k - 1 := by linarith
  have hk0 : 0 < k := by linarith
  have := Real.one_sub_inv_le_log_of_pos (div_pos hk0 hk1)
  rw [inv_div, Real.log_div hk0.ne' hk1.ne', one_sub_div hk0.ne', sub_sub_cancel,
    div_le_iff₀ hk0] at this
  linarith

/-- `k log (k / (k - 1))` decreases in `k ≥ 2`; its value at `k = 2` is `2 log 2`. -/
private lemma mul_log_sub_log_le {k : ℝ} (hk : 2 ≤ k) :
    k * (Real.log k - Real.log (k - 1)) ≤ 2 * Real.log 2 := by
  have hderiv : ∀ x : ℝ, 2 ≤ x → HasDerivAt (fun x ↦ x * (Real.log x - Real.log (x - 1)))
      (1 * (Real.log x - Real.log (x - 1)) + x * (x⁻¹ - 1 / (x - 1))) x := fun x hx ↦
    (hasDerivAt_id x).mul ((Real.hasDerivAt_log (by linarith)).sub
      (((hasDerivAt_id x).sub_const 1).log (show x - 1 ≠ 0 by linarith)))
  have hanti : AntitoneOn (fun x : ℝ ↦ x * (Real.log x - Real.log (x - 1))) (Ici 2) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 2)
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv x (interior_subset hx)).hasDerivWithinAt) fun x hx ↦ ?_
    have hx2 : (2 : ℝ) ≤ x := interior_subset hx
    have hx0 : (0 : ℝ) < x := by linarith
    have hx1 : (0 : ℝ) < x - 1 := by linarith
    have h := Real.log_le_sub_one_of_pos (div_pos hx0 hx1)
    rw [Real.log_div hx0.ne' hx1.ne'] at h
    have e : x * (x⁻¹ - 1 / (x - 1)) = -(x / (x - 1) - 1) := by
      field_simp
      ring
    linarith
  have h := hanti self_mem_Ici hk hk
  norm_num at h
  exact h

/-- The bound of the constant of Lemma 4 in the proof of Theorem 5. -/
theorem interpConst_le (hα : 2 ≤ α) : interpConst α ≤ 2 / (Real.exp 1 * Real.log 2) := by
  have hc := interpConst_pos hα
  obtain ⟨k, θ, hθ, hk, rfl⟩ := exists_nat_add_fract hα
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (0 : ℝ) < k - 1 := by linarith
  have hk0 : (0 : ℝ) < k := by linarith
  set β := Real.log k - Real.log (k - 1) with hβ
  set u := (k : ℝ) * β with hu
  have hu1 : 1 ≤ u := one_le_mul_log_sub_log (by linarith)
  have hβ0 : 0 < β := pos_of_mul_pos_right (one_pos.trans_le hu1) hk0.le
  have hu2 : u ≤ 2 * Real.log 2 := mul_log_sub_log_le hk'
  -- the bound of the logarithm
  have hn : 0 < (k : ℝ) + θ - 1 := by linarith [hθ.1]
  have hlog : Real.log (interpConst (k + θ)) ≤ u - Real.log u - 1 := by
    have h1 := Real.log_le_sub_one_of_pos (mul_pos hβ0 hn)
    rw [Real.log_mul hβ0.ne' hn.ne'] at h1
    rw [interpConst_eq hθ, Real.log_div hn.ne' (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_rpow hk1, Real.log_rpow hk0,
      hu, Real.log_mul hk0.ne' hβ0.ne']
    have e : Real.log (k - 1) = Real.log k - β := by rw [hβ]; ring
    rw [e]
    linear_combination h1
  have hmono : u - Real.log u - 1 ≤ 2 * Real.log 2 - Real.log (2 * Real.log 2) - 1 := by
    have hu0 : 0 < u := by linarith
    have hv0 : 0 < 2 * Real.log 2 := by linarith
    have h := Real.log_le_sub_one_of_pos (div_pos hv0 hu0)
    rw [Real.log_div hv0.ne' hu0.ne'] at h
    have : 2 * Real.log 2 / u - 1 ≤ 2 * Real.log 2 - u := by
      rw [div_sub_one hu0.ne', div_le_iff₀ hu0]
      nlinarith
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hval : Real.log (2 / (Real.exp 1 * Real.log 2)) =
      2 * Real.log 2 - Real.log (2 * Real.log 2) - 1 := by
    rw [Real.log_div two_ne_zero (by positivity), Real.log_mul (Real.exp_ne_zero 1) hlog2.ne',
      Real.log_exp, Real.log_mul two_ne_zero hlog2.ne']
    ring
  exact (Real.log_le_log_iff hc (by positivity)).1 (hlog.trans (hmono.trans hval.ge))

/-- Lemma 4 in terms of the coefficients, as in the proof of Theorem 5; `p = 2 / α`. -/
theorem coeffNorm_le_interpConst (hα : 2 ≤ α) (hf : DifferentiableOn ℂ f (ball 0 1)) :
    coeffNorm α f ≤
      ENNReal.ofReal (√(interpConst α)) * hardyNorm (ENNReal.ofReal (2 / α)) f := by
  have hc := interpConst_pos hα
  have hα0 : 0 < α := by linarith
  by_cases htop : hardyNorm (ENNReal.ofReal (2 / α)) f = ∞
  · rw [htop, ENNReal.mul_top (by simpa using Real.sqrt_pos.2 hc)]
    exact le_top
  set C : ℝ≥0 := (interpConst α ^ (1 / (2 * α))).toNNReal
  have hCα : (C : ℝ≥0∞) ^ α = ENNReal.ofReal (√(interpConst α)) := by
    change ENNReal.ofReal (interpConst α ^ (1 / (2 * α))) ^ α = _
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hα0.le, ← Real.rpow_mul hc.le,
      Real.sqrt_eq_rpow]
    congr 2
    field_simp
  have hB : HardyBergman 2 α C := fun g hg ↦ by
    have h := lemma4 hα (show MemHardy 2 g by simpa using hg)
    rw [div_self two_ne_zero, ENNReal.rpow_one, ENNReal.ofReal_ofNat]
    exact h
  rw [← hCα]
  exact (forall_coeffNorm_le_iff (by linarith) two_pos C).2 hB f ⟨hf, Ne.lt_top htop⟩

/-- **Theorem 5.** -/
theorem theorem5 (hp : 0 < p) (hp1 : p < 1) (hf : DifferentiableOn ℂ f (ball 0 1)) :
    coeffNorm (2 / p) f ≤
      ENNReal.ofReal (√(2 / (Real.exp 1 * Real.log 2))) * hardyNorm (ENNReal.ofReal p) f := by
  have hα : 2 ≤ 2 / p := by
    rw [le_div_iff₀ hp]
    linarith
  have h := coeffNorm_le_interpConst hα hf
  rw [div_div_cancel₀ two_ne_zero] at h
  refine h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  exact Real.sqrt_le_sqrt (interpConst_le hα)

/-- The decimals of the constant of Theorem 5: `C = 1.030279…`. -/
theorem theorem5_const : 1.030279 < √(2 / (Real.exp 1 * Real.log 2)) ∧
    √(2 / (Real.exp 1 * Real.log 2)) < 1.030280 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have h3 := Real.log_two_gt_d9
  have h4 := Real.log_two_lt_d9
  constructor
  · apply Real.lt_sqrt_of_sq_lt
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  · rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ (by positivity)]
    nlinarith

end ContractiveHardy
