/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ContractiveHardy.Riesz.Contractive
public import ContractiveHardy.WeakType.Maximal
import TauCeti.Analysis.Complex.JensenFormula
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Circle.Haar
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# The endpoint `r = 1` of Conjecture 4

The theorem of Kolmogorov (20), the limit (21) of the norms of `H^q` as `q → 0⁺`, and the
inequality (19) between the geometric mean of `|P f|` and the norm of `f` in `L¹(𝕋)`.

## Implementation notes

* The proof of (20) is adapted from `ReverseCarleson/Model/Kolmogorov.lean` of the project MR3240999
  (https://github.com/joaquimortega/MR3240999). For `v ≥ 0` the function `P v` has positive real
  part, so it is not necessary to subtract `v̂(0) / 2`.
* (19) is proved for every `f ∈ L¹(𝕋)` with `P f ∈ H¹`; in the paper it is part of Conjecture 4.
  The outer function of the proof is `exp (2 P u - ∫ u)` with `u = log |P f|`.
* In (21) the paper prints `q → 0⁻`; it is `q → 0⁺`.
-/

open MeasureTheory Metric Set Filter Topology AddCircle
open scoped ENNReal NNReal Real

public section

namespace ContractiveHardy

variable {f : UnitAddCircle → ℂ}

/-! ### Kolmogorov's theorem -/

/-- The Riesz projection of a nonnegative function of positive mass has positive real part. -/
private lemma re_rieszProj_pos {v : UnitAddCircle → ℝ} (hv : Integrable v haarAddCircle)
    (hv0 : ∀ t, 0 ≤ v t) (hpos : 0 < ∫ t, v t ∂haarAddCircle) {z : ℂ} (hz : ‖z‖ < 1) :
    0 < (rieszProj (fun t ↦ (v t : ℂ)) z).re := by
  have h : 0 ≤ poissonInt v z :=
    integral_nonneg fun s ↦ mul_nonneg (poissonKernel_circle_nonneg hz s) (hv0 s)
  rw [poissonInt_eq hv hz] at h
  linarith

/-- For `g` holomorphic in the disc with positive real part, the means of `|g| ^ q`, `0 < q < 1`,
are bounded by `Re (g 0 ^ q) / cos (q π / 2)`. -/
private lemma circleAverage_norm_rpow_le_of_re_pos {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hre : ∀ z ∈ ball (0 : ℂ) 1, 0 < (g z).re) {q : ℝ}
    (hq : q ∈ Ioo (0 : ℝ) 1) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    Real.circleAverage (fun z ↦ ‖g z‖ ^ q) 0 ρ
      ≤ (g 0 ^ (q : ℂ)).re / Real.cos (q * π / 2) := by
  have hcos : 0 < Real.cos (q * π / 2) := Real.cos_pos_of_mem_Ioo
    ⟨by nlinarith [hq.1, Real.pi_pos], by nlinarith [hq.2, Real.pi_pos]⟩
  have hsub : closedBall (0 : ℂ) |ρ| ⊆ ball 0 1 :=
    closedBall_subset_ball (by rw [abs_of_pos hρ.1]; exact hρ.2)
  have hpow : DifferentiableOn ℂ (fun z ↦ g z ^ (q : ℂ)) (ball 0 1) :=
    hg.cpow_const fun z hz ↦ Or.inl (hre z hz)
  have hpowc : ContinuousOn (fun z ↦ g z ^ (q : ℂ)) (sphere 0 |ρ|) :=
    hpow.continuousOn.mono (sphere_subset_closedBall.trans hsub)
  have hle : ∀ z ∈ sphere (0 : ℂ) |ρ|,
      ‖g z‖ ^ q ≤ (Real.cos (q * π / 2))⁻¹ • (g z ^ (q : ℂ)).re := by
    intro z hz
    have hz1 := hsub (sphere_subset_closedBall hz)
    have harg : |Complex.arg (g z)| ≤ π / 2 := Complex.abs_arg_le_pi_div_two_iff.2 (hre z hz1).le
    have hc : Real.cos (q * π / 2) ≤ Real.cos (Complex.arg (g z) * q) := by
      rw [← Real.cos_abs (Complex.arg (g z) * q), abs_mul, abs_of_pos hq.1]
      refine Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg (abs_nonneg _) hq.1.le) ?_ ?_
      · nlinarith [hq.2, Real.pi_pos]
      · nlinarith [mul_le_mul_of_nonneg_right harg hq.1.le]
    rw [smul_eq_mul, Complex.cpow_ofReal_re, ← div_eq_inv_mul, le_div_iff₀ hcos]
    exact mul_le_mul_of_nonneg_left hc (Real.rpow_nonneg (norm_nonneg _) _)
  have hre_avg : Real.circleAverage (fun z ↦ (g z ^ (q : ℂ)).re) 0 ρ = (g 0 ^ (q : ℂ)).re := by
    have h := Complex.reCLM.circleAverage_comp_comm (f := fun z ↦ g z ^ (q : ℂ)) (c := 0)
      (R := ρ) hpowc.circleIntegrable'
    simp only [Function.comp_def, Complex.reCLM_apply] at h
    rw [h, ((hpow.mono hsub).diffContOnCl_ball subset_rfl).circleAverage]
  have hnc : ContinuousOn (fun z ↦ ‖g z‖ ^ q) (sphere 0 |ρ|) :=
    (hg.continuousOn.mono (sphere_subset_closedBall.trans hsub)).norm.rpow_const
      fun _ _ ↦ Or.inr hq.1.le
  have hrc : ContinuousOn (fun z ↦ (Real.cos (q * π / 2))⁻¹ • (g z ^ (q : ℂ)).re)
      (sphere 0 |ρ|) :=
    continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hpowc)
  refine (Real.circleAverage_mono hnc.circleIntegrable' hrc.circleIntegrable' hle).trans_eq ?_
  rw [Real.circleAverage_fun_smul, hre_avg, smul_eq_mul, inv_mul_eq_div]

/-- Kolmogorov's inequality for a nonnegative function. -/
private lemma integral_norm_rieszProj_le_of_nonneg {v : UnitAddCircle → ℝ}
    (hv : Integrable v haarAddCircle) (hv0 : ∀ t, 0 ≤ v t) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    ∫ t : UnitAddCircle, ‖rieszProj (fun s ↦ (v s : ℂ)) (ρ * toCircle t)‖ ^ q ∂haarAddCircle
      ≤ (∫ t, v t ∂haarAddCircle) ^ q / Real.cos (q * π / 2) := by
  have hvc : Integrable (fun s ↦ (v s : ℂ)) haarAddCircle := hv.ofReal
  have hI0 : 0 ≤ ∫ t, v t ∂haarAddCircle := integral_nonneg hv0
  rcases hI0.eq_or_lt with h0 | hpos
  · have hg0 (t : UnitAddCircle) : rieszProj (fun s ↦ (v s : ℂ)) (ρ * toCircle t) = 0 := by
      rw [rieszProj_eq_integral hvc (mem_ball_zero_iff.1
        (mul_toCircle_mem_ball (Ioo_subset_Ico_self hρ) t))]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [(integral_eq_zero_iff_of_nonneg hv0 hv).1 h0.symm] with s hs
      simp [hs]
    simp [hg0, Real.zero_rpow hq.1.ne', ← h0]
  rw [← circleAverage_eq_integral_toCircle (fun z ↦ ‖rieszProj (fun s ↦ (v s : ℂ)) z‖ ^ q)]
  refine (circleAverage_norm_rpow_le_of_re_pos (differentiableOn_rieszProj hvc)
    (fun z hz ↦ re_rieszProj_pos hv hv0 hpos (mem_ball_zero_iff.1 hz)) hq hρ).trans_eq ?_
  rw [show rieszProj (fun s ↦ (v s : ℂ)) 0 = ((∫ t, v t ∂haarAddCircle : ℝ) : ℂ) from
    (rieszProj_zero _).trans integral_ofReal, ← Complex.ofReal_cpow hI0, Complex.ofReal_re]

/-- For `q ≤ 1` the integral of `|P f|^q` on a circle is subadditive in `f`. -/
private lemma integral_norm_rieszProj_add_le {g : UnitAddCircle → ℂ}
    (hf : Integrable f haarAddCircle) (hg : Integrable g haarAddCircle) {q : ℝ}
    (hq : q ∈ Ioo (0 : ℝ) 1) {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    ∫ t : UnitAddCircle, ‖rieszProj (f + g) (ρ * toCircle t)‖ ^ q ∂haarAddCircle ≤
      ∫ t : UnitAddCircle, ‖rieszProj f (ρ * toCircle t)‖ ^ q ∂haarAddCircle +
        ∫ t : UnitAddCircle, ‖rieszProj g (ρ * toCircle t)‖ ^ q ∂haarAddCircle := by
  have hi {w : UnitAddCircle → ℂ} (hw : Integrable w haarAddCircle) :
      Integrable (fun t : UnitAddCircle ↦ ‖rieszProj w (ρ * toCircle t)‖ ^ q) haarAddCircle :=
    ((continuous_comp_mul_toCircle (differentiableOn_rieszProj hw).continuousOn hρ).norm.rpow_const
      fun _ ↦ Or.inr hq.1.le).integrable_of_compactSpace
  rw [← integral_add (hi hf) (hi hg)]
  refine integral_mono (hi (hf.add hg)) ((hi hf).fun_add (hi hg)) fun t ↦ ?_
  simp only [rieszProj_add hf hg (mem_ball_zero_iff.1 (mul_toCircle_mem_ball hρ t))]
  exact (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hq.1.le).trans
    (Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) hq.1.le hq.2.le)

/-- The integral of `|P f|^q` on a circle does not change if `f` is multiplied by a unimodular
constant. -/
private lemma integral_norm_rieszProj_smul {c : ℂ} (hc : ‖c‖ = 1) (f : UnitAddCircle → ℂ)
    (q ρ : ℝ) :
    ∫ t : UnitAddCircle, ‖rieszProj (c • f) (ρ * toCircle t)‖ ^ q ∂haarAddCircle =
      ∫ t : UnitAddCircle, ‖rieszProj f (ρ * toCircle t)‖ ^ q ∂haarAddCircle := by
  simp only [rieszProj_smul, norm_mul, hc, one_mul]

/-- Kolmogorov's inequality for a real function, by the decomposition in positive and negative
part. -/
private lemma integral_norm_rieszProj_ofReal_le {v : UnitAddCircle → ℝ}
    (hv : Integrable v haarAddCircle) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    ∫ t : UnitAddCircle, ‖rieszProj (fun s ↦ (v s : ℂ)) (ρ * toCircle t)‖ ^ q ∂haarAddCircle
      ≤ 2 * ((∫ t, ‖v t‖ ∂haarAddCircle) ^ q / Real.cos (q * π / 2)) := by
  have hcos : 0 < Real.cos (q * π / 2) := Real.cos_pos_of_mem_Ioo
    ⟨by nlinarith [hq.1, Real.pi_pos], by nlinarith [hq.2, Real.pi_pos]⟩
  have hbound {w : UnitAddCircle → ℝ} (hw : Integrable w haarAddCircle)
      (hwv : ∀ t, w t ≤ ‖v t‖) : ∫ t : UnitAddCircle, ‖rieszProj (fun s ↦ ((max (w s) 0 : ℝ) : ℂ))
        (ρ * toCircle t)‖ ^ q ∂haarAddCircle ≤
      (∫ t, ‖v t‖ ∂haarAddCircle) ^ q / Real.cos (q * π / 2) := by
    refine (integral_norm_rieszProj_le_of_nonneg hw.pos_part (fun t ↦ le_max_right _ _) hq
      hρ).trans (div_le_div_of_nonneg_right (Real.rpow_le_rpow
        (integral_nonneg fun t ↦ le_max_right _ _) (integral_mono hw.pos_part hv.norm fun t ↦
          max_le (hwv t) (norm_nonneg _)) hq.1.le) hcos.le)
  have e : (fun s ↦ (v s : ℂ)) = (fun s ↦ ((max (v s) 0 : ℝ) : ℂ)) +
      (-1 : ℂ) • fun s ↦ ((max (-v s) 0 : ℝ) : ℂ) := by
    funext s
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul, ← sub_eq_add_neg,
      ← Complex.ofReal_sub, max_zero_sub_max_neg_zero_eq_self]
  have hn : Integrable (fun s ↦ ((max (-v s) 0 : ℝ) : ℂ)) haarAddCircle := hv.neg_part.ofReal
  rw [e, two_mul]
  refine (integral_norm_rieszProj_add_le hv.pos_part.ofReal (hn.smul (-1 : ℂ)) hq
    (Ioo_subset_Ico_self hρ)).trans (add_le_add (hbound hv fun t ↦ le_abs_self _) ?_)
  rw [integral_norm_rieszProj_smul (by simp)]
  exact hbound hv.neg fun t ↦ neg_le_abs _

/-- Kolmogorov's inequality on the circle of radius `ρ`. -/
private lemma integral_norm_rieszProj_rpow_le (hf : Integrable f haarAddCircle) {q : ℝ}
    (hq : q ∈ Ioo (0 : ℝ) 1) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    ∫ t : UnitAddCircle, ‖rieszProj f (ρ * toCircle t)‖ ^ q ∂haarAddCircle
      ≤ 4 / Real.cos (q * π / 2) * (∫ t, ‖f t‖ ∂haarAddCircle) ^ q := by
  have hcos : 0 < Real.cos (q * π / 2) := Real.cos_pos_of_mem_Ioo
    ⟨by nlinarith [hq.1, Real.pi_pos], by nlinarith [hq.2, Real.pi_pos]⟩
  have hbound {w : UnitAddCircle → ℝ} (hw : Integrable w haarAddCircle) (h : ∀ t, ‖w t‖ ≤ ‖f t‖) :
      ∫ t : UnitAddCircle, ‖rieszProj (fun s ↦ (w s : ℂ)) (ρ * toCircle t)‖ ^ q ∂haarAddCircle ≤
        2 * ((∫ t, ‖f t‖ ∂haarAddCircle) ^ q / Real.cos (q * π / 2)) := by
    refine (integral_norm_rieszProj_ofReal_le hw hq hρ).trans ?_
    gcongr
    · exact hq.1.le
    · exact hw.norm
    · exact hf.norm
    · exact h
  have hre : Integrable (fun t ↦ (f t).re) haarAddCircle := hf.re
  have him : Integrable (fun t ↦ (f t).im) haarAddCircle := hf.im
  have e : f = (fun t ↦ ((f t).re : ℂ)) + Complex.I • fun t ↦ ((f t).im : ℂ) := by
    funext t
    simp [mul_comm Complex.I]
  calc ∫ t : UnitAddCircle, ‖rieszProj f (ρ * toCircle t)‖ ^ q ∂haarAddCircle
      ≤ 2 * ((∫ t, ‖f t‖ ∂haarAddCircle) ^ q / Real.cos (q * π / 2)) +
        2 * ((∫ t, ‖f t‖ ∂haarAddCircle) ^ q / Real.cos (q * π / 2)) := by
        conv_lhs => rw [e]
        have h := integral_norm_rieszProj_add_le hre.ofReal (him.ofReal.smul Complex.I) hq
          (Ioo_subset_Ico_self hρ)
        refine h.trans (add_le_add (hbound hre fun t ↦ Complex.abs_re_le_norm _) ?_)
        exact (integral_norm_rieszProj_smul Complex.norm_I _ q ρ).trans_le
          (hbound him fun t ↦ Complex.abs_im_le_norm _)
    _ = 4 / Real.cos (q * π / 2) * (∫ t, ‖f t‖ ∂haarAddCircle) ^ q := by ring

/-- The constant of (20) for `q ≥ 1 / 2`. -/
private lemma rpow_inv_four_div_le {q : ℝ} (hq : 1 / 2 ≤ q) (hq1 : q < 1) :
    (4 / (1 - q)) ^ (1 / q) ≤ 48 / (1 - q) := by
  obtain ⟨x, rfl⟩ : ∃ x, q = 1 - x := ⟨1 - q, by ring⟩
  rw [sub_sub_cancel]
  have hx0 : 0 < x := by linarith
  have hq0 : 0 < 1 - x := by linarith
  have h1 : (4 : ℝ) ^ (1 / (1 - x)) ≤ 16 := by
    refine (Real.rpow_le_rpow_of_exponent_le (z := 2) (by norm_num) ?_).trans (by norm_num)
    rw [div_le_iff₀ hq0]
    linarith
  have h2 : (x⁻¹) ^ (1 / (1 - x)) ≤ x⁻¹ * 3 := by
    rw [show 1 / (1 - x) = 1 + x / (1 - x) by field_simp; ring,
      Real.rpow_add (inv_pos.2 hx0), Real.rpow_one]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hx0.le)
    calc (x⁻¹) ^ (x / (1 - x)) ≤ Real.exp (x⁻¹ - 1) ^ (x / (1 - x)) :=
          Real.rpow_le_rpow (inv_nonneg.2 hx0.le) (by linarith [Real.add_one_le_exp (x⁻¹ - 1)])
            (div_nonneg hx0.le hq0.le)
      _ = Real.exp 1 := by
          rw [← Real.exp_mul]
          congr 1
          field_simp
      _ ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  rw [div_eq_mul_inv (4 : ℝ), Real.mul_rpow (by norm_num) (inv_nonneg.2 hx0.le)]
  refine (mul_le_mul h1 h2 (by positivity) (by norm_num)).trans_eq ?_
  ring

/-- Kolmogorov's theorem for `1 / 2 ≤ q < 1`. -/
private lemma hardyNorm_rieszProj_le_of_half_le (hf : Integrable f haarAddCircle) {q : ℝ}
    (hq : 1 / 2 ≤ q) (hq1 : q < 1) :
    hardyNorm (ENNReal.ofReal q) (rieszProj f) ≤
      ENNReal.ofReal (48 / (1 - q)) * eLpNorm f 1 haarAddCircle := by
  have hq0 : 0 < q := by linarith
  have hqm : q ∈ Ioo (0 : ℝ) 1 := ⟨hq0, hq1⟩
  set N := ∫ t, ‖f t‖ ∂haarAddCircle with hN
  have hN0 : 0 ≤ N := integral_nonneg fun _ ↦ norm_nonneg _
  have h1q : 0 < 1 - q := by linarith
  have hcos : 1 - q ≤ Real.cos (q * π / 2) := by
    have h := Real.mul_le_sin (x := (1 - q) * π / 2) (by positivity)
      (by nlinarith [Real.pi_pos])
    have e : 2 / π * ((1 - q) * π / 2) = 1 - q := by
      have := Real.pi_ne_zero
      field_simp
    rwa [e, show (1 - q) * π / 2 = π / 2 - q * π / 2 by ring, Real.sin_pi_div_two_sub] at h
  refine iSup₂_le fun ρ hρ ↦ ?_
  have hc : ContinuousOn (rieszProj f) (sphere 0 |ρ|) :=
    (differentiableOn_rieszProj hf).continuousOn.mono (sphere_subset_closedBall.trans
      (closedBall_subset_ball (by rw [abs_of_pos hρ.1]; exact hρ.2)))
  rw [eLpNorm_circle_eq hq0 hc, hf.eLpNorm_one_eq_ofReal_integral_norm,
    ← ENNReal.ofReal_mul (div_nonneg (by norm_num) h1q.le), ← hN]
  have havg : Real.circleAverage (fun z ↦ ‖rieszProj f z‖ ^ q) 0 ρ ≤ 4 / (1 - q) * N ^ q := by
    rw [circleAverage_eq_integral_toCircle (fun z ↦ ‖rieszProj f z‖ ^ q)]
    refine (integral_norm_rieszProj_rpow_le hf hqm hρ).trans ?_
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) h1q hcos)
      (Real.rpow_nonneg hN0 _)
  have havg0 : 0 ≤ Real.circleAverage (fun z ↦ ‖rieszProj f z‖ ^ q) 0 ρ := by
    rw [circleAverage_eq_integral_toCircle (fun z ↦ ‖rieszProj f z‖ ^ q)]
    exact integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [ENNReal.ofReal_rpow_of_nonneg havg0 (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow havg0 havg (by positivity)).trans ?_)
  rw [Real.mul_rpow (div_nonneg (by norm_num) h1q.le) (Real.rpow_nonneg hN0 _),
    ← Real.rpow_mul hN0, mul_one_div_cancel hq0.ne', Real.rpow_one]
  exact mul_le_mul_of_nonneg_right (rpow_inv_four_div_le hq hq1) hN0

/-- **Kolmogorov's theorem** (20). -/
theorem exists_hardyNorm_rieszProj_le : ∃ C : ℝ, 1 ≤ C ∧ ∀ q ∈ Ioo (0 : ℝ) 1,
    ∀ f : UnitAddCircle → ℂ, Integrable f haarAddCircle →
      hardyNorm (ENNReal.ofReal q) (rieszProj f) ≤
        ENNReal.ofReal (C / (1 - q)) * eLpNorm f 1 haarAddCircle := by
  refine ⟨96, by norm_num, fun q hq f hf ↦ ?_⟩
  have h1q : 0 < 1 - q := by linarith [hq.2]
  rcases le_or_gt (1 / 2) q with h | h
  · refine (hardyNorm_rieszProj_le_of_half_le hf h hq.2).trans (mul_le_mul' ?_ le_rfl)
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by norm_num) h1q.le)
  · refine (hardyNorm_mono_exponent (ENNReal.ofReal_le_ofReal h.le) _).trans ?_
    refine (hardyNorm_rieszProj_le_of_half_le hf le_rfl (by norm_num)).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    rw [le_div_iff₀ h1q]
    linarith [hq.1]

/-! ### The logarithm of the radial limits -/

/-- The radial limits of a function that vanishes in the disc are zero. -/
private lemma radialLimit_eq_zero {g : ℂ → ℂ} (h : EqOn g 0 (ball 0 1)) (t : UnitAddCircle) :
    radialLimit g t = 0 := by
  refine (tendsto_const_nhds.congr' ?_).limUnder_eq
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  exact (h (mul_toCircle_mem_ball (Ioo_subset_Ico_self hr) t)).symm

/-- If `x n → 0⁺`, then `-log (x n) → ∞`. -/
private lemma tendsto_ofReal_neg_log_top {x : ℕ → ℝ} (hx : ∀ n, 0 < x n)
    (h : Tendsto x atTop (𝓝 0)) :
    Tendsto (fun n ↦ ENNReal.ofReal (-Real.log (x n))) atTop (𝓝 ∞) :=
  ENNReal.tendsto_ofReal_atTop.comp (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.2 ⟨h, Eventually.of_forall hx⟩)))

/-- A bound of the negative part by a bound of the positive part and of the integral. -/
private lemma lintegral_ofReal_neg_le {u : UnitAddCircle → ℝ} (hu : Integrable u haarAddCircle)
    {M : ℝ≥0∞} {L : ℝ} (hM : ∫⁻ t, ENNReal.ofReal (u t) ∂haarAddCircle ≤ M)
    (hL : L ≤ ∫ t, u t ∂haarAddCircle) :
    ∫⁻ t, ENNReal.ofReal (-u t) ∂haarAddCircle ≤ M + ENNReal.ofReal (-L) := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hu] at hL
  rw [← ENNReal.ofReal_toReal (a := ∫⁻ t, ENNReal.ofReal (-u t) ∂haarAddCircle)
    hu.neg.lintegral_lt_top.ne]
  refine (ENNReal.ofReal_le_ofReal (q := (∫⁻ t, ENNReal.ofReal (u t) ∂haarAddCircle).toReal + -L)
    (by linarith)).trans (ENNReal.ofReal_add_le.trans (add_le_add_left ?_ _))
  exact ENNReal.ofReal_toReal_le.trans hM

/-- `log |x| ≤ |x| ^ q / q`, in `[0, ∞]`. -/
private lemma ofReal_log_norm_le {q : ℝ} (hq : 0 < q) (x : ℂ) :
    ENNReal.ofReal (Real.log ‖x‖) ≤ ‖x‖ₑ ^ q * ENNReal.ofReal q⁻¹ := by
  refine (ENNReal.ofReal_le_ofReal (Real.log_le_rpow_div (norm_nonneg x) hq)).trans_eq ?_
  rw [div_eq_mul_inv, ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
    ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le, ofReal_norm]

/-- The negative parts of `log ‖g‖` have bounded integrals on the circles without zeros of radius
at least `1 / 2`, by Jensen's formula. -/
private lemma exists_lintegral_neg_log_le {g : ℂ → ℂ} {q : ℝ} (hq : 0 < q)
    (hg : MemHardy (ENNReal.ofReal q) g) : ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ ρ ∈ Ico (1 / 2 : ℝ) 1,
      (∀ t : UnitAddCircle, g (ρ * toCircle t) ≠ 0) →
        ∫⁻ t : UnitAddCircle, ENNReal.ofReal (-Real.log ‖g (ρ * toCircle t)‖) ∂haarAddCircle ≤
          K := by
  have hd := hg.differentiableOn
  obtain ⟨L, hL⟩ := (hd.analyticOnNhd isOpen_ball).exists_forall_le_circleAverage_log_norm
    (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨hardyNorm (ENNReal.ofReal q) g ^ q * ENNReal.ofReal q⁻¹ + ENNReal.ofReal (-L),
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq.le
      hg.hardyNorm_lt_top.ne) ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩, fun ρ hρ h0 ↦ ?_⟩
  have hρ' : ρ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hρ.1], hρ.2⟩
  have hc : Continuous fun t : UnitAddCircle ↦ Real.log ‖g (ρ * toCircle t)‖ :=
    (continuous_comp_mul_toCircle hd.continuousOn (Ioo_subset_Ico_self hρ')).norm.log fun t ↦
      norm_ne_zero_iff.2 (h0 t)
  refine lintegral_ofReal_neg_le hc.integrable_of_compactSpace ?_ ((hL ρ hρ).trans_eq
    (circleAverage_eq_integral_toCircle (fun z ↦ Real.log ‖g z‖) ρ))
  refine (lintegral_mono fun t ↦ ofReal_log_norm_le hq _).trans ?_
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
    ← eLpNorm_circle_rpow_eq_lintegral hd.continuousOn (Ioo_subset_Ico_self hρ') hq]
  gcongr
  exact eLpNorm_circle_le_hardyNorm _ g hρ'

/-- A measurable function is integrable if its positive and its negative part have finite
integral. -/
private lemma integrable_of_lintegral_ofReal_ne_top {u : UnitAddCircle → ℝ}
    (hm : AEMeasurable u haarAddCircle) (h1 : ∫⁻ t, ENNReal.ofReal (u t) ∂haarAddCircle ≠ ∞)
    (h2 : ∫⁻ t, ENNReal.ofReal (-u t) ∂haarAddCircle ≠ ∞) : Integrable u haarAddCircle := by
  refine ⟨hm.aestronglyMeasurable, lt_of_le_of_lt (lintegral_mono fun t ↦ ?_) (lt_of_eq_of_lt
    (lintegral_add_left' (ENNReal.measurable_ofReal.comp_aemeasurable hm)
      fun t ↦ ENNReal.ofReal (-u t)) (ENNReal.add_lt_top.2 ⟨h1.lt_top, h2.lt_top⟩))⟩
  rw [Real.eNorm_eq_ofReal_abs]
  rcases le_total 0 (u t) with h0 | h0
  · rw [abs_of_nonneg h0]
    exact le_self_add
  · rw [abs_of_nonpos h0]
    exact le_add_self

/-- The logarithm of the radial limits of a nonzero function of `H^q` is integrable. -/
theorem integrable_log_radialLimit {g : ℂ → ℂ} {q : ℝ} (hq : 0 < q)
    (hg : MemHardy (ENNReal.ofReal q) g) (hg0 : ¬ EqOn g 0 (ball 0 1)) :
    Integrable (fun t ↦ Real.log ‖radialLimit g t‖) haarAddCircle ∧
      ∀ᵐ t ∂haarAddCircle, radialLimit g t ≠ 0 := by
  have hd := hg.differentiableOn
  have hhm : AEStronglyMeasurable (radialLimit g) haarAddCircle :=
    aestronglyMeasurable_radialLimit hq hg
  obtain ⟨ρ, hρ, hρ1, hz⟩ := exists_seq_radius hd hg0
  have hne (n : ℕ) (t : UnitAddCircle) : g (ρ n * toCircle t) ≠ 0 :=
    hz n _ (mem_sphere_zero_iff_norm.2 (norm_mul_toCircle (hρ n).1.le t))
  obtain ⟨K, hK, hbound⟩ := exists_lintegral_neg_log_le hq hg
  set F : ℕ → UnitAddCircle → ℝ≥0∞ := fun n t ↦
    ENNReal.ofReal (-Real.log ‖g (ρ n * toCircle t)‖)
  have hFm (n : ℕ) : Measurable (F n) := ENNReal.measurable_ofReal.comp
    ((continuous_comp_mul_toCircle hd.continuousOn (Ioo_subset_Ico_self (hρ n))).norm.log fun t ↦
      norm_ne_zero_iff.2 (hne n t)).measurable.neg
  have hfatou : ∫⁻ t, liminf (fun n ↦ F n t) atTop ∂haarAddCircle ≤ K := by
    refine (lintegral_liminf_le hFm).trans (liminf_le_of_frequently_le' (Eventually.frequently ?_))
    filter_upwards [hρ1.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn
    exact hbound (ρ n) ⟨hn, (hρ n).2⟩ (hne n)
  have hfin : ∀ᵐ t ∂haarAddCircle, liminf (fun n ↦ F n t) atTop < ∞ :=
    ae_lt_top (.liminf hFm) (ne_top_of_le_ne_top hK hfatou)
  have hae : ∀ᵐ t ∂haarAddCircle, radialLimit g t ≠ 0 ∧
      liminf (fun n ↦ F n t) atTop = ENNReal.ofReal (-Real.log ‖radialLimit g t‖) := by
    filter_upwards [ae_tendsto_radialLimit hq hg, hfin] with t ht htF
    have ht' : Tendsto (fun n ↦ ‖g (ρ n * toCircle t)‖) atTop (𝓝 ‖radialLimit g t‖) :=
      (ht.comp (tendsto_nhdsWithin_iff.2 ⟨hρ1, .of_forall fun n ↦ (hρ n).2⟩)).norm
    have h0 : radialLimit g t ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at ht'
      exact htF.ne (tendsto_ofReal_neg_log_top (fun n ↦ norm_pos_iff.2 (hne n t)) ht').liminf_eq
    exact ⟨h0, (ENNReal.tendsto_ofReal (ht'.log (norm_ne_zero_iff.2 h0)).neg).liminf_eq⟩
  refine ⟨integrable_of_lintegral_ofReal_ne_top
    (Real.measurable_log.comp_aemeasurable hhm.norm.aemeasurable) ?_ ?_, hae.mono fun t ht ↦ ht.1⟩
  · refine ne_top_of_le_ne_top ?_ (lintegral_mono fun t ↦ ofReal_log_norm_le hq _)
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ← eLpNorm_ofReal_rpow_eq_lintegral hhm hq,
      eLpNorm_radialLimit hq hg]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq.le hg.hardyNorm_lt_top.ne)
      ENNReal.ofReal_ne_top
  · exact ne_top_of_le_ne_top hK ((lintegral_congr_ae
      (hae.mono fun t ht ↦ ht.2.symm)).trans_le hfatou)

/-- The difference quotients `(x ^ s - 1) / s`, `0 < s ≤ q`, are bounded by `|log x|` and by the
quotient for `s = q`. -/
private lemma abs_rpow_sub_one_div_le {x s q : ℝ} (hx : 0 < x) (hs : 0 < s) (hsq : s ≤ q) :
    |(x ^ s - 1) / s| ≤ |Real.log x| + |(x ^ q - 1) / q| := by
  have hq : 0 < q := hs.trans_le hsq
  have hlow : Real.log x ≤ (x ^ s - 1) / s := by
    rw [le_div_iff₀ hs, mul_comm, ← Real.log_rpow hx]
    exact Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx s)
  have hup : (x ^ s - 1) / s ≤ (x ^ q - 1) / q := by
    have h := convexOn_exp.2 (mem_univ (Real.log x * q)) (mem_univ (0 : ℝ))
      (div_nonneg hs.le hq.le)
      (sub_nonneg.2 ((div_le_one hq).2 hsq)) (by ring)
    have e : s / q * (Real.log x * q) = Real.log x * s := by field_simp
    simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one, e,
      ← Real.rpow_def_of_pos hx] at h
    have e2 : s / q * x ^ q + (1 - s / q) = 1 + s * ((x ^ q - 1) / q) := by
      field_simp
      ring
    rw [div_le_iff₀ hs, mul_comm ((x ^ q - 1) / q)]
    linarith
  refine abs_le.2 ⟨?_, ?_⟩
  · linarith [neg_abs_le (Real.log x), abs_nonneg ((x ^ q - 1) / q)]
  · linarith [le_abs_self ((x ^ q - 1) / q), abs_nonneg (Real.log x)]

/-- The limit of the `L^s` means of a positive function, `s → 0⁺`, on a probability space. -/
private lemma tendsto_integral_rpow_rpow_inv {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {a : α → ℝ} {q : ℝ} (hq : 0 < q) (ha : ∀ᵐ x ∂μ, 0 < a x)
    (hm : AEStronglyMeasurable a μ) (hlog : Integrable (fun x ↦ Real.log (a x)) μ)
    (haq : Integrable (fun x ↦ a x ^ q) μ) :
    Tendsto (fun s : ℝ ↦ (∫ x, a x ^ s ∂μ) ^ (1 / s)) (𝓝[>] 0)
      (𝓝 (Real.exp (∫ x, Real.log (a x) ∂μ))) := by
  set m := ∫ x, Real.log (a x) ∂μ with hmdef
  have hIoc : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioc 0 q := Ioc_mem_nhdsGT hq
  have hms : ∀ s : ℝ, AEStronglyMeasurable (fun x ↦ a x ^ s) μ := fun s ↦
    (hm.aemeasurable.pow_const s).aestronglyMeasurable
  have hai : ∀ s ∈ Ioc 0 q, Integrable (fun x ↦ a x ^ s) μ := by
    intro s hs
    refine ((integrable_const 1).add haq).mono' (hms s) ?_
    filter_upwards [ha] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)]
    change a x ^ s ≤ 1 + a x ^ q
    rcases le_total (a x) 1 with h | h
    · linarith [Real.rpow_le_one hx.le h hs.1.le, Real.rpow_nonneg hx.le q]
    · linarith [Real.rpow_le_rpow_of_exponent_le h hs.2]
  have hupper : Tendsto (fun s : ℝ ↦ ∫ x, (a x ^ s - 1) / s ∂μ) (𝓝[>] 0) (𝓝 m) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ |Real.log (a x)| + |(a x ^ q - 1) / q|)
      (Eventually.of_forall fun s ↦ ?_) ?_ ?_ ?_
    · exact (((hms s).aemeasurable.sub_const 1).div_const s).aestronglyMeasurable
    · filter_upwards [hIoc] with s hs
      filter_upwards [ha] with x hx
      exact abs_rpow_sub_one_div_le hx hs.1 hs.2
    · exact hlog.abs.add ((haq.sub (integrable_const 1)).div_const q).abs
    · filter_upwards [ha] with x hx
      simpa only [div_eq_inv_mul] using tendsto_rpow_sub_one_log hx
  have key : ∀ s ∈ Ioc 0 q, m ≤ Real.log (∫ x, a x ^ s ∂μ) / s ∧
      Real.log (∫ x, a x ^ s ∂μ) / s ≤ ∫ x, (a x ^ s - 1) / s ∂μ ∧ 0 < ∫ x, a x ^ s ∂μ := by
    intro s hs
    have he : ∀ᵐ x ∂μ, Real.exp (s * Real.log (a x)) = a x ^ s := by
      filter_upwards [ha] with x hx
      rw [Real.rpow_def_of_pos hx, mul_comm]
    have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ ↦ mem_univ _) (hlog.const_mul s)
      ((hai s hs).congr (he.mono fun x hx ↦ hx.symm))
    rw [integral_const_mul, ← hmdef, integral_congr_ae he] at hj
    have hpos := (Real.exp_pos _).trans_le hj
    refine ⟨?_, ?_, hpos⟩
    · rw [le_div_iff₀ hs.1, mul_comm]
      exact (Real.le_log_iff_exp_le hpos).2 hj
    · rw [integral_div, integral_sub (hai s hs) (integrable_const 1), integral_const,
        probReal_univ, one_smul]
      exact div_le_div_of_nonneg_right (Real.log_le_sub_one_of_pos hpos) hs.1.le
  have hlim : Tendsto (fun s : ℝ ↦ Real.log (∫ x, a x ^ s ∂μ) / s) (𝓝[>] 0) (𝓝 m) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (hIoc.mono fun s hs ↦ (key s hs).1) (hIoc.mono fun s hs ↦ (key s hs).2.1)
  refine ((Real.continuous_exp.tendsto _).comp hlim).congr' ?_
  filter_upwards [hIoc] with s hs
  rw [Function.comp_apply, Real.rpow_def_of_pos (key s hs).2.2, mul_one_div]

/-- The limit (21), as `q → 0⁺`. -/
theorem tendsto_hardyNorm_nhdsGT_zero {g : ℂ → ℂ} {q : ℝ} (hq : 0 < q)
    (hg : MemHardy (ENNReal.ofReal q) g) (hg0 : ¬ EqOn g 0 (ball 0 1)) :
    Tendsto (fun s : ℝ ↦ hardyNorm (ENNReal.ofReal s) g) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (Real.exp (∫ t, Real.log ‖radialLimit g t‖ ∂haarAddCircle)))) := by
  obtain ⟨hlog, hne⟩ := integrable_log_radialLimit hq hg hg0
  set h := radialLimit g with hh
  have hhm : AEStronglyMeasurable h haarAddCircle := aestronglyMeasurable_radialLimit hq hg
  have hint : ∀ s : ℝ, 0 < s → s ≤ q → Integrable (fun t ↦ ‖h t‖ ^ s) haarAddCircle ∧
      hardyNorm (ENNReal.ofReal s) g =
        ENNReal.ofReal ((∫ t, ‖h t‖ ^ s ∂haarAddCircle) ^ (1 / s)) := by
    intro s hs hsq
    have hgs : MemHardy (ENNReal.ofReal s) g := ⟨hg.differentiableOn,
      (hardyNorm_mono_exponent (ENNReal.ofReal_le_ofReal hsq) g).trans_lt hg.hardyNorm_lt_top⟩
    have hs0 : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.2 hs).ne'
    have he : eLpNorm h (ENNReal.ofReal s) haarAddCircle = hardyNorm (ENNReal.ofReal s) g := by
      rw [hh, eLpNorm_radialLimit hs hgs]
    have hm : MemLp h (ENNReal.ofReal s) haarAddCircle := by
      rw [memLp_iff_eLpNorm_of_ne_zero hs0, he]
      exact hgs.hardyNorm_lt_top
    have hi := hm.integrable_norm_rpow hs0 ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hs.le] at hi
    refine ⟨hi, ?_⟩
    rw [← he, eLpNorm_eq_lintegral_rpow_eNorm_toReal hs0 ENNReal.ofReal_ne_top hhm,
      ENNReal.toReal_ofReal hs.le, ← ENNReal.ofReal_rpow_of_nonneg
        (integral_nonneg fun t ↦ Real.rpow_nonneg (norm_nonneg _) _) (one_div_nonneg.2 hs.le),
      ofReal_integral_eq_lintegral_ofReal hi
        (ae_of_all _ fun t ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    congr 1
    refine lintegral_congr fun t ↦ ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hs.le, ofReal_norm]
  have hlim := tendsto_integral_rpow_rpow_inv (μ := haarAddCircle) (a := fun t ↦ ‖h t‖) hq
    (hne.mono fun t ht ↦ norm_pos_iff.2 ht) hhm.norm hlog (hint q hq le_rfl).1
  refine (ENNReal.tendsto_ofReal hlim).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hq] with s hs
  exact (hint s hs.1 hs.2).2.symm

/-! ### The inequality (19) -/

/-- An inequality between norms in `L¹(𝕋)`, with Bochner integrals. -/
private lemma integral_norm_le_of_eLpNorm_one_le {F f : UnitAddCircle → ℂ}
    (hF : Integrable F haarAddCircle) (hf : Integrable f haarAddCircle)
    (h : eLpNorm F 1 haarAddCircle ≤ eLpNorm f 1 haarAddCircle) :
    ∫ t, ‖F t‖ ∂haarAddCircle ≤ ∫ t, ‖f t‖ ∂haarAddCircle := by
  rw [hF.eLpNorm_one_eq_ofReal_integral_norm, hf.eLpNorm_one_eq_ofReal_integral_norm] at h
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ norm_nonneg _)).1 h

/-- `log ‖g‖` on a circle of radius `ρ < 1` is integrable and `g` has no zeros a.e. there. -/
private lemma integrable_log_circle {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    (hg0 : ¬ EqOn g 0 (ball 0 1)) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    Integrable (fun t : UnitAddCircle ↦ Real.log ‖g (ρ * toCircle t)‖) haarAddCircle ∧
      ∀ᵐ t : UnitAddCircle ∂haarAddCircle, g (ρ * toCircle t) ≠ 0 := by
  have hρ' := Ioo_subset_Ico_self hρ
  set gρ : ℂ → ℂ := fun z ↦ g (ρ * z) with hgρ
  have hH : MemHardy (ENNReal.ofReal 1) gρ :=
    memHardy_of_analyticOnNhd (analyticOnNhd_dilate hg hρ') _
  have h0 : ¬ EqOn gρ 0 (ball 0 1) := by
    intro h
    refine hg0 ((hg.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball 0 1).isPreconnected (mem_ball_self one_pos) ?_)
    filter_upwards [ball_mem_nhds (0 : ℂ) hρ.1] with z hz
    have h1 : z / ρ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff] at hz ⊢
      rwa [norm_div, Complex.norm_of_nonneg hρ.1.le, div_lt_one hρ.1]
    have h2 : g (ρ * (z / ρ)) = 0 := h h1
    rwa [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hρ.1.ne')] at h2
  have hrad (t : UnitAddCircle) : radialLimit gρ t = g (ρ * toCircle t) := by
    have hc : ContinuousAt (fun r : ℝ ↦ gρ (r * toCircle t)) 1 := by
      have h1 : ContinuousAt gρ ((1 : ℝ) * toCircle t) :=
        (analyticOnNhd_dilate hg hρ' _ (by simp)).continuousAt
      exact ContinuousAt.comp (g := gρ) (f := fun r : ℝ ↦ (r : ℂ) * toCircle t) h1 (by fun_prop)
    have h2 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
    exact Tendsto.limUnder_eq (by simpa only [hgρ, Complex.ofReal_one, one_mul] using h2)
  simpa only [hrad] using integrable_log_radialLimit one_pos hH h0

/-- The pairing of `P f`, on a circle of radius `r < 1`, with an analytic function bounded by one is
at most the norm of `f` in `L¹(𝕋)`: the antianalytic part of the Poisson means does not contribute
to it. -/
private lemma norm_integral_conj_mul_rieszProj_le (hf : Integrable f haarAddCircle) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) {B : ℂ → ℂ} (hB : AnalyticOnNhd ℂ B (closedBall 0 1))
    (hB1 : ∀ t : UnitAddCircle, ‖B (toCircle t)‖ ≤ 1) :
    ‖∫ t : UnitAddCircle, starRingEnd ℂ (B (toCircle t)) * rieszProj f (r * toCircle t)
      ∂haarAddCircle‖ ≤ ∫ t, ‖f t‖ ∂haarAddCircle := by
  obtain ⟨k, hk, hk0, hsplit⟩ := exists_poisson_split le_rfl (memLp_one_iff_integrable.2 hf)
  have hr' := Ioo_subset_Ico_self hr
  have hBc : Continuous fun t : UnitAddCircle ↦ starRingEnd ℂ (B (toCircle t)) :=
    Complex.continuous_conj.comp (continuous_comp_toCircle hB.continuousOn)
  have hgc := continuous_comp_mul_toCircle (differentiableOn_rieszProj hf).continuousOn hr'
  have hkc : Continuous fun t : UnitAddCircle ↦ starRingEnd ℂ (k (r * toCircle t)) :=
    Complex.continuous_conj.comp (continuous_comp_mul_toCircle hk.continuousOn hr')
  have h0 : ∫ t : UnitAddCircle, starRingEnd ℂ (B (toCircle t)) *
      starRingEnd ℂ (k (r * toCircle t)) ∂haarAddCircle = 0 := by
    have hd : DiffContOnCl ℂ (fun z ↦ B z * k (r * z)) (ball 0 |(1 : ℝ)|) := by
      rw [abs_one]
      exact (hB.mul (analyticOnNhd_dilate hk hr')).differentiableOn.diffContOnCl_ball subset_rfl
    have h := integral_haarAddCircle_comp_toCircle_eq_apply (T := 1) hd
    simp only [Complex.ofReal_one, one_mul, add_zero, mul_zero, hk0] at h
    simp only [← map_mul]
    rw [integral_conj, h, map_zero]
  set F : UnitAddCircle → ℂ := fun t ↦ rieszProj f (r * toCircle t) +
    starRingEnd ℂ (k (r * toCircle t))
  have hFc : Continuous F := hgc.add hkc
  have e : ∫ t : UnitAddCircle, starRingEnd ℂ (B (toCircle t)) * rieszProj f (r * toCircle t)
      ∂haarAddCircle = ∫ t, starRingEnd ℂ (B (toCircle t)) * F t ∂haarAddCircle := by
    simp only [F, mul_add]
    rw [integral_add (hBc.fun_mul hgc).integrable_of_compactSpace
      (hBc.fun_mul hkc).integrable_of_compactSpace, h0, add_zero]
  rw [e]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    (hBc.fun_mul hFc).integrable_of_compactSpace.norm hFc.integrable_of_compactSpace.norm fun t ↦
      ?_).trans (integral_norm_le_of_eLpNorm_one_le hFc.integrable_of_compactSpace hf
        (hsplit r hr)))
  simp only [norm_mul, RCLike.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) (hB1 t)

/-- The geometric mean of `|g|` on the circle of radius `ρ < ρ'` is at most `|E(0)|`, if `E` is
analytic without zeros and `|g(ρ'z)| ≤ |E(z)|`. -/
private lemma exp_integral_log_le_norm_zero {g E : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    (hg0 : ¬ EqOn g 0 (ball 0 1)) (hE : AnalyticOnNhd ℂ E (closedBall 0 1))
    (hE0 : ∀ z ∈ closedBall (0 : ℂ) 1, E z ≠ 0) {ρ ρ' : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hlt : ρ < ρ') (hle : ∀ z ∈ closedBall (0 : ℂ) 1, ‖g (ρ' * z)‖ ≤ ‖E z‖) :
    Real.exp (∫ t : UnitAddCircle, Real.log ‖g (ρ * toCircle t)‖ ∂haarAddCircle) ≤ ‖E 0‖ := by
  have hρ' : 0 < ρ' := hρ.1.trans hlt
  set σ := ρ / ρ' with hσdef
  have hσ : σ ∈ Ico (0 : ℝ) 1 := ⟨(div_pos hρ.1 hρ').le, (div_lt_one hρ').2 hlt⟩
  have hσb : closedBall (0 : ℂ) |σ| ⊆ closedBall 0 1 :=
    closedBall_subset_closedBall (by rw [abs_of_nonneg hσ.1]; exact hσ.2.le)
  have hσmem (t : UnitAddCircle) : (σ : ℂ) * toCircle t ∈ closedBall (0 : ℂ) 1 :=
    ball_subset_closedBall (mul_toCircle_mem_ball hσ t)
  have hmv : ∫ t : UnitAddCircle, Real.log ‖E (σ * toCircle t)‖ ∂haarAddCircle
      = Real.log ‖E 0‖ := by
    rw [← circleAverage_eq_integral_toCircle (fun z ↦ Real.log ‖E z‖)]
    exact InnerProductSpace.HarmonicOnNhd.circleAverage_eq fun z hz ↦
      (hE z (hσb hz)).harmonicAt_log_norm (hE0 z (hσb hz))
  have hEσ : Continuous fun t : UnitAddCircle ↦ Real.log ‖E (σ * toCircle t)‖ :=
    (hE.continuousOn.comp_continuous (continuous_mul_toCircle σ) hσmem).norm.log fun t ↦
      norm_ne_zero_iff.2 (hE0 _ (hσmem t))
  obtain ⟨hgi, hgne⟩ := integrable_log_circle hg hg0 hρ
  rw [← Real.exp_log (norm_pos_iff.2 (hE0 0 (mem_closedBall_self zero_le_one))), ← hmv]
  refine Real.exp_le_exp.2 (integral_mono_ae hgi hEσ.integrable_of_compactSpace ?_)
  filter_upwards [hgne] with t ht
  refine Real.log_le_log (norm_pos_iff.2 ht) (le_of_eq_of_le ?_ (hle _ (hσmem t)))
  rw [hσdef, Complex.ofReal_div, ← mul_assoc,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hρ'.ne')]

/-- The inequality (19) on the circles of radius `ρ < 1`, for every `f ∈ L¹(𝕋)`. -/
theorem logInequality_circle (hf : Integrable f haarAddCircle) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (h0 : ¬ EqOn (rieszProj f) 0 (ball 0 1)) :
    Real.exp (∫ t : UnitAddCircle, Real.log ‖rieszProj f (ρ * toCircle t)‖ ∂haarAddCircle) ≤
      ∫ t, ‖f t‖ ∂haarAddCircle := by
  have hg : DifferentiableOn ℂ (rieszProj f) (ball 0 1) := differentiableOn_rieszProj hf
  obtain ⟨r, hr, hr1, hrz⟩ := exists_seq_radius hg h0
  obtain ⟨n, hn⟩ := (hr1.eventually (Ioi_mem_nhds hρ.2)).exists
  obtain ⟨E, hE, hE0, hle, heq⟩ := exists_zeroFree_majorant hg (hr n) (hrz n)
  refine (exp_integral_log_le_norm_zero hg h0 hE hE0 hρ hn hle).trans ?_
  -- the quotient `B(z) = P f(r z) / E(z)` is unimodular on the circle
  have hB : AnalyticOnNhd ℂ (fun z ↦ rieszProj f (r n * z) / E z) (closedBall 0 1) :=
    (analyticOnNhd_dilate hg (Ioo_subset_Ico_self (hr n))).div hE hE0
  have hEc (t : UnitAddCircle) : E (toCircle t) ≠ 0 := hE0 _ (by simp)
  have hB1 (t : UnitAddCircle) : ‖rieszProj f (r n * toCircle t) / E (toCircle t)‖ = 1 := by
    rw [norm_div, heq _ (by simp), div_self (norm_ne_zero_iff.2 (hEc t))]
  have hE00 : ∫ t : UnitAddCircle, starRingEnd ℂ (rieszProj f (r n * toCircle t) /
      E (toCircle t)) * rieszProj f (r n * toCircle t) ∂haarAddCircle = E 0 := by
    have hd : DiffContOnCl ℂ E (ball 0 |(1 : ℝ)|) := by
      rw [abs_one]
      exact hE.differentiableOn.diffContOnCl_ball subset_rfl
    have h := integral_haarAddCircle_comp_toCircle_eq_apply (T := 1) hd
    simp only [Complex.ofReal_one, one_mul, add_zero] at h
    rw [← h]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    have h1 : starRingEnd ℂ (rieszProj f (r n * toCircle t) / E (toCircle t)) *
        (rieszProj f (r n * toCircle t) / E (toCircle t)) = 1 := by
      rw [Complex.conj_mul', hB1, Complex.ofReal_one, one_pow]
    calc _ = starRingEnd ℂ (rieszProj f (r n * toCircle t) / E (toCircle t)) *
          (rieszProj f (r n * toCircle t) / E (toCircle t)) * E (toCircle t) := by
          rw [mul_assoc, div_mul_cancel₀ _ (hEc t)]
      _ = E (toCircle t) := by rw [h1, one_mul]
  rw [← hE00]
  exact norm_integral_conj_mul_rieszProj_le hf (hr n) hB fun t ↦ (hB1 t).le

/-- Fatou's lemma for nonnegative functions whose integrals are bounded by a convergent
sequence. -/
private lemma le_of_integral_le_of_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : ℕ → α → ℝ} {G : α → ℝ} {b : ℕ → ℝ} {c : ℝ} (hF : ∀ n, 0 ≤ᵐ[μ] F n)
    (hG : 0 ≤ᵐ[μ] G) (hFi : ∀ n, Integrable (F n) μ) (hGi : Integrable G μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 (G x))) (hb : Tendsto b atTop (𝓝 c))
    (h : ∀ᶠ n in atTop, ∫ x, F n x ∂μ ≤ b n) : ∫ x, G x ∂μ ≤ c := by
  have hc : 0 ≤ c :=
    ge_of_tendsto hb (h.mono fun n hn ↦ (integral_nonneg_of_ae (hF n)).trans hn)
  have hm (n : ℕ) : AEMeasurable (fun x ↦ ENNReal.ofReal (F n x)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hFi n).aestronglyMeasurable.aemeasurable
  refine (ENNReal.ofReal_le_ofReal_iff hc).1 ?_
  rw [ofReal_integral_eq_lintegral_ofReal hGi hG, ← (ENNReal.tendsto_ofReal hb).liminf_eq,
    lintegral_congr_ae (hlim.mono fun x hx ↦ (ENNReal.tendsto_ofReal hx).liminf_eq.symm)]
  refine (lintegral_liminf_le' hm).trans (liminf_le_liminf (h.mono fun n hn ↦ ?_))
  rw [← ofReal_integral_eq_lintegral_ofReal (hFi n) (hF n)]
  exact ENNReal.ofReal_le_ofReal hn

/-- The inequality `log ‖g(ρ z)‖ ≤ P[log ‖g(ρ ·)‖](z)` for a radius without zeros. -/
private lemma log_norm_dilate_le {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1)) {ρ : ℝ}
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) (h0 : ∀ z ∈ sphere (0 : ℂ) ρ, g z ≠ 0) {z : ℂ} (hz : ‖z‖ < 1)
    (hgz : g (ρ * z) ≠ 0) :
    Real.log ‖g (ρ * z)‖ ≤ poissonInt (fun s ↦ Real.log ‖g (ρ * toCircle s)‖) z := by
  obtain ⟨G, hG, hG0, hle, heq⟩ := exists_zeroFree_majorant hg hρ h0
  have hz' : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
  refine (Real.log_le_log (norm_pos_iff.2 hgz) (hle z hz')).trans_eq ?_
  have hh : InnerProductSpace.HarmonicOnNhd (fun z ↦ Real.log ‖G z‖) (closedBall 0 1) :=
    fun x hx ↦ (hG x hx).harmonicAt_log_norm (hG0 x hx)
  rw [← hh.circleAverage_poissonKernel_smul (mem_ball_zero_iff.2 hz),
    circleAverage_eq_integral_toCircle _ 1, poissonInt]
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  simp only [Complex.ofReal_one, one_mul, Pi.smul_apply', heq _ (show (toCircle s : ℂ) ∈
    sphere (0 : ℂ) 1 by simp)]

/-- The radial maximal function as an integrable majorant of a function of `H¹`. -/
private lemma exists_integrable_majorant {g : ℂ → ℂ} (hH : MemHardy (ENNReal.ofReal 1) g) :
    ∃ M : UnitAddCircle → ℝ, Integrable M haarAddCircle ∧ ∀ᵐ t : UnitAddCircle ∂haarAddCircle,
      ∀ ρ ∈ Ico (0 : ℝ) 1, ‖g (ρ * toCircle t)‖ ≤ M t := by
  set M : UnitAddCircle → ℝ≥0∞ := fun t ↦ ⨆ ρ ∈ Ico (0 : ℝ) 1, ‖g (ρ * toCircle t)‖ₑ
  have hfin : ∫⁻ t, M t ∂haarAddCircle ≠ ∞ := by
    simpa only [ENNReal.rpow_one] using (lintegral_radial_max_lt_top one_pos hH).ne
  have hMm : Measurable M := (lowerSemicontinuous_biSup fun ρ hρ ↦ (continuous_comp_mul_toCircle
    hH.differentiableOn.continuousOn hρ).eNorm.lowerSemicontinuous).measurable
  refine ⟨fun t ↦ (M t).toReal, integrable_toReal_of_lintegral_ne_top hMm.aemeasurable hfin, ?_⟩
  filter_upwards [ae_lt_top hMm hfin] with t ht ρ hρ
  rw [← toReal_eNorm]
  exact ENNReal.toReal_mono ht.ne
    (le_iSup₂ (f := fun ρ (_ : ρ ∈ Ico (0 : ℝ) 1) ↦ ‖g (ρ * toCircle t)‖ₑ) ρ hρ)

/-- `log ‖g‖` is at most the Poisson integral of the logarithm of the radial limits: Fatou's lemma
for the functions `P (M - log ‖g(r_n ·)‖)`, with `M` the radial maximal function. -/
private lemma log_norm_le_poissonInt {g : ℂ → ℂ} (hH : MemHardy (ENNReal.ofReal 1) g)
    (hg0 : ¬ EqOn g 0 (ball 0 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hgz : g z ≠ 0) :
    Real.log ‖g z‖ ≤ poissonInt (fun t ↦ Real.log ‖radialLimit g t‖) z := by
  have hg := hH.differentiableOn
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  obtain ⟨hu, hw0⟩ := integrable_log_radialLimit one_pos hH hg0
  obtain ⟨M, hMi, hM⟩ := exists_integrable_majorant hH
  obtain ⟨r, hr, hr1, hrz⟩ := exists_seq_radius hg hg0
  have hrI (n : ℕ) : r n ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self (hr n)
  set v : ℕ → UnitAddCircle → ℝ := fun n t ↦ Real.log ‖g (r n * toCircle t)‖
  have hvi (n : ℕ) : Integrable (v n) haarAddCircle :=
    ((continuous_comp_mul_toCircle hg.continuousOn (hrI n)).norm.log fun t ↦ norm_ne_zero_iff.2
      (hrz n _ (mem_sphere_zero_iff_norm.2
        (norm_mul_toCircle (hr n).1.le t)))).integrable_of_compactSpace
  have hvM (n : ℕ) : ∀ᵐ t ∂haarAddCircle, v n t ≤ M t :=
    hM.mono fun t ht ↦ (Real.log_le_self (norm_nonneg _)).trans (ht _ (hrI n))
  have hlim : ∀ᵐ s ∂haarAddCircle, Tendsto (fun n ↦ v n s) atTop
      (𝓝 (Real.log ‖radialLimit g s‖)) := by
    filter_upwards [ae_tendsto_radialLimit one_pos hH, hw0] with s hs hs0
    exact ((hs.comp (tendsto_nhdsWithin_iff.2
      ⟨hr1, .of_forall fun n ↦ (hr n).2⟩)).norm).log (norm_ne_zero_iff.2 hs0)
  have hgt : Tendsto (fun n ↦ g (r n * z)) atTop (𝓝 (g z)) := by
    have h := ((Complex.continuous_ofReal.tendsto 1).comp hr1).mul_const z
    rw [Complex.ofReal_one, one_mul] at h
    exact (hg.differentiableAt (isOpen_ball.mem_nhds hz)).continuousAt.tendsto.comp h
  have hP0 := poissonKernel_circle_nonneg hz1
  have h := le_of_integral_le_of_tendsto (μ := haarAddCircle)
    (F := fun n (s : UnitAddCircle) ↦ poissonKernel 0 z (toCircle s) • (M - v n) s)
    (G := fun s : UnitAddCircle ↦ poissonKernel 0 z (toCircle s) •
      (M - fun t ↦ Real.log ‖radialLimit g t‖) s)
    (fun n ↦ (hvM n).mono fun s hs ↦ mul_nonneg (hP0 s) (sub_nonneg.2 hs)) ?_
    (fun n ↦ integrable_poissonKernel_smul (hMi.sub (hvi n)) hz1)
    (integrable_poissonKernel_smul (hMi.sub hu) hz1)
    (hlim.mono fun s hs ↦ (hs.const_sub _).const_smul _)
    ((hgt.norm.log (norm_ne_zero_iff.2 hgz)).const_sub (poissonInt M z)) ?_
  · change poissonInt (M - fun t ↦ Real.log ‖radialLimit g t‖) z ≤ _ at h
    rw [poissonInt_sub hMi hu hz1] at h
    linarith
  · filter_upwards [hlim, ae_all_iff.2 hvM] with s hs hs'
    exact mul_nonneg (hP0 s) (sub_nonneg.2 (le_of_tendsto' hs hs'))
  · filter_upwards [hgt.eventually_ne hgz] with n hn
    change poissonInt (M - v n) z ≤ _
    rw [poissonInt_sub hMi (hvi n) hz1]
    exact sub_le_sub_left (log_norm_dilate_le hg (hr n) (hrz n) hz1 hn) _

/-- The estimate on the circle of radius `r` in the proof of (19). -/
private lemma norm_zero_le_of_radius (hf : Integrable f haarAddCircle)
    {E Θ : ℂ → ℂ} (hE : DifferentiableOn ℂ E (ball 0 1))
    (hΘ : DifferentiableOn ℂ Θ (ball 0 1))
    (hΘE : ∀ z ∈ ball (0 : ℂ) 1, Θ z * E z = rieszProj f z)
    (hΘ1 : ∀ z ∈ ball (0 : ℂ) 1, ‖Θ z‖ ≤ 1) {w : UnitAddCircle → ℝ}
    (hw : Integrable w haarAddCircle)
    (hEw : ∀ z ∈ ball (0 : ℂ) 1, ‖E z‖ ≤ poissonInt w z) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ‖E 0‖ ≤ (∫ t, ‖f t‖ ∂haarAddCircle)
      + (∫ t : UnitAddCircle, ‖poissonInt w (r * toCircle t) - w t‖ ∂haarAddCircle)
      + ∫ t : UnitAddCircle, (1 - ‖Θ (r * toCircle t)‖ ^ 2) * w t ∂haarAddCircle := by
  have hrI := Ioo_subset_Ico_self hr
  have hmem := mul_toCircle_mem_ball hrI
  have hΘc := continuous_comp_mul_toCircle hΘ.continuousOn hrI
  have hEc := continuous_comp_mul_toCircle hE.continuousOn hrI
  set A : UnitAddCircle → ℂ := fun t ↦
    ((‖Θ (r * toCircle t)‖ ^ 2 : ℝ) : ℂ) * E (r * toCircle t) with hA
  have hAc : Continuous A := (Complex.continuous_ofReal.comp (hΘc.norm.pow 2)).mul hEc
  have hAf : ‖∫ t, A t ∂haarAddCircle‖ ≤ ∫ t, ‖f t‖ ∂haarAddCircle := by
    refine le_of_eq_of_le (congrArg _ (integral_congr_ae (ae_of_all _ fun t ↦ ?_)))
      (norm_integral_conj_mul_rieszProj_le hf hr (analyticOnNhd_dilate hΘ hrI)
        fun t ↦ hΘ1 _ (hmem t))
    simp only [hA, Complex.ofReal_pow]
    rw [← hΘE _ (hmem t), ← mul_assoc, Complex.conj_mul']
  have hw1 : Integrable (fun t : UnitAddCircle ↦ ‖poissonInt w (r * toCircle t) - w t‖)
      haarAddCircle := ((continuous_poissonInt hw hrI).integrable_of_compactSpace.sub hw).norm
  have hw2 : Integrable (fun t : UnitAddCircle ↦ (1 - ‖Θ (r * toCircle t)‖ ^ 2) * w t)
      haarAddCircle :=
    hw.continuous_mul_of_compactSpace (continuous_const.sub (hΘc.norm.pow 2))
  have hdiff : ‖E 0 - ∫ t, A t ∂haarAddCircle‖ ≤
      (∫ t : UnitAddCircle, ‖poissonInt w (r * toCircle t) - w t‖ ∂haarAddCircle)
      + ∫ t : UnitAddCircle, (1 - ‖Θ (r * toCircle t)‖ ^ 2) * w t ∂haarAddCircle := by
    rw [← integral_comp_mul_toCircle hE hrI, ← integral_sub hEc.integrable_of_compactSpace
      hAc.integrable_of_compactSpace, ← integral_add hw1 hw2]
    refine norm_integral_le_of_norm_le (hw1.add hw2) (ae_of_all _ fun t ↦ ?_)
    have h1 : ‖Θ (r * toCircle t)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hΘ1 _ (hmem t))
    have h2 : E (r * toCircle t) - A t =
        ((1 - ‖Θ (r * toCircle t)‖ ^ 2 : ℝ) : ℂ) * E (r * toCircle t) := by
      simp only [hA, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rw [h2, norm_mul, Complex.norm_of_nonneg (sub_nonneg.2 h1)]
    have h3 : ‖E (r * toCircle t)‖ ≤ w t + ‖poissonInt w (r * toCircle t) - w t‖ := by
      linarith [hEw _ (hmem t), Real.le_norm_self (poissonInt w (r * toCircle t) - w t)]
    refine (mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 h1)).trans ?_
    rw [mul_add, add_comm]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _)
      (sub_le_self _ (sq_nonneg _))) le_rfl
  linarith [norm_le_norm_add_norm_sub' (E 0) (∫ t, A t ∂haarAddCircle)]

/-- The outer function with modulus `exp u` on the circle. -/
private lemma exists_outer {u : UnitAddCircle → ℝ} (hu : Integrable u haarAddCircle) :
    ∃ E : ℂ → ℂ, DifferentiableOn ℂ E (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖E z‖ = Real.exp (poissonInt u z)) ∧
        E 0 = Real.exp (∫ t, u t ∂haarAddCircle) := by
  refine ⟨fun z ↦ Complex.exp (2 * rieszProj (fun t ↦ (u t : ℂ)) z -
    (∫ t, u t ∂haarAddCircle : ℝ)), (((differentiableOn_rieszProj hu.ofReal).const_mul
      2).sub_const _).cexp, fun z hz ↦ ?_, ?_⟩
  · rw [Complex.norm_exp, poissonInt_eq hu (mem_ball_zero_iff.1 hz)]
    simp [Complex.mul_re]
  · simp only [rieszProj_zero, integral_complex_ofReal]
    rw [two_mul, add_sub_cancel_right, ← Complex.ofReal_exp]

/-- If `|Θ| ≤ 1` has radial limits of modulus one a.e. along `r_n`, then `1 - |Θ|²` tends to zero
in the mean against integrable weights. -/
private lemma tendsto_integral_one_sub_sq_mul {Θ : ℂ → ℂ} (hΘ : DifferentiableOn ℂ Θ (ball 0 1))
    (hΘ1 : ∀ z ∈ ball (0 : ℂ) 1, ‖Θ z‖ ≤ 1) {w : UnitAddCircle → ℝ}
    (hw : Integrable w haarAddCircle) {r : ℕ → ℝ} (hr : ∀ n, r n ∈ Ioo (0 : ℝ) 1)
    (h : ∀ᵐ t : UnitAddCircle ∂haarAddCircle,
      Tendsto (fun n ↦ ‖Θ (r n * toCircle t)‖) atTop (𝓝 1)) :
    Tendsto (fun n ↦ ∫ t : UnitAddCircle, (1 - ‖Θ (r n * toCircle t)‖ ^ 2) * w t
      ∂haarAddCircle) atTop (𝓝 0) := by
  have hrI (n : ℕ) : r n ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self (hr n)
  rw [← integral_zero UnitAddCircle ℝ (μ := haarAddCircle)]
  refine tendsto_integral_of_dominated_convergence (fun t ↦ ‖w t‖) (fun n ↦ ?_) hw.norm
    (fun n ↦ ae_of_all _ fun t ↦ ?_) (h.mono fun t ht ↦ ?_)
  · exact (continuous_const.sub ((continuous_comp_mul_toCircle hΘ.continuousOn (hrI n)).norm.pow
      2)).aestronglyMeasurable.mul hw.aestronglyMeasurable
  · have h4 : ‖Θ (r n * toCircle t)‖ ^ 2 ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) (hΘ1 _ (mul_toCircle_mem_ball (hrI n) t))
    rw [norm_mul, Real.norm_of_nonneg (sub_nonneg.2 h4)]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (sq_nonneg _))
  · simpa using ((ht.pow 2).const_sub 1).mul_const (w t)

/-- **The inequality (19) holds for every `f ∈ L¹(𝕋)` with `P f ∈ H¹`.** In the paper (19) is the
second part of Conjecture 4; Brevig, Llinares and Seip (2024) proved it for all `f ∈ L¹(𝕋)`. -/
theorem logInequality_of_hardyNorm_one (hf : Integrable f haarAddCircle)
    (h : hardyNorm 1 (rieszProj f) < ∞) : LogInequality f := by
  intro hne _
  set g := rieszProj f
  have hg : DifferentiableOn ℂ g (ball 0 1) := differentiableOn_rieszProj hf
  have hg0 : ¬ EqOn g 0 (ball 0 1) := fun h0 ↦ by
    obtain ⟨t, ht⟩ := hne.exists
    exact ht (radialLimit_eq_zero h0 t)
  have hH : MemHardy (ENNReal.ofReal 1) g := ⟨hg, by rwa [ENNReal.ofReal_one]⟩
  obtain ⟨hu, hw0⟩ := integrable_log_radialLimit one_pos hH hg0
  set w : UnitAddCircle → ℝ := fun t ↦ ‖radialLimit g t‖
  set u : UnitAddCircle → ℝ := fun t ↦ Real.log (w t)
  have hwi : Integrable w haarAddCircle := by
    have h1 : MemLp (radialLimit g) 1 haarAddCircle := by
      rw [memLp_iff_eLpNorm_of_ne_zero one_ne_zero, ← ENNReal.ofReal_one,
        eLpNorm_radialLimit one_pos hH]
      exact hH.hardyNorm_lt_top
    exact (memLp_one_iff_integrable.1 h1).norm
  have hexpu : (fun t ↦ Real.exp (u t)) =ᵐ[haarAddCircle] w :=
    hw0.mono fun t ht ↦ Real.exp_log (norm_pos_iff.2 ht)
  obtain ⟨E, hEd, hEn, hE0⟩ := exists_outer hu
  have hEpos (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : 0 < ‖E z‖ := by
    rw [hEn z hz]
    exact Real.exp_pos _
  set Θ : ℂ → ℂ := fun z ↦ g z / E z with hΘdef
  have hΘd : DifferentiableOn ℂ Θ (ball 0 1) :=
    hg.div hEd fun z hz ↦ norm_pos_iff.1 (hEpos z hz)
  have hΘ1 (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : ‖Θ z‖ ≤ 1 := by
    rw [hΘdef, norm_div, div_le_one (hEpos z hz)]
    rcases eq_or_ne (g z) 0 with h0 | h0
    · rw [h0, norm_zero]
      exact (hEpos z hz).le
    rw [hEn z hz, ← Real.exp_log (norm_pos_iff.2 h0)]
    exact Real.exp_le_exp.2 (log_norm_le_poissonInt hH hg0 hz h0)
  -- a sequence of radii along which the Poisson means of `u` converge a.e.
  obtain ⟨r₀, -, hr₀, hr₀1⟩ := exists_seq_strictMono_tendsto' (zero_lt_one' ℝ)
  obtain ⟨ns, hns, hae⟩ := exists_seq_ae_tendsto_poissonInt hu
    (tendsto_nhdsWithin_iff.2 ⟨hr₀1, .of_forall fun n ↦ (hr₀ n).2⟩)
  set r : ℕ → ℝ := fun n ↦ r₀ (ns n)
  have hr (n : ℕ) : r n ∈ Ioo (0 : ℝ) 1 := hr₀ _
  have hrt : Tendsto r atTop (𝓝[<] 1) := tendsto_nhdsWithin_iff.2
    ⟨hr₀1.comp hns.tendsto_atTop, .of_forall fun n ↦ (hr n).2⟩
  have hΘt : ∀ᵐ t : UnitAddCircle ∂haarAddCircle,
      Tendsto (fun n ↦ ‖Θ (r n * toCircle t)‖) atTop (𝓝 1) := by
    filter_upwards [hae, hw0, ae_tendsto_radialLimit one_pos hH] with t ht ht0 htg
    have hwt : w t ≠ 0 := norm_ne_zero_iff.2 ht0
    have h5 := (Real.continuous_exp.tendsto _).comp ht
    rw [show Real.exp (u t) = w t from Real.exp_log (norm_pos_iff.2 ht0)] at h5
    have h6 := (htg.comp hrt).norm.div h5 hwt
    rw [div_self hwt] at h6
    refine h6.congr fun n ↦ ?_
    rw [hΘdef, norm_div, hEn _ (mul_toCircle_mem_ball (Ioo_subset_Ico_self (hr n)) t)]
    rfl
  have hlim := (((tendsto_integral_norm_poissonInt_sub hwi).comp hrt).const_add
    (∫ t, ‖f t‖ ∂haarAddCircle)).add (tendsto_integral_one_sub_sq_mul hΘd hΘ1 hwi hr hΘt)
  rw [add_zero, add_zero] at hlim
  have h := ge_of_tendsto' hlim fun n ↦ norm_zero_le_of_radius hf hEd hΘd
    (fun z hz ↦ div_mul_cancel₀ _ (norm_pos_iff.1 (hEpos z hz))) hΘ1 hwi
    (fun z hz ↦ (hEn z hz).trans_le (exp_poissonInt_le hu hwi hexpu (mem_ball_zero_iff.1 hz)))
    (hr n)
  rwa [hE0, Complex.norm_of_nonneg (Real.exp_pos _).le] at h

/-- The inequality (19) holds for every `f ∈ L^r(𝕋)`, `r > 1`. -/
theorem logInequality_of_memLp {r : ℝ≥0∞} (hr : 1 < r) (hf : MemLp f r haarAddCircle) :
    LogInequality f := by
  have hfi : Integrable f haarAddCircle := hf.integrable hr.le
  refine logInequality_of_hardyNorm_one hfi ?_
  set s : ℝ≥0∞ := min r 2
  have hst : s ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofNat_ne_top (min_le_right _ _)
  have hs1 : 1 < s := lt_min hr (by norm_num)
  have hσ : 1 < s.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hst).2 hs1
  have hfs : MemLp f (ENNReal.ofReal s.toReal) haarAddCircle := by
    rw [ENNReal.ofReal_toReal hst]
    exact hf.mono_exponent (min_le_left _ _)
  obtain ⟨C, hC⟩ := exists_hardyNorm_rieszProj_le_mul hσ
  refine (hardyNorm_mono_exponent (q := ENNReal.ofReal s.toReal) ?_ _).trans_lt
    ((hC f hfs).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ?_))
  · rw [ENNReal.ofReal_toReal hst]
    exact hs1.le
  · rw [← memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.2 (zero_lt_one.trans hσ)).ne']
    exact hfs

/-- For integrable `f` the hypotheses in the definition of `LogInequality` hold if `P f ≠ 0`. -/
theorem logInequality_iff (hf : Integrable f haarAddCircle) :
    LogInequality f ↔ (¬ EqOn (rieszProj f) 0 (ball 0 1) →
      Real.exp (∫ t, Real.log ‖radialLimit (rieszProj f) t‖ ∂haarAddCircle) ≤
        ∫ t, ‖f t‖ ∂haarAddCircle) := by
  constructor
  · intro h h0
    obtain ⟨C, _, hC⟩ := exists_hardyNorm_rieszProj_le
    have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    have hH : MemHardy (ENNReal.ofReal (1 / 2)) (rieszProj f) := by
      refine ⟨differentiableOn_rieszProj hf, (hC _ hhalf f hf).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)⟩
      rw [← memLp_iff_eLpNorm_of_ne_zero one_ne_zero]
      exact memLp_one_iff_integrable.2 hf
    obtain ⟨hi, hne⟩ := integrable_log_radialLimit hhalf.1 hH h0
    exact h hne hi
  · intro h hne _
    refine h fun h0 ↦ ?_
    obtain ⟨t, ht⟩ := hne.exists
    exact ht (radialLimit_eq_zero h0 t)

end ContractiveHardy
