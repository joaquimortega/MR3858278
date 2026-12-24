/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ContractiveHardy.Riesz.Contractive
import ContractiveHardy.Riesz.Poisson
public import ContractiveHardy.WeakType.Maximal
import TauCeti.Analysis.Complex.JensenFormula
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# The endpoint `r = 1` of Conjecture 4

## Implementation notes

(20): the proof follows `ReverseCarleson/Model/Kolmogorov.lean` (project MR3240999) with the
Cauchy integral `P f` itself: for `f ≥ 0` it has positive real part, so it is not necessary to
subtract `f̂(0) / 2` as in the blueprint, and no smoothing of `f` is needed.

(19) is proved for every `f ∈ L¹(𝕋)` with `P f ∈ H¹`; in the paper it is part of Conjecture 4.
The function `E` of the proof is `exp (2 P u - ∫ u)`, which is the Herglotz integral of `u`.

In (21) the paper prints `q → 0⁻`; it is `q → 0⁺` (NOTEBOOK).
-/

open MeasureTheory Metric Set Filter Topology AddCircle
open scoped ENNReal NNReal Real

public section

namespace ContractiveHardy

variable {f : UnitAddCircle → ℂ}

/-! ### Kolmogorov's theorem

The next lemmas follow `ReverseCarleson/Model/Kolmogorov.lean` of the project MR3240999. -/

private lemma one_half_le_re_inv_one_sub {ω : ℂ} (hω : ‖ω‖ < 1) : 1 / 2 ≤ ((1 - ω)⁻¹).re := by
  have hne : 1 - ω ≠ 0 := sub_ne_zero.2 fun h ↦ by simp [← h] at hω
  have hω2 : Complex.normSq ω < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_lt_one₀ (norm_nonneg _) hω two_ne_zero
  rw [Complex.inv_re, le_div_iff₀ (Complex.normSq_pos.2 hne)]
  rw [Complex.normSq_apply] at hω2 ⊢
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
  linarith

/-- The Riesz projection of a nonnegative function of positive mass has positive real part. -/
private lemma re_rieszProj_pos {v : UnitAddCircle → ℝ} (hv : Integrable v haarAddCircle)
    (hv0 : ∀ t, 0 ≤ v t) (hpos : 0 < ∫ t, v t ∂haarAddCircle) {z : ℂ} (hz : ‖z‖ < 1) :
    0 < (rieszProj (fun t ↦ (v t : ℂ)) z).re := by
  rw [rieszProj_eq_integral (integrable_coe hv) hz]
  have hint := integrable_cauchy_mul (integrable_coe hv) hz
  have hle : ∀ t, v t / 2 ≤ ((1 - z * AddCircle.fourier (-1) t)⁻¹ * (v t : ℂ)).re := by
    intro t
    have hω : ‖z * AddCircle.fourier (-1) t‖ < 1 := by
      rwa [norm_mul, AddCircle.fourier_apply, Circle.norm_coe, mul_one]
    rw [Complex.re_mul_ofReal]
    have := mul_le_mul_of_nonneg_right (one_half_le_re_inv_one_sub hω) (hv0 t)
    linarith
  have h := integral_mono (hv.div_const 2) hint.re hle
  have hre := integral_re hint
  simp only [RCLike.re_to_complex] at h hre
  rw [integral_div, hre] at h
  exact (half_pos hpos).trans_le h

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

private lemma differentiableOn_rieszProj_ofReal {v : UnitAddCircle → ℝ}
    (hv : Integrable v haarAddCircle) :
    DifferentiableOn ℂ (rieszProj fun t ↦ (v t : ℂ)) (ball 0 1) :=
  differentiableOn_rieszProj (integrable_coe hv)

private lemma integral_norm_rieszProj_ofReal_le {v : UnitAddCircle → ℝ}
    (hv : Integrable v haarAddCircle) (hv0 : ∀ t, 0 ≤ v t) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    ∫ t : UnitAddCircle, ‖rieszProj (fun s ↦ (v s : ℂ)) (ρ * toCircle t)‖ ^ q ∂haarAddCircle
      ≤ (∫ t, v t ∂haarAddCircle) ^ q / Real.cos (q * π / 2) := by
  set g := rieszProj fun s ↦ (v s : ℂ) with hg
  set I := ∫ t, v t ∂haarAddCircle with hI
  have hI0 : 0 ≤ I := integral_nonneg hv0
  rcases hI0.eq_or_lt with h0 | hpos
  · have hg0 : ∀ t : UnitAddCircle, g (ρ * toCircle t) = 0 := fun t ↦ by
      rw [hg, rieszProj_eq_integral (integrable_coe hv) (mem_ball_zero_iff.1
        (ofReal_mul_toCircle_mem_ball ⟨hρ.1.le, hρ.2⟩ t))]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [(integral_eq_zero_iff_of_nonneg hv0 hv).1 h0.symm] with s hs
      simp [hs]
    simp [hg0, Real.zero_rpow hq.1.ne', ← h0]
  rw [← circleAverage_eq_integral_toCircle (fun z ↦ ‖g z‖ ^ q)]
  refine (circleAverage_norm_rpow_le_of_re_pos (differentiableOn_rieszProj_ofReal hv)
    (fun z hz ↦ re_rieszProj_pos hv hv0 hpos (mem_ball_zero_iff.1 hz)) hq hρ).trans_eq ?_
  have hg0 : g 0 = (I : ℂ) := by
    rw [hg, rieszProj_eq_integral (integrable_coe hv) (by simp)]
    simp only [zero_mul, sub_zero, inv_one, one_mul, hI]
    exact integral_ofReal
  change (g 0 ^ (q : ℂ)).re / _ = _
  rw [hg0, ← Complex.ofReal_cpow hI0, Complex.ofReal_re]

/-- The Riesz projection of a function written with four real functions. -/
private lemma rieszProj_eq_sub_add {v₁ v₂ v₃ v₄ : UnitAddCircle → ℝ}
    (h₁ : Integrable v₁ haarAddCircle) (h₂ : Integrable v₂ haarAddCircle)
    (h₃ : Integrable v₃ haarAddCircle) (h₄ : Integrable v₄ haarAddCircle)
    (hf : Integrable f haarAddCircle)
    (hu : ∀ t, f t = v₁ t - v₂ t + Complex.I * (v₃ t - v₄ t)) {z : ℂ} (hz : ‖z‖ < 1) :
    rieszProj f z = rieszProj (fun t ↦ (v₁ t : ℂ)) z - rieszProj (fun t ↦ (v₂ t : ℂ)) z
      + Complex.I * (rieszProj (fun t ↦ (v₃ t : ℂ)) z - rieszProj (fun t ↦ (v₄ t : ℂ)) z) := by
  have h : ∀ {v : UnitAddCircle → ℝ}, Integrable v haarAddCircle →
      Integrable (fun t ↦ (1 - z * AddCircle.fourier (-1) t)⁻¹ * (v t : ℂ)) haarAddCircle :=
    fun hv ↦ integrable_cauchy_mul (integrable_coe hv) hz
  have h12 : Integrable (fun t ↦ (1 - z * AddCircle.fourier (-1) t)⁻¹ * (v₁ t : ℂ)
      - (1 - z * AddCircle.fourier (-1) t)⁻¹ * (v₂ t : ℂ)) haarAddCircle := (h h₁).sub (h h₂)
  have h34 : Integrable (fun t ↦ Complex.I * ((1 - z * AddCircle.fourier (-1) t)⁻¹ * (v₃ t : ℂ)
      - (1 - z * AddCircle.fourier (-1) t)⁻¹ * (v₄ t : ℂ))) haarAddCircle :=
    ((h h₃).sub (h h₄)).const_mul _
  rw [rieszProj_eq_integral hf hz, rieszProj_eq_integral (integrable_coe h₁) hz,
    rieszProj_eq_integral (integrable_coe h₂) hz, rieszProj_eq_integral (integrable_coe h₃) hz,
    rieszProj_eq_integral (integrable_coe h₄) hz, ← integral_sub (h h₁) (h h₂),
    ← integral_sub (h h₃) (h h₄), ← integral_const_mul, ← integral_add h12 h34]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  simp only [hu]
  ring

private lemma norm_add_rpow_le_add {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (a b : ℂ) :
    ‖a + b‖ ^ q ≤ ‖a‖ ^ q + ‖b‖ ^ q :=
  (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hq0).trans
    (Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) hq0 hq1)

private lemma integral_norm_rieszProj_rpow_le (hf : Integrable f haarAddCircle) {q : ℝ}
    (hq : q ∈ Ioo (0 : ℝ) 1) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    ∫ t : UnitAddCircle, ‖rieszProj f (ρ * toCircle t)‖ ^ q ∂haarAddCircle
      ≤ 4 / Real.cos (q * π / 2) * (∫ t, ‖f t‖ ∂haarAddCircle) ^ q := by
  have hcos : 0 < Real.cos (q * π / 2) := Real.cos_pos_of_mem_Ioo
    ⟨by nlinarith [hq.1, Real.pi_pos], by nlinarith [hq.2, Real.pi_pos]⟩
  have hρ' : ρ ∈ Ico (0 : ℝ) 1 := ⟨hρ.1.le, hρ.2⟩
  set v₁ : UnitAddCircle → ℝ := fun t ↦ max (f t).re 0
  set v₂ : UnitAddCircle → ℝ := fun t ↦ max (-(f t).re) 0
  set v₃ : UnitAddCircle → ℝ := fun t ↦ max (f t).im 0
  set v₄ : UnitAddCircle → ℝ := fun t ↦ max (-(f t).im) 0
  have c₁ : Integrable v₁ haarAddCircle := hf.re.pos_part
  have c₂ : Integrable v₂ haarAddCircle := hf.re.neg_part
  have c₃ : Integrable v₃ haarAddCircle := hf.im.pos_part
  have c₄ : Integrable v₄ haarAddCircle := hf.im.neg_part
  set g : (UnitAddCircle → ℝ) → UnitAddCircle → ℝ := fun v t ↦
    ‖rieszProj (fun s ↦ (v s : ℂ)) (ρ * toCircle t)‖ ^ q
  have hci : ∀ {w : UnitAddCircle → ℂ}, Integrable w haarAddCircle →
      Integrable (fun t : UnitAddCircle ↦ ‖rieszProj w (ρ * toCircle t)‖ ^ q) haarAddCircle :=
    fun hw ↦ ((continuous_comp_radius (differentiableOn_rieszProj hw) hρ').norm.rpow_const
      fun _ ↦ Or.inr hq.1.le).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hbound : ∀ {v : UnitAddCircle → ℝ}, Integrable v haarAddCircle → (∀ t, 0 ≤ v t) →
      (∀ t, v t ≤ ‖f t‖) → ∫ t, g v t ∂haarAddCircle
        ≤ (∫ t, ‖f t‖ ∂haarAddCircle) ^ q / Real.cos (q * π / 2) := by
    intro v hv hv0 hvu
    refine (integral_norm_rieszProj_ofReal_le hv hv0 hq hρ).trans ?_
    gcongr
    · exact integral_nonneg hv0
    · exact hq.1.le
    · exact hf.norm
    · exact hvu
  have hdec : ∀ t : UnitAddCircle, ‖rieszProj f (ρ * toCircle t)‖ ^ q
      ≤ g v₁ t + g v₂ t + g v₃ t + g v₄ t := by
    intro t
    have hz := mem_ball_zero_iff.1 (ofReal_mul_toCircle_mem_ball hρ' t)
    have hut : ∀ s, f s = (v₁ s : ℂ) - v₂ s + Complex.I * (v₃ s - v₄ s) := fun s ↦ by
      simp only [v₁, v₂, v₃, v₄, ← Complex.ofReal_sub, max_zero_sub_max_neg_zero_eq_self]
      rw [mul_comm, Complex.re_add_im]
    have hadd := norm_add_rpow_le_add hq.1.le hq.2.le
    have hsubq : ∀ x y : ℂ, ‖x - y‖ ^ q ≤ ‖x‖ ^ q + ‖y‖ ^ q := fun x y ↦ by
      simpa only [sub_eq_add_neg, norm_neg] using hadd x (-y)
    rw [rieszProj_eq_sub_add c₁ c₂ c₃ c₄ hf hut hz]
    refine (hadd _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul]
    simp only [g]
    linarith [hsubq (rieszProj (fun s ↦ (v₁ s : ℂ)) (ρ * toCircle t))
      (rieszProj (fun s ↦ (v₂ s : ℂ)) (ρ * toCircle t)),
      hsubq (rieszProj (fun s ↦ (v₃ s : ℂ)) (ρ * toCircle t))
      (rieszProj (fun s ↦ (v₄ s : ℂ)) (ρ * toCircle t))]
  have i₁ : Integrable (g v₁) haarAddCircle := hci (integrable_coe c₁)
  have i₂ : Integrable (g v₂) haarAddCircle := hci (integrable_coe c₂)
  have i₃ : Integrable (g v₃) haarAddCircle := hci (integrable_coe c₃)
  have i₄ : Integrable (g v₄) haarAddCircle := hci (integrable_coe c₄)
  have i₁₂ : Integrable (fun t ↦ g v₁ t + g v₂ t) haarAddCircle := i₁.add i₂
  have i₁₃ : Integrable (fun t ↦ g v₁ t + g v₂ t + g v₃ t) haarAddCircle := i₁₂.add i₃
  have i₁₄ : Integrable (fun t ↦ g v₁ t + g v₂ t + g v₃ t + g v₄ t) haarAddCircle := i₁₃.add i₄
  refine (integral_mono (hci hf) i₁₄ hdec).trans ?_
  rw [integral_add i₁₃ i₄, integral_add i₁₂ i₃, integral_add i₁ i₂]
  have b₁ := hbound c₁ (fun t ↦ le_max_right _ _) fun t ↦
    max_le ((le_abs_self _).trans (Complex.abs_re_le_norm _)) (norm_nonneg _)
  have b₂ := hbound c₂ (fun t ↦ le_max_right _ _) fun t ↦
    max_le ((neg_le_abs _).trans (Complex.abs_re_le_norm _)) (norm_nonneg _)
  have b₃ := hbound c₃ (fun t ↦ le_max_right _ _) fun t ↦
    max_le ((le_abs_self _).trans (Complex.abs_im_le_norm _)) (norm_nonneg _)
  have b₄ := hbound c₄ (fun t ↦ le_max_right _ _) fun t ↦
    max_le ((neg_le_abs _).trans (Complex.abs_im_le_norm _)) (norm_nonneg _)
  refine (add_le_add (add_le_add (add_le_add b₁ b₂) b₃) b₄).trans_eq ?_
  ring

private lemma eLpNorm_one_eq_ofReal_integral {h : UnitAddCircle → ℂ}
    (hh : Integrable h haarAddCircle) :
    eLpNorm h 1 haarAddCircle = ENNReal.ofReal (∫ t, ‖h t‖ ∂haarAddCircle) := by
  rw [eLpNorm_one_eq_lintegral_eNorm hh.aestronglyMeasurable,
    ofReal_integral_norm_eq_lintegral_eNorm hh]

private lemma rpow_inv_four_div_le {q : ℝ} (hq : 1 / 2 ≤ q) (hq1 : q < 1) :
    (4 / (1 - q)) ^ (1 / q) ≤ 48 / (1 - q) := by
  set x := 1 - q with hx
  have hx0 : 0 < x := by rw [hx]; linarith
  have hq0 : 0 < q := by linarith
  have h1 : (4 : ℝ) ^ (1 / q) ≤ 16 := by
    refine (Real.rpow_le_rpow_of_exponent_le (y := 1 / q) (z := 2) (by norm_num) ?_).trans
      (by norm_num)
    rw [div_le_iff₀ hq0]
    linarith
  have h2 : (x⁻¹) ^ (1 / q) ≤ 3 / x := by
    have h3 : (x⁻¹) ^ (1 / q) = x⁻¹ * Real.exp (-(x * Real.log x) / q) := by
      rw [Real.rpow_def_of_pos (inv_pos.2 hx0), Real.log_inv]
      conv_rhs => rw [← Real.exp_log (inv_pos.2 hx0), Real.log_inv, ← Real.exp_add]
      congr 1
      have := hq0.ne'
      field_simp
      rw [hx]
      ring
    have h4 : -(x * Real.log x) / q ≤ 1 := by
      rw [div_le_one hq0]
      have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.2 hx0)) hx0.le
      rw [Real.log_inv, mul_sub, mul_inv_cancel₀ hx0.ne', mul_neg, mul_one] at this
      linarith
    have h5 : Real.exp (-(x * Real.log x) / q) ≤ 3 :=
      (Real.exp_le_exp.2 h4).trans Real.exp_one_lt_d9.le |>.trans (by norm_num)
    rw [h3, div_eq_inv_mul (3 : ℝ)]
    exact mul_le_mul_of_nonneg_left h5 (inv_nonneg.2 hx0.le)
  rw [div_eq_mul_inv (4 : ℝ), Real.mul_rpow (by norm_num) (inv_nonneg.2 hx0.le)]
  refine (mul_le_mul h1 h2 (Real.rpow_nonneg (inv_nonneg.2 hx0.le) _) (by norm_num)).trans_eq ?_
  ring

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
  rw [eLpNorm_circle_eq hq0 hc, eLpNorm_one_eq_ofReal_integral hf,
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

private lemma radialLimit_eq_of_tendsto {g : ℂ → ℂ} {t : UnitAddCircle} {w : ℂ}
    (h : Tendsto (fun r : ℝ ↦ g (r * toCircle t)) (𝓝[<] 1) (𝓝 w)) : radialLimit g t = w :=
  h.limUnder_eq

private lemma radialLimit_eq_zero {g : ℂ → ℂ} (h : EqOn g 0 (ball 0 1)) (t : UnitAddCircle) :
    radialLimit g t = 0 := by
  refine radialLimit_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  exact (h (ofReal_mul_toCircle_mem_ball ⟨hr.1.le, hr.2⟩ t)).symm

/-- The integrals of `‖g‖ ^ q` on the circles are bounded by the Hardy norm. -/
private lemma lintegral_rpow_circle_le {g : ℂ → ℂ} {q : ℝ} (hq : 0 < q) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) (hg : DifferentiableOn ℂ g (ball 0 1)) :
    ∫⁻ t : UnitAddCircle, ‖g (r * toCircle t)‖ₑ ^ q ∂haarAddCircle
      ≤ hardyNorm (ENNReal.ofReal q) g ^ q := by
  have h : eLpNorm (fun t : UnitAddCircle ↦ g (r * toCircle t)) (ENNReal.ofReal q)
      haarAddCircle ≤ hardyNorm (ENNReal.ofReal q) g :=
    le_iSup₂ (f := fun ρ (_ : ρ ∈ Ioo (0 : ℝ) 1) ↦ eLpNorm
      (fun t : UnitAddCircle ↦ g (ρ * toCircle t)) (ENNReal.ofReal q) haarAddCircle) r hr
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq).ne'
    ENNReal.ofReal_ne_top
    (continuous_comp_radius hg ⟨hr.1.le, hr.2⟩).aestronglyMeasurable,
    ENNReal.toReal_ofReal hq.le, one_div] at h
  exact (ENNReal.rpow_inv_le_iff hq).1 h

private lemma log_le_rpow_div {x q : ℝ} (hx : 0 ≤ x) (hq : 0 < q) : Real.log x ≤ x ^ q / q := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, Real.log_zero, Real.zero_rpow hq.ne', zero_div]
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h q)
  rw [Real.log_rpow h] at h1
  rw [le_div_iff₀ hq, mul_comm]
  linarith

private lemma tendsto_ofReal_neg_log_top {x : ℕ → ℝ} (hx : ∀ n, 0 < x n)
    (h : Tendsto x atTop (𝓝 0)) :
    Tendsto (fun n ↦ ENNReal.ofReal (-Real.log (x n))) atTop (𝓝 ∞) :=
  ENNReal.tendsto_ofReal_atTop.comp (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.2 ⟨h, Eventually.of_forall hx⟩)))

/-- A bound of the negative part by a bound of the positive part and of the integral. -/
private lemma lintegral_ofReal_neg_le {u : UnitAddCircle → ℝ} (huc : Continuous u)
    {M : ℝ≥0∞} {L : ℝ} (hM : ∫⁻ t, ENNReal.ofReal (u t) ∂haarAddCircle ≤ M)
    (hL : L ≤ ∫ t, u t ∂haarAddCircle) :
    ∫⁻ t, ENNReal.ofReal (-u t) ∂haarAddCircle ≤ M + ENNReal.ofReal (-L) := by
  have hi : Integrable u haarAddCircle :=
    huc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hp : Integrable (fun t ↦ max (u t) 0) haarAddCircle := hi.pos_part
  have hm : Integrable (fun t ↦ max (-u t) 0) haarAddCircle := hi.neg_part
  have he : ∀ v : UnitAddCircle → ℝ, Integrable (fun t ↦ max (v t) 0) haarAddCircle →
      ∫⁻ t, ENNReal.ofReal (v t) ∂haarAddCircle =
        ENNReal.ofReal (∫ t, max (v t) 0 ∂haarAddCircle) := fun v hv ↦ by
    rw [ofReal_integral_eq_lintegral_ofReal hv (ae_of_all _ fun _ ↦ le_max_right _ _)]
    refine lintegral_congr fun t ↦ ?_
    rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
  have hdiff : ∫ t, max (-u t) 0 ∂haarAddCircle =
      ∫ t, max (u t) 0 ∂haarAddCircle - ∫ t, u t ∂haarAddCircle := by
    rw [← integral_sub hp hi]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    change max (-u t) 0 = max (u t) 0 - u t
    rcases le_total 0 (u t) with h0 | h0
    · rw [max_eq_left h0, max_eq_right (neg_nonpos.2 h0), sub_self]
    · rw [max_eq_right h0, max_eq_left (neg_nonneg.2 h0), zero_sub]
  rw [he _ hm, hdiff]
  refine (ENNReal.ofReal_le_ofReal (sub_le_sub_left hL _)).trans ?_
  rw [sub_eq_add_neg]
  refine ENNReal.ofReal_add_le.trans (add_le_add ?_ le_rfl)
  rwa [← he _ hp]

/-- The logarithm of the radial limits of a nonzero function of `H^q` is integrable. -/
theorem integrable_log_radialLimit {g : ℂ → ℂ} {q : ℝ} (hq : 0 < q)
    (hg : MemHardy (ENNReal.ofReal q) g) (hg0 : ¬ EqOn g 0 (ball 0 1)) :
    Integrable (fun t ↦ Real.log ‖radialLimit g t‖) haarAddCircle ∧
      ∀ᵐ t ∂haarAddCircle, radialLimit g t ≠ 0 := by
  have hd := hg.differentiableOn
  set h := radialLimit g with hh
  have hhm : AEStronglyMeasurable h haarAddCircle := aestronglyMeasurable_radialLimit hq hg
  set M := hardyNorm (ENNReal.ofReal q) g ^ q
  have hMt : M ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hq.le hg.hardyNorm_lt_top.ne
  obtain ⟨ρ₀, hρ₀, hρ₀1, hz₀⟩ := exists_seq_radius hd hg0
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hρ₀1.eventually (Ici_mem_nhds (by norm_num :
    (1 / 2 : ℝ) < 1)))
  set ρ : ℕ → ℝ := fun n ↦ ρ₀ (n + N)
  have hρ : ∀ n, ρ n ∈ Ioo (0 : ℝ) 1 := fun n ↦ hρ₀ _
  have hρ' : ∀ n, ρ n ∈ Ico (0 : ℝ) 1 := fun n ↦ ⟨(hρ n).1.le, (hρ n).2⟩
  have hρ1 : Tendsto ρ atTop (𝓝 1) := hρ₀1.comp (tendsto_add_atTop_nat N)
  have hne : ∀ n (t : UnitAddCircle), g (ρ n * toCircle t) ≠ 0 := fun n t ↦
    hz₀ (n + N) _ (by
      rw [mem_sphere_zero_iff_norm, norm_mul, Circle.norm_coe, mul_one,
        Complex.norm_of_nonneg (hρ₀ _).1.le])
  set u : ℕ → UnitAddCircle → ℝ := fun n t ↦ Real.log ‖g (ρ n * toCircle t)‖
  have huc : ∀ n, Continuous (u n) := fun n ↦
    (continuous_comp_radius hd (hρ' n)).norm.log fun t ↦ norm_ne_zero_iff.2 (hne n t)
  obtain ⟨L, hL⟩ := (hd.analyticOnNhd isOpen_ball).exists_forall_le_circleAverage_log_norm
    (by norm_num : (0 : ℝ) < 1 / 2)
  have hpos : ∀ x : ℂ, ENNReal.ofReal (Real.log ‖x‖) ≤ ‖x‖ₑ ^ q * ENNReal.ofReal q⁻¹ := by
    intro x
    refine (ENNReal.ofReal_le_ofReal (log_le_rpow_div (norm_nonneg x) hq)).trans_eq ?_
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le, ofReal_norm]
  set K := M * ENNReal.ofReal q⁻¹ + ENNReal.ofReal (-L)
  have hKt : K ≠ ∞ := ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top hMt ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
  have hbound : ∀ n, ∫⁻ t, ENNReal.ofReal (-u n t) ∂haarAddCircle ≤ K := by
    intro n
    refine lintegral_ofReal_neg_le (huc n) ?_ ?_
    · refine (lintegral_mono fun t ↦ hpos _).trans ?_
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul' (lintegral_rpow_circle_le hq (hρ n) hd) le_rfl
    · refine (hL (ρ n) ⟨hN _ (Nat.le_add_left _ _), (hρ n).2⟩).trans_eq ?_
      exact circleAverage_eq_integral_toCircle (fun z ↦ Real.log ‖g z‖) (ρ n)
  set F : ℕ → UnitAddCircle → ℝ≥0∞ := fun n t ↦ ENNReal.ofReal (-u n t)
  have hFm : ∀ n, Measurable (F n) := fun n ↦
    ENNReal.measurable_ofReal.comp (huc n).measurable.neg
  have hfatou : ∫⁻ t, liminf (fun n ↦ F n t) atTop ∂haarAddCircle ≤ K :=
    (lintegral_liminf_le hFm).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall hbound))
  have hfin : ∀ᵐ t ∂haarAddCircle, liminf (fun n ↦ F n t) atTop < ∞ :=
    ae_lt_top (.liminf hFm) (ne_top_of_le_ne_top hKt hfatou)
  have hrad : Tendsto ρ atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.2 ⟨hρ1, Eventually.of_forall fun n ↦ (hρ n).2⟩
  have hae : ∀ᵐ t ∂haarAddCircle, h t ≠ 0 ∧
      liminf (fun n ↦ F n t) atTop = ENNReal.ofReal (-Real.log ‖h t‖) := by
    filter_upwards [ae_tendsto_radialLimit hq hg, hfin] with t ht htF
    have ht' : Tendsto (fun n ↦ ‖g (ρ n * toCircle t)‖) atTop (𝓝 ‖h t‖) :=
      (ht.comp hrad).norm
    have h0 : h t ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at ht'
      have := tendsto_ofReal_neg_log_top (fun n ↦ norm_pos_iff.2 (hne n t)) ht'
      exact htF.ne this.liminf_eq
    refine ⟨h0, Tendsto.liminf_eq (ENNReal.tendsto_ofReal ?_)⟩
    exact (ht'.log (norm_ne_zero_iff.2 h0)).neg
  refine ⟨⟨?_, ?_⟩, hae.mono fun t ht ↦ ht.1⟩
  · exact (Real.measurable_log.comp_aemeasurable
      hhm.norm.aemeasurable).aestronglyMeasurable
  have h1 : ∫⁻ t, ENNReal.ofReal (Real.log ‖h t‖) ∂haarAddCircle ≠ ∞ := by
    have he : eLpNorm h (ENNReal.ofReal q) haarAddCircle < ∞ := by
      rw [hh, eLpNorm_radialLimit hq hg]
      exact hg.hardyNorm_lt_top
    have h2 := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top
      (ENNReal.ofReal_pos.2 hq).ne' ENNReal.ofReal_ne_top he
    rw [ENNReal.toReal_ofReal hq.le] at h2
    refine ne_top_of_le_ne_top ?_ (lintegral_mono fun t ↦ hpos (h t))
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top h2.ne ENNReal.ofReal_ne_top
  have h2 : ∫⁻ t, ENNReal.ofReal (-Real.log ‖h t‖) ∂haarAddCircle ≠ ∞ := by
    refine ne_top_of_le_ne_top hKt (le_of_eq_of_le (lintegral_congr_ae ?_) hfatou)
    exact hae.mono fun t ht ↦ ht.2.symm
  have hm1 : AEMeasurable (fun t ↦ ENNReal.ofReal (Real.log ‖h t‖)) haarAddCircle :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (Real.measurable_log.comp_aemeasurable hhm.norm.aemeasurable)
  change ∫⁻ t, ‖Real.log ‖h t‖‖ₑ ∂haarAddCircle < ∞
  refine lt_of_le_of_lt (lintegral_mono fun t ↦ ?_) (lt_of_eq_of_lt
    (lintegral_add_left' hm1 fun t ↦ ENNReal.ofReal (-Real.log ‖h t‖))
    (ENNReal.add_lt_top.2 ⟨h1.lt_top, h2.lt_top⟩))
  rw [Real.eNorm_eq_ofReal_abs]
  rcases le_total 0 (Real.log ‖h t‖) with h0 | h0
  · rw [abs_of_nonneg h0]
    exact le_self_add
  · rw [abs_of_nonpos h0]
    exact le_add_self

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

private lemma tendsto_rpow_sub_one_div {x : ℝ} (hx : 0 < x) :
    Tendsto (fun s : ℝ ↦ (x ^ s - 1) / s) (𝓝[>] 0) (𝓝 (Real.log x)) := by
  have h := (Real.hasStrictDerivAt_const_rpow hx 0).hasDerivAt.tendsto_slope_zero_right
  simpa [Real.rpow_zero, div_eq_inv_mul] using h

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
      exact tendsto_rpow_sub_one_div hx
  have key : ∀ s ∈ Ioc 0 q, m ≤ Real.log (∫ x, a x ^ s ∂μ) / s ∧
      Real.log (∫ x, a x ^ s ∂μ) / s ≤ ∫ x, (a x ^ s - 1) / s ∂μ ∧ 0 < ∫ x, a x ^ s ∂μ := by
    intro s hs
    have he : ∀ᵐ x ∂μ, Real.exp (s * Real.log (a x)) = a x ^ s := by
      filter_upwards [ha] with x hx
      rw [Real.rpow_def_of_pos hx, mul_comm]
    have hj := exp_integral_mul_le (μ := μ) (p := fun _ ↦ 1)
      (a := fun x ↦ s * Real.log (a x)) (fun _ ↦ zero_le_one) (by simp)
      (by simpa using hlog.const_mul s)
      (by simpa using (hai s hs).congr (he.mono fun x hx ↦ hx.symm))
    simp only [one_mul] at hj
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

private lemma integral_toCircle_eq_apply_zero {h : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (closedBall 0 1)) :
    ∫ t : UnitAddCircle, h (toCircle t) ∂haarAddCircle = h 0 := by
  have h1 := circleAverage_eq_integral_toCircle h 1
  simp only [Complex.ofReal_one, one_mul] at h1
  have hd : DiffContOnCl ℂ h (ball 0 |1|) := by
    refine DifferentiableOn.diffContOnCl_ball (U := closedBall 0 1) ?_ (by rw [abs_one])
    exact hh.differentiableOn
  rw [← h1, hd.circleAverage]

private lemma integral_norm_le_of_eLpNorm_one_le {F f : UnitAddCircle → ℂ}
    (hF : Integrable F haarAddCircle) (hf : Integrable f haarAddCircle)
    (h : eLpNorm F 1 haarAddCircle ≤ eLpNorm f 1 haarAddCircle) :
    ∫ t, ‖F t‖ ∂haarAddCircle ≤ ∫ t, ‖f t‖ ∂haarAddCircle := by
  rw [eLpNorm_one_eq_ofReal_integral hF, eLpNorm_one_eq_ofReal_integral hf] at h
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ norm_nonneg _)).1 h

/-- `log ‖g‖` on a circle of radius `ρ < 1` is integrable and `g` has no zeros a.e. there. -/
private lemma integrable_log_circle {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    (hg0 : ¬ EqOn g 0 (ball 0 1)) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    Integrable (fun t : UnitAddCircle ↦ Real.log ‖g (ρ * toCircle t)‖) haarAddCircle ∧
      ∀ᵐ t : UnitAddCircle ∂haarAddCircle, g (ρ * toCircle t) ≠ 0 := by
  set gρ : ℂ → ℂ := fun z ↦ g (ρ * z) with hgρ
  have hmap : MapsTo (fun z : ℂ ↦ (ρ : ℂ) * z) (ball 0 1) (ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_of_nonneg hρ.1.le]
    exact (mul_le_of_le_one_right hρ.1.le hz.le).trans_lt hρ.2
  have hd : DifferentiableOn ℂ gρ (ball 0 1) :=
    hg.comp (differentiableOn_id.const_mul _) hmap
  have hH : MemHardy (ENNReal.ofReal 1) gρ := by
    refine ⟨hd, ?_⟩
    rw [hgρ, hardyNorm_dilate hg (ENNReal.ofReal_pos.2 one_pos).ne' hρ]
    exact ((continuous_comp_radius hg ⟨hρ.1.le, hρ.2⟩).memLp_of_hasCompactSupport
      (.of_compactSpace _)).eLpNorm_lt_top
  have h0 : ¬ EqOn gρ 0 (ball 0 1) := by
    intro h
    refine hg0 ((hg.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball 0 1).isPreconnected (mem_ball_self one_pos) ?_)
    filter_upwards [ball_mem_nhds (0 : ℂ) hρ.1] with z hz
    have hρ0 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.1.ne'
    have h1 : z / ρ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff] at hz ⊢
      rwa [norm_div, Complex.norm_of_nonneg hρ.1.le, div_lt_one hρ.1]
    have h2 : g (ρ * (z / ρ)) = 0 := h h1
    rwa [mul_div_cancel₀ _ hρ0] at h2
  have hrad : ∀ t : UnitAddCircle, radialLimit gρ t = g (ρ * toCircle t) := by
    intro t
    refine radialLimit_eq_of_tendsto ?_
    have hc : ContinuousAt (fun r : ℝ ↦ gρ (r * toCircle t)) 1 := by
      have h1 : ContinuousAt g (ρ * ((1 : ℝ) * toCircle t)) := by
        refine (hg.differentiableAt (isOpen_ball.mem_nhds ?_)).continuousAt
        rw [Complex.ofReal_one, one_mul]
        exact ofReal_mul_toCircle_mem_ball ⟨hρ.1.le, hρ.2⟩ t
      exact ContinuousAt.comp (g := g) (f := fun r : ℝ ↦ (ρ : ℂ) * (r * toCircle t)) h1
        (by fun_prop)
    have h2 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
    simpa only [hgρ, Complex.ofReal_one, one_mul] using h2
  have h := integrable_log_radialLimit one_pos hH h0
  simp only [hrad] at h
  exact h

/-- The inequality (19) on the circles of radius `ρ < 1`, for every `f ∈ L¹(𝕋)`. -/
theorem logInequality_circle (hf : Integrable f haarAddCircle) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (h0 : ¬ EqOn (rieszProj f) 0 (ball 0 1)) :
    Real.exp (∫ t : UnitAddCircle, Real.log ‖rieszProj f (ρ * toCircle t)‖ ∂haarAddCircle) ≤
      ∫ t, ‖f t‖ ∂haarAddCircle := by
  set g := rieszProj f
  have hg : DifferentiableOn ℂ g (ball 0 1) := differentiableOn_rieszProj hf
  obtain ⟨r, hr, hr1, hrz⟩ := exists_seq_radius hg h0
  obtain ⟨n, hn⟩ := (hr1.eventually (Ioi_mem_nhds hρ.2)).exists
  set ρ' := r n
  have hρ' : ρ' ∈ Ioo (0 : ℝ) 1 := hr n
  have hρ'0 : (ρ' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ'.1.ne'
  obtain ⟨E, hE, hE0, hle, heq⟩ := exists_zeroFree_majorant hg hρ' (hrz n)
  have hmem : ∀ z ∈ closedBall (0 : ℂ) 1, (ρ' : ℂ) * z ∈ ball (0 : ℂ) 1 := fun z hz ↦ by
    rw [mem_closedBall_zero_iff] at hz
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hρ'.1.le]
    exact (mul_le_of_le_one_right hρ'.1.le hz).trans_lt hρ'.2
  have hdil : ∀ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 1) →
      AnalyticOnNhd ℂ (fun z ↦ h (ρ' * z)) (closedBall 0 1) := fun h hh z hz ↦
    AnalyticAt.comp (g := h) (f := fun z ↦ (ρ' : ℂ) * z)
      ((hh.analyticOnNhd isOpen_ball) _ (hmem z hz)) (analyticAt_const.mul analyticAt_id)
  obtain ⟨k, hk, hk0, hsplit⟩ := exists_poisson_split le_rfl (memLp_one_iff_integrable.2 hf)
  set B : ℂ → ℂ := fun z ↦ g (ρ' * z) / E z with hBdef
  have hB : AnalyticOnNhd ℂ B (closedBall 0 1) := fun z hz ↦
    (hdil g hg z hz).div (hE z hz) (hE0 z hz)
  have hcirc : ∀ t : UnitAddCircle, (toCircle t : ℂ) ∈ sphere (0 : ℂ) 1 := fun t ↦ by
    rw [mem_sphere_zero_iff_norm, Circle.norm_coe]
  have hBE : ∀ z ∈ closedBall (0 : ℂ) 1, B z * E z = g (ρ' * z) := fun z hz ↦
    div_mul_cancel₀ _ (hE0 z hz)
  have hB1 : ∀ t : UnitAddCircle, ‖B (toCircle t)‖ = 1 := fun t ↦ by
    have hz := sphere_subset_closedBall (hcirc t)
    rw [hBdef]
    simp only
    rw [norm_div, heq _ (hcirc t), div_self (norm_ne_zero_iff.2 (hE0 _ hz))]
  have hc : ∀ h : ℂ → ℂ, ContinuousOn h (closedBall 0 1) →
      Continuous fun t : UnitAddCircle ↦ h (toCircle t) := fun h hh ↦
    hh.comp_continuous continuous_toCircle_coe fun t ↦ sphere_subset_closedBall (hcirc t)
  have hgc := hc _ (hdil g hg).continuousOn
  have hKc := hc _ (hdil k hk).continuousOn
  have hBc := hc _ hB.continuousOn
  have hEc := hc _ hE.continuousOn
  set F : UnitAddCircle → ℂ := fun t ↦ g (ρ' * toCircle t) +
    starRingEnd ℂ (k (ρ' * toCircle t)) with hF
  have hFc : Continuous F := hgc.add (Complex.continuous_conj.comp hKc)
  have hint : ∀ h : UnitAddCircle → ℂ, Continuous h → Integrable h haarAddCircle := fun h hh ↦
    hh.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hFf : ∫ t, ‖F t‖ ∂haarAddCircle ≤ ∫ t, ‖f t‖ ∂haarAddCircle :=
    integral_norm_le_of_eLpNorm_one_le (hint F hFc) hf (hsplit ρ' hρ')
  have hpt : ∀ t : UnitAddCircle, starRingEnd ℂ (B (toCircle t)) * F t = E (toCircle t) +
      starRingEnd ℂ (B (toCircle t) * k (ρ' * toCircle t)) := by
    intro t
    have h1 : starRingEnd ℂ (B (toCircle t)) * B (toCircle t) = 1 := by
      rw [Complex.conj_mul', hB1, Complex.ofReal_one, one_pow]
    rw [hF]
    simp only
    rw [← hBE _ (sphere_subset_closedBall (hcirc t)), map_mul, mul_add, ← mul_assoc, h1,
      one_mul]
  have hpair : ∫ t : UnitAddCircle, starRingEnd ℂ (B (toCircle t)) * F t ∂haarAddCircle
      = E 0 := by
    have h2 := integral_toCircle_eq_apply_zero (h := fun z ↦ B z * k (ρ' * z))
      (hB.mul (hdil k hk))
    rw [integral_congr_ae (ae_of_all _ hpt), integral_add, integral_conj, h2,
      integral_toCircle_eq_apply_zero hE]
    · rw [mul_zero, hk0, mul_zero, map_zero, add_zero]
    · exact hint _ hEc
    · exact hint _ (Complex.continuous_conj.comp (hBc.mul hKc))
  have hE00 : ‖E 0‖ ≤ ∫ t, ‖f t‖ ∂haarAddCircle := by
    rw [← hpair]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq_of_le ?_ hFf)
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    change ‖starRingEnd ℂ (B (toCircle t)) * F t‖ = ‖F t‖
    rw [norm_mul, RCLike.norm_conj, hB1, one_mul]
  set σ := ρ / ρ' with hσdef
  have hσ : σ ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hρ.1 hρ'.1, (div_lt_one hρ'.1).2 hn⟩
  have hσb : closedBall (0 : ℂ) |σ| ⊆ closedBall 0 1 :=
    closedBall_subset_closedBall (by rw [abs_of_pos hσ.1]; exact hσ.2.le)
  have hmv : ∫ t : UnitAddCircle, Real.log ‖E (σ * toCircle t)‖ ∂haarAddCircle
      = Real.log ‖E 0‖ := by
    rw [← circleAverage_eq_integral_toCircle (fun z ↦ Real.log ‖E z‖)]
    exact InnerProductSpace.HarmonicOnNhd.circleAverage_eq fun z hz ↦
      (hE z (hσb hz)).harmonicAt_log_norm (hE0 z (hσb hz))
  have hσmem : ∀ t : UnitAddCircle, (σ : ℂ) * toCircle t ∈ closedBall (0 : ℂ) 1 := fun t ↦
    ball_subset_closedBall (ofReal_mul_toCircle_mem_ball ⟨hσ.1.le, hσ.2⟩ t)
  have hEσ : Integrable (fun t : UnitAddCircle ↦ Real.log ‖E (σ * toCircle t)‖)
      haarAddCircle := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (.of_compactSpace _)
    refine (hE.continuousOn.comp_continuous (continuous_const.mul continuous_toCircle_coe)
      hσmem).norm.log fun t ↦ norm_ne_zero_iff.2 (hE0 _ (hσmem t))
  obtain ⟨hgi, hgne⟩ := integrable_log_circle hg h0 hρ
  have hmono : ∫ t : UnitAddCircle, Real.log ‖g (ρ * toCircle t)‖ ∂haarAddCircle
      ≤ Real.log ‖E 0‖ := by
    rw [← hmv]
    refine integral_mono_ae hgi hEσ ?_
    filter_upwards [hgne] with t ht
    refine Real.log_le_log (norm_pos_iff.2 ht) (le_of_eq_of_le ?_ (hle _ (hσmem t)))
    rw [hσdef, Complex.ofReal_div, ← mul_assoc, mul_div_cancel₀ _ hρ'0]
  refine (Real.exp_le_exp.2 hmono).trans ?_
  rwa [Real.exp_log (norm_pos_iff.2 (hE0 0 (mem_closedBall_self zero_le_one)))]

/-- Fatou's lemma for nonnegative functions whose integrals are bounded by a convergent
sequence. -/
private lemma le_of_integral_le_of_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : ℕ → α → ℝ} {G : α → ℝ} {b : ℕ → ℝ} {c : ℝ} (hF : ∀ n x, 0 ≤ F n x)
    (hG : ∀ x, 0 ≤ G x) (hFi : ∀ n, Integrable (F n) μ) (hGi : Integrable G μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 (G x))) (hb : Tendsto b atTop (𝓝 c))
    (h : ∀ᶠ n in atTop, ∫ x, F n x ∂μ ≤ b n) : ∫ x, G x ∂μ ≤ c := by
  have hc : 0 ≤ c := ge_of_tendsto hb (h.mono fun n hn ↦ (integral_nonneg (hF n)).trans hn)
  have hm : ∀ n, AEMeasurable (fun x ↦ ENNReal.ofReal (F n x)) μ := fun n ↦
    ENNReal.measurable_ofReal.comp_aemeasurable (hFi n).aestronglyMeasurable.aemeasurable
  have h1 : ∫⁻ x, ENNReal.ofReal (G x) ∂μ ≤ ENNReal.ofReal c := by
    have h2 : ∫⁻ x, ENNReal.ofReal (G x) ∂μ =
        ∫⁻ x, liminf (fun n ↦ ENNReal.ofReal (F n x)) atTop ∂μ := by
      refine lintegral_congr_ae (hlim.mono fun x hx ↦ ?_)
      exact (ENNReal.tendsto_ofReal hx).liminf_eq.symm
    rw [h2, ← (ENNReal.tendsto_ofReal hb).liminf_eq]
    refine (lintegral_liminf_le' hm).trans (liminf_le_liminf (h.mono fun n hn ↦ ?_))
    rw [← ofReal_integral_eq_lintegral_ofReal (hFi n) (ae_of_all _ (hF n))]
    exact ENNReal.ofReal_le_ofReal hn
  rw [← ofReal_integral_eq_lintegral_ofReal hGi (ae_of_all _ hG)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff hc).1 h1

/-- The inequality `log ‖g(ρ z)‖ ≤ P[log ‖g(ρ ·)‖](z)` for a radius without zeros. -/
private lemma log_norm_dilate_le {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1)) {ρ : ℝ}
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) (h0 : ∀ z ∈ sphere (0 : ℂ) ρ, g z ≠ 0) {z : ℂ} (hz : ‖z‖ < 1)
    (hgz : g (ρ * z) ≠ 0) :
    Real.log ‖g (ρ * z)‖ ≤ ∫ s : UnitAddCircle,
      poissonKernel 0 z (toCircle s) * Real.log ‖g (ρ * toCircle s)‖ ∂haarAddCircle := by
  obtain ⟨G, hG, hG0, hle, heq⟩ := exists_zeroFree_majorant hg hρ h0
  have hz' : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
  refine (Real.log_le_log (norm_pos_iff.2 hgz) (hle z hz')).trans_eq ?_
  have hh : InnerProductSpace.HarmonicOnNhd (fun z ↦ Real.log ‖G z‖) (closedBall 0 1) :=
    fun x hx ↦ (hG x hx).harmonicAt_log_norm (hG0 x hx)
  have h := hh.circleAverage_poissonKernel_smul (mem_ball_zero_iff.2 hz)
  rw [circleAverage_eq_integral_toCircle _ 1] at h
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  simp only [Complex.ofReal_one, one_mul, Pi.smul_apply', smul_eq_mul]
  rw [heq _ (by rw [mem_sphere_zero_iff_norm, Circle.norm_coe])]

/-- The positive parts of `log ‖g‖` converge under the integral, by the radial maximal
function. -/
private lemma tendsto_integral_mul_posLog {g : ℂ → ℂ} (hH : MemHardy (ENNReal.ofReal 1) g)
    {P u : UnitAddCircle → ℝ} (hPc : Continuous P) {r : ℕ → ℝ}
    (hrI : ∀ n, r n ∈ Ico (0 : ℝ) 1)
    (hvc : ∀ n, Continuous fun t : UnitAddCircle ↦ Real.log ‖g (r n * toCircle t)‖)
    (hlim : ∀ᵐ s : UnitAddCircle ∂haarAddCircle,
      Tendsto (fun n ↦ Real.log ‖g (r n * toCircle s)‖) atTop (𝓝 (u s))) :
    Tendsto (fun n ↦ ∫ s : UnitAddCircle, P s * max (Real.log ‖g (r n * toCircle s)‖) 0
      ∂haarAddCircle) atTop (𝓝 (∫ s, P s * max (u s) 0 ∂haarAddCircle)) := by
  have hg := hH.differentiableOn
  obtain ⟨C, hC⟩ := (isCompact_univ (X := UnitAddCircle)).exists_bound_of_continuousOn
    hPc.continuousOn
  set M : UnitAddCircle → ℝ≥0∞ := fun t ↦
    ⨆ ρ ∈ Ico (0 : ℝ) 1, ‖g (ρ * toCircle t)‖ₑ
  have hMfin := lintegral_radial_max_lt_top one_pos hH
  have hMm : Measurable M := by
    refine LowerSemicontinuous.measurable ?_
    refine lowerSemicontinuous_biSup fun ρ hρ ↦ ?_
    exact (continuous_comp_radius hg hρ).eNorm.lowerSemicontinuous
  have hMi : Integrable (fun t ↦ (M t).toReal) haarAddCircle := by
    refine integrable_toReal_of_lintegral_ne_top hMm.aemeasurable ?_
    simpa only [ENNReal.rpow_one] using hMfin.ne
  have hMae : ∀ᵐ t ∂haarAddCircle, M t < ∞ := by
    refine ae_lt_top hMm ?_
    simpa only [ENNReal.rpow_one] using hMfin.ne
  refine tendsto_integral_of_dominated_convergence (fun s ↦ C * (M s).toReal)
    (fun n ↦ (hPc.mul ((hvc n).max continuous_const)).aestronglyMeasurable)
    (hMi.const_mul C) (fun n ↦ ?_) ?_
  · filter_upwards [hMae] with s hs
    have h1 : ‖g (r n * toCircle s)‖ ≤ (M s).toReal := by
      rw [← toReal_eNorm]
      exact ENNReal.toReal_mono hs.ne
        (le_iSup₂ (f := fun ρ (_ : ρ ∈ Ico (0 : ℝ) 1) ↦ ‖g (ρ * toCircle s)‖ₑ)
          (r n) (hrI n))
    have h2 : max (Real.log ‖g (r n * toCircle s)‖) 0 ≤ (M s).toReal :=
      (max_le (Real.log_le_self (norm_nonneg _)) (norm_nonneg _)).trans h1
    rw [norm_mul, Real.norm_of_nonneg (le_max_right (Real.log _) 0)]
    exact mul_le_mul (hC s (mem_univ _)) h2 (le_max_right _ _)
      ((norm_nonneg _).trans (hC s (mem_univ _)))
  · filter_upwards [hlim] with s hs
    exact (hs.max tendsto_const_nhds).const_mul _

/-- `log ‖g‖` is at most the Poisson integral of the logarithm of the radial limits. -/
private lemma log_norm_le_poissonInt {g : ℂ → ℂ} (hH : MemHardy (ENNReal.ofReal 1) g)
    (hg0 : ¬ EqOn g 0 (ball 0 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hgz : g z ≠ 0) :
    Real.log ‖g z‖ ≤ poissonInt (fun t ↦ Real.log ‖radialLimit g t‖) z := by
  have hg := hH.differentiableOn
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  obtain ⟨hu, hw0⟩ := integrable_log_radialLimit one_pos hH hg0
  set u : UnitAddCircle → ℝ := fun t ↦ Real.log ‖radialLimit g t‖
  obtain ⟨r, hr, hr1, hrz⟩ := exists_seq_radius hg hg0
  have hrI : ∀ n, r n ∈ Ico (0 : ℝ) 1 := fun n ↦ ⟨(hr n).1.le, (hr n).2⟩
  have hrt : Tendsto r atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.2 ⟨hr1, Eventually.of_forall fun n ↦ (hr n).2⟩
  have hne : ∀ n (t : UnitAddCircle), g (r n * toCircle t) ≠ 0 := fun n t ↦ hrz n _ (by
    rw [mem_sphere_zero_iff_norm, norm_mul, Circle.norm_coe, mul_one,
      Complex.norm_of_nonneg (hr n).1.le])
  set v : ℕ → UnitAddCircle → ℝ := fun n t ↦ Real.log ‖g (r n * toCircle t)‖
  have hvc : ∀ n, Continuous (v n) := fun n ↦
    (continuous_comp_radius hg (hrI n)).norm.log fun t ↦ norm_ne_zero_iff.2 (hne n t)
  set P : UnitAddCircle → ℝ := fun s ↦ poissonKernel 0 z (toCircle s)
  have hPc : Continuous P := TauCeti.continuous_poissonKernel_toCircle (T := 1) hz1
  have hP0 : ∀ s, 0 ≤ P s := poissonKernel_circle_nonneg hz1
  have hPi : ∀ {w : UnitAddCircle → ℝ}, Integrable w haarAddCircle →
      Integrable (fun s ↦ P s * w s) haarAddCircle := fun hw ↦
    integrable_poissonKernel_mul hw hz1
  set bp : ℕ → ℝ := fun n ↦ ∫ s, P s * max (v n s) 0 ∂haarAddCircle with hbp
  set bm : ℕ → ℝ := fun n ↦ ∫ s, P s * max (-v n s) 0 ∂haarAddCircle with hbm
  have hvi : ∀ n, Integrable (v n) haarAddCircle := fun n ↦
    (hvc n).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hsplit : ∀ n, ∫ s, P s * v n s ∂haarAddCircle = bp n - bm n := fun n ↦ by
    have i1 : Integrable (fun s ↦ P s * max (v n s) 0) haarAddCircle := hPi (hvi n).pos_part
    have i2 : Integrable (fun s ↦ P s * max (-v n s) 0) haarAddCircle := hPi (hvi n).neg_part
    rw [hbp, hbm]
    simp only
    rw [← integral_sub i1 i2]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    change P s * v n s = P s * max (v n s) 0 - P s * max (-v n s) 0
    rw [← mul_sub, max_zero_sub_max_neg_zero_eq_self]
  have hlim : ∀ᵐ s : UnitAddCircle ∂haarAddCircle,
      Tendsto (fun n ↦ v n s) atTop (𝓝 (u s)) := by
    filter_upwards [ae_tendsto_radialLimit one_pos hH, hw0] with s hs hs0
    exact ((hs.comp hrt).norm).log (norm_ne_zero_iff.2 hs0)
  have hbpl : Tendsto bp atTop (𝓝 (∫ s, P s * max (u s) 0 ∂haarAddCircle)) :=
    tendsto_integral_mul_posLog hH hPc hrI hvc hlim
  have ha : Tendsto (fun n ↦ Real.log ‖g (r n * z)‖) atTop (𝓝 (Real.log ‖g z‖)) := by
    have h1 : Tendsto (fun n ↦ (r n : ℂ) * z) atTop (𝓝 z) := by
      have h2 := ((Complex.continuous_ofReal.tendsto 1).comp hr1).mul_const z
      rwa [Complex.ofReal_one, one_mul] at h2
    exact ((hg.differentiableAt (isOpen_ball.mem_nhds hz)).continuousAt.tendsto.comp
      h1).norm.log (norm_ne_zero_iff.2 hgz)
  have hsub : ∀ᶠ n in atTop, Real.log ‖g (r n * z)‖ ≤ ∫ s, P s * v n s ∂haarAddCircle := by
    have h1 : Tendsto (fun n ↦ (r n : ℂ) * z) atTop (𝓝 z) := by
      have h2 := ((Complex.continuous_ofReal.tendsto 1).comp hr1).mul_const z
      rwa [Complex.ofReal_one, one_mul] at h2
    filter_upwards [((hg.differentiableAt (isOpen_ball.mem_nhds hz)).continuousAt.tendsto.comp
      h1).eventually_ne hgz] with n hn
    exact log_norm_dilate_le hg (hr n) (hrz n) hz1 hn
  have hum : Integrable (fun s ↦ max (-u s) 0) haarAddCircle := hu.neg_part
  have hfatou : ∫ s, P s * max (-u s) 0 ∂haarAddCircle ≤
      (∫ s, P s * max (u s) 0 ∂haarAddCircle) - Real.log ‖g z‖ := by
    have hnn : ∀ (a : UnitAddCircle → ℝ) (s : UnitAddCircle), 0 ≤ P s * max (a s) 0 :=
      fun a s ↦ mul_nonneg (hP0 s) (le_max_right _ _)
    refine le_of_integral_le_of_tendsto (F := fun n s ↦ P s * max (-v n s) 0)
      (fun n s ↦ hnn (fun s ↦ -v n s) s) (fun s ↦ hnn (fun s ↦ -u s) s)
      (fun n ↦ hPi (hvi n).neg_part) (hPi hum) ?_ (hbpl.sub ha) (hsub.mono fun n h1 ↦ ?_)
    · filter_upwards [hlim] with s hs
      exact (hs.neg.max tendsto_const_nhds).const_mul _
    · rw [hsplit] at h1
      change bm n ≤ bp n - Real.log ‖g (r n * z)‖
      linarith
  have i1 : Integrable (fun s ↦ P s * max (u s) 0) haarAddCircle := hPi hu.pos_part
  have i2 : Integrable (fun s ↦ P s * max (-u s) 0) haarAddCircle := hPi hum
  have hfin : poissonInt u z = (∫ s, P s * max (u s) 0 ∂haarAddCircle)
      - ∫ s, P s * max (-u s) 0 ∂haarAddCircle := by
    rw [← integral_sub i1 i2]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    change P s * u s = P s * max (u s) 0 - P s * max (-u s) 0
    rw [← mul_sub, max_zero_sub_max_neg_zero_eq_self]
  linarith

/-- The estimate on the circle of radius `r` in the proof of (19). -/
private lemma norm_zero_le_of_radius {f : UnitAddCircle → ℂ} (hf : Integrable f haarAddCircle)
    {E Θ : ℂ → ℂ} (hE : DifferentiableOn ℂ E (ball 0 1))
    (hΘ : DifferentiableOn ℂ Θ (ball 0 1))
    (hΘE : ∀ z ∈ ball (0 : ℂ) 1, Θ z * E z = rieszProj f z)
    (hΘ1 : ∀ z ∈ ball (0 : ℂ) 1, ‖Θ z‖ ≤ 1) {w : UnitAddCircle → ℝ}
    (hw : Integrable w haarAddCircle)
    (hEw : ∀ z ∈ ball (0 : ℂ) 1, ‖E z‖ ≤ poissonInt w z) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ‖E 0‖ ≤ (∫ t, ‖f t‖ ∂haarAddCircle)
      + (∫ t : UnitAddCircle, ‖poissonInt w (r * toCircle t) - w t‖ ∂haarAddCircle)
      + ∫ t : UnitAddCircle, (1 - ‖Θ (r * toCircle t)‖ ^ 2) * w t ∂haarAddCircle := by
  have hrI : r ∈ Ico (0 : ℝ) 1 := ⟨hr.1.le, hr.2⟩
  have hmem := ofReal_mul_toCircle_mem_ball hrI
  have hdil : ∀ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 1) →
      AnalyticOnNhd ℂ (fun z ↦ h (r * z)) (closedBall 0 1) := fun h hh z hz ↦ by
    refine AnalyticAt.comp (g := h) (f := fun z ↦ (r : ℂ) * z)
      ((hh.analyticOnNhd isOpen_ball) _ ?_) (analyticAt_const.mul analyticAt_id)
    rw [mem_closedBall_zero_iff] at hz
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1.le]
    exact (mul_le_of_le_one_right hr.1.le hz).trans_lt hr.2
  obtain ⟨k, hk, hk0, hsplit⟩ := exists_poisson_split le_rfl (memLp_one_iff_integrable.2 hf)
  have hint : ∀ h : UnitAddCircle → ℂ, Continuous h → Integrable h haarAddCircle := fun h hh ↦
    hh.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hgc := continuous_comp_radius (differentiableOn_rieszProj hf) hrI
  have hKc := continuous_comp_radius hk hrI
  have hΘc := continuous_comp_radius hΘ hrI
  have hEc := continuous_comp_radius hE hrI
  set F : UnitAddCircle → ℂ := fun t ↦ rieszProj f (r * toCircle t) +
    starRingEnd ℂ (k (r * toCircle t)) with hF
  have hFc : Continuous F := hgc.add (Complex.continuous_conj.comp hKc)
  have hFf : ∫ t, ‖F t‖ ∂haarAddCircle ≤ ∫ t, ‖f t‖ ∂haarAddCircle :=
    integral_norm_le_of_eLpNorm_one_le (hint F hFc) hf (hsplit r hr)
  set A : UnitAddCircle → ℂ := fun t ↦
    ((‖Θ (r * toCircle t)‖ ^ 2 : ℝ) : ℂ) * E (r * toCircle t) with hA
  have hAc : Continuous A :=
    (Complex.continuous_ofReal.comp (hΘc.norm.pow 2)).mul hEc
  have hpt : ∀ t : UnitAddCircle, starRingEnd ℂ (Θ (r * toCircle t)) * F t = A t +
      starRingEnd ℂ (Θ (r * toCircle t) * k (r * toCircle t)) := by
    intro t
    simp only [hF, hA, Complex.ofReal_pow]
    rw [← hΘE _ (hmem t), map_mul, mul_add, ← mul_assoc, Complex.conj_mul']
  have hpair : ∫ t : UnitAddCircle, starRingEnd ℂ (Θ (r * toCircle t)) * F t ∂haarAddCircle
      = ∫ t, A t ∂haarAddCircle := by
    have h2 := integral_toCircle_eq_apply_zero
      (h := fun z ↦ Θ (r * z) * k (r * z)) ((hdil Θ hΘ).mul (hdil k hk))
    have i2 : Integrable (fun t : UnitAddCircle ↦
        starRingEnd ℂ (Θ (r * toCircle t) * k (r * toCircle t))) haarAddCircle :=
      hint _ (Complex.continuous_conj.comp (hΘc.mul hKc))
    rw [integral_congr_ae (ae_of_all _ hpt), integral_add (hint A hAc) i2, integral_conj, h2,
      mul_zero, hk0, mul_zero, map_zero, add_zero]
  have hAf : ‖∫ t, A t ∂haarAddCircle‖ ≤ ∫ t, ‖f t‖ ∂haarAddCircle := by
    rw [← hpair]
    have i1 : Integrable (fun t : UnitAddCircle ↦
        starRingEnd ℂ (Θ (r * toCircle t)) * F t) haarAddCircle :=
      hint _ ((Complex.continuous_conj.comp hΘc).mul hFc)
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono i1.norm (hint F hFc).norm fun t ↦ ?_).trans hFf)
    change ‖starRingEnd ℂ (Θ (r * toCircle t)) * F t‖ ≤ ‖F t‖
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_of_le_one_left (norm_nonneg _) (hΘ1 _ (hmem t))
  have hE0 : ∫ t : UnitAddCircle, E (r * toCircle t) ∂haarAddCircle = E 0 := by
    rw [integral_toCircle_eq_apply_zero (h := fun z ↦ E (r * z)) (hdil E hE), mul_zero]
  have hw1 : Integrable (fun t : UnitAddCircle ↦ ‖poissonInt w (r * toCircle t) - w t‖)
      haarAddCircle := (((continuous_poissonInt_radius hw hrI).integrable_of_hasCompactSupport
    (.of_compactSpace _)).sub hw).norm
  have hw2 : Integrable (fun t : UnitAddCircle ↦ (1 - ‖Θ (r * toCircle t)‖ ^ 2) * w t)
      haarAddCircle :=
    hw.continuous_mul_of_compactSpace (continuous_const.sub (hΘc.norm.pow 2))
  have hdiff : ‖E 0 - ∫ t, A t ∂haarAddCircle‖ ≤
      (∫ t : UnitAddCircle, ‖poissonInt w (r * toCircle t) - w t‖ ∂haarAddCircle)
      + ∫ t : UnitAddCircle, (1 - ‖Θ (r * toCircle t)‖ ^ 2) * w t ∂haarAddCircle := by
    rw [← hE0, ← integral_sub (hint _ hEc) (hint A hAc), ← integral_add hw1 hw2]
    refine norm_integral_le_of_norm_le (hw1.add hw2) (ae_of_all _ fun t ↦ ?_)
    have h1 : ‖Θ (r * toCircle t)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hΘ1 _ (hmem t))
    have h2 : E (r * toCircle t) - A t =
        ((1 - ‖Θ (r * toCircle t)‖ ^ 2 : ℝ) : ℂ) * E (r * toCircle t) := by
      simp only [hA, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rw [h2, norm_mul, Complex.norm_of_nonneg (sub_nonneg.2 h1)]
    have h3 : ‖E (r * toCircle t)‖ ≤ w t + ‖poissonInt w (r * toCircle t) - w t‖ := by
      refine (hEw _ (hmem t)).trans ?_
      linarith [Real.le_norm_self (poissonInt w (r * toCircle t) - w t)]
    refine (mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 h1)).trans ?_
    rw [mul_add, add_comm]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _)
      (sub_le_self _ (sq_nonneg _))) le_rfl
  have := norm_le_norm_add_norm_sub' (E 0) (∫ t, A t ∂haarAddCircle)
  linarith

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
  set E : ℂ → ℂ := fun z ↦ Complex.exp (2 * rieszProj (fun t ↦ (u t : ℂ)) z
    - (∫ t, u t ∂haarAddCircle : ℝ)) with hEdef
  have hEd : DifferentiableOn ℂ E (ball 0 1) :=
    (((differentiableOn_rieszProj_ofReal hu).const_mul 2).sub_const _).cexp
  have hEn : ∀ z ∈ ball (0 : ℂ) 1, ‖E z‖ = Real.exp (poissonInt u z) := fun z hz ↦ by
    rw [hEdef]
    simp only
    rw [Complex.norm_exp, poissonInt_eq hu (mem_ball_zero_iff.1 hz)]
    simp [Complex.mul_re]
  have hE0 : E 0 = Real.exp (∫ t, u t ∂haarAddCircle) := by
    have h1 : rieszProj (fun t ↦ (u t : ℂ)) 0 = (∫ t, u t ∂haarAddCircle : ℝ) := by
      rw [rieszProj_eq_integral (integrable_coe hu) (by simp)]
      simp only [zero_mul, sub_zero, inv_one, one_mul]
      exact integral_ofReal
    rw [hEdef]
    simp only
    rw [h1, two_mul, add_sub_cancel_right, ← Complex.ofReal_exp]
  set Θ : ℂ → ℂ := fun z ↦ g z / E z with hΘdef
  have hΘd : DifferentiableOn ℂ Θ (ball 0 1) := hg.div hEd fun z _ ↦ Complex.exp_ne_zero _
  have hΘ1 : ∀ z ∈ ball (0 : ℂ) 1, ‖Θ z‖ ≤ 1 := fun z hz ↦ by
    have hE1 : 0 < ‖E z‖ := norm_pos_iff.2 (Complex.exp_ne_zero _)
    rw [hΘdef]
    simp only
    rw [norm_div, div_le_one hE1]
    rcases eq_or_ne (g z) 0 with h0 | h0
    · rw [h0, norm_zero]
      exact hE1.le
    rw [hEn z hz, ← Real.exp_log (norm_pos_iff.2 h0)]
    exact Real.exp_le_exp.2 (log_norm_le_poissonInt hH hg0 hz h0)
  -- a sequence of radii along which the Poisson means of `u` converge a.e.
  obtain ⟨r₀, hr₀, hr₀1, -⟩ := exists_seq_radius hg hg0
  have hr₀t : Tendsto r₀ atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.2 ⟨hr₀1, Eventually.of_forall fun n ↦ (hr₀ n).2⟩
  obtain ⟨ns, hns, hae⟩ := exists_seq_ae_tendsto_poissonInt hu hr₀ hr₀t
  set r : ℕ → ℝ := fun n ↦ r₀ (ns n)
  have hr : ∀ n, r n ∈ Ioo (0 : ℝ) 1 := fun n ↦ hr₀ _
  have hrt : Tendsto r atTop (𝓝[<] 1) := hr₀t.comp hns.tendsto_atTop
  have hbound : ∀ n, ‖E 0‖ ≤ (∫ t, ‖f t‖ ∂haarAddCircle)
      + (∫ t : UnitAddCircle, ‖poissonInt w (r n * toCircle t) - w t‖ ∂haarAddCircle)
      + ∫ t : UnitAddCircle, (1 - ‖Θ (r n * toCircle t)‖ ^ 2) * w t ∂haarAddCircle :=
    fun n ↦ norm_zero_le_of_radius hf hEd hΘd (fun z _ ↦ by
      rw [hΘdef]
      exact div_mul_cancel₀ _ (Complex.exp_ne_zero _)) hΘ1 hwi
      (fun z hz ↦ by
        rw [hEn z hz]
        exact exp_poissonInt_le hu hwi hexpu (mem_ball_zero_iff.1 hz)) (hr n)
  have h1 : Tendsto (fun n ↦ ∫ t : UnitAddCircle, ‖poissonInt w (r n * toCircle t) - w t‖
      ∂haarAddCircle) atTop (𝓝 0) := (tendsto_integral_norm_poissonInt_sub hwi).comp
    (tendsto_nhdsWithin_iff.2 ⟨hrt.mono_right nhdsWithin_le_nhds,
      Eventually.of_forall fun n ↦ (hr n).2⟩)
  have h2 : Tendsto (fun n ↦ ∫ t : UnitAddCircle, (1 - ‖Θ (r n * toCircle t)‖ ^ 2) * w t
      ∂haarAddCircle) atTop (𝓝 (∫ _ : UnitAddCircle, (0 : ℝ) ∂haarAddCircle)) := by
    have hrI : ∀ n, r n ∈ Ico (0 : ℝ) 1 := fun n ↦ ⟨(hr n).1.le, (hr n).2⟩
    refine tendsto_integral_of_dominated_convergence w (fun n ↦ ?_) hwi (fun n ↦ ?_) ?_
    · exact ((continuous_const.sub ((continuous_comp_radius hΘd (hrI n)).norm.pow
        2)).aestronglyMeasurable).mul hwi.aestronglyMeasurable
    · refine ae_of_all _ fun t ↦ ?_
      have h3 := hΘ1 _ (ofReal_mul_toCircle_mem_ball (hrI n) t)
      have h4 : ‖Θ (r n * toCircle t)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h3
      rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.2 h4) (norm_nonneg _))]
      exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (sq_nonneg _))
    filter_upwards [hae, hw0, ae_tendsto_radialLimit one_pos hH] with t ht ht0 htg
    have hwt : w t ≠ 0 := norm_ne_zero_iff.2 ht0
    have hEw : Tendsto (fun n ↦ ‖E (r n * toCircle t)‖) atTop (𝓝 (w t)) := by
      have h5 := (Real.continuous_exp.tendsto _).comp ht
      rw [show Real.exp (u t) = w t from Real.exp_log (norm_pos_iff.2 ht0)] at h5
      refine h5.congr fun n ↦ ?_
      exact (hEn _ (ofReal_mul_toCircle_mem_ball ⟨(hr n).1.le, (hr n).2⟩ t)).symm
    have hgw : Tendsto (fun n ↦ ‖g (r n * toCircle t)‖) atTop (𝓝 (w t)) := (htg.comp hrt).norm
    have hΘt : Tendsto (fun n ↦ ‖Θ (r n * toCircle t)‖) atTop (𝓝 1) := by
      have h6 := hgw.div hEw hwt
      rw [div_self hwt] at h6
      exact h6.congr fun n ↦ (norm_div _ _).symm
    have h7 := ((hΘt.pow 2).const_sub 1).mul_const (w t)
    rwa [one_pow, sub_self, zero_mul] at h7
  rw [integral_zero] at h2
  have hlim := (h1.const_add (∫ t, ‖f t‖ ∂haarAddCircle)).add h2
  rw [add_zero, add_zero] at hlim
  have h := ge_of_tendsto' hlim hbound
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
