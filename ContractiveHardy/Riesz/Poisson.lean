/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ContractiveHardy.Riesz.Basic
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Poisson and Cauchy integrals on the circle

The tools of the proofs of (19) and (20): the Riesz projection as a Cauchy integral, the Poisson
integral of a real integrable function, its convergence in `L¹` and Jensen's inequality.
-/

open MeasureTheory Metric Set Filter Topology AddCircle
open scoped ENNReal NNReal Real

public section

namespace ContractiveHardy

/-- The circle of radius `r < 1` lies in the unit disc. -/
lemma ofReal_mul_toCircle_mem_ball {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1)
    (t : UnitAddCircle) : (r : ℂ) * toCircle t ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr.1]
  exact hr.2

/-- `t ↦ e(t)` is continuous. -/
lemma continuous_toCircle_coe : Continuous fun t : UnitAddCircle ↦ (toCircle t : ℂ) :=
  continuous_subtypeVal.comp AddCircle.continuous_toCircle

/-- A function analytic in the disc is continuous on the circles of radius `r < 1`. -/
lemma continuous_comp_radius {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    Continuous fun t : UnitAddCircle ↦ g (r * toCircle t) :=
  hg.continuousOn.comp_continuous (continuous_const.mul continuous_toCircle_coe)
    (ofReal_mul_toCircle_mem_ball hr)

/-- Circle averages centred at `0` as integrals for the Haar measure. -/
lemma circleAverage_eq_integral_toCircle {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (h : ℂ → E) (r : ℝ) :
    Real.circleAverage h 0 r = ∫ t : UnitAddCircle, h (r * toCircle t) ∂haarAddCircle := by
  rw [← AddCircle.integral_haarAddCircle_comp_toCircle (T := 1) h 0 r]
  simp only [add_zero]

/-- The complexification of an integrable real function is integrable. -/
lemma integrable_coe {v : UnitAddCircle → ℝ} (hv : Integrable v haarAddCircle) :
    Integrable (fun t ↦ (v t : ℂ)) haarAddCircle :=
  hv.ofReal

/-- The Riesz projection is the Cauchy integral. -/
lemma rieszProj_eq_integral {v : UnitAddCircle → ℂ} (hv : Integrable v haarAddCircle)
    {z : ℂ} (hz : ‖z‖ < 1) :
    rieszProj v z = ∫ t, (1 - z * AddCircle.fourier (-1) t)⁻¹ * v t ∂haarAddCircle := by
  rw [← (TauCeti.hasSum_integral_inv_one_sub_mul_fourier hv hz (-1)).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [mul_neg_one, neg_neg, mul_comm]

/-- The integrand of the Cauchy integral is integrable. -/
lemma integrable_cauchy_mul {v : UnitAddCircle → ℂ} (hv : Integrable v haarAddCircle)
    {z : ℂ} (hz : ‖z‖ < 1) :
    Integrable (fun t ↦ (1 - z * AddCircle.fourier (-1) t)⁻¹ * v t) haarAddCircle :=
  hv.continuous_mul_of_compactSpace (TauCeti.continuous_inv_one_sub_mul_fourier (T := 1) hz (-1))

/-- Jensen's inequality for the exponential and a density `p`. -/
lemma exp_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p a : α → ℝ} (hp : ∀ x, 0 ≤ p x) (h1 : ∫ x, p x ∂μ = 1)
    (hpa : Integrable (fun x ↦ p x * a x) μ)
    (hpe : Integrable (fun x ↦ p x * Real.exp (a x)) μ) :
    Real.exp (∫ x, p x * a x ∂μ) ≤ ∫ x, p x * Real.exp (a x) ∂μ := by
  set m := ∫ x, p x * a x ∂μ with hm
  have hpi : Integrable p μ := by
    by_contra h
    rw [integral_undef h] at h1
    exact zero_ne_one h1
  have hi : Integrable (fun x ↦ Real.exp m * (p x * a x + (1 - m) * p x)) μ :=
    (hpa.add (hpi.const_mul _)).const_mul _
  have hle : ∀ x, Real.exp m * (p x * a x + (1 - m) * p x) ≤ p x * Real.exp (a x) := by
    intro x
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a x - m)) (Real.exp_pos m).le
    rw [← Real.exp_add, add_sub_cancel] at h
    exact le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left h (hp x))
  refine le_of_eq_of_le ?_ (integral_mono hi hpe hle)
  rw [integral_const_mul, integral_add hpa (hpi.const_mul _), integral_const_mul, h1, ← hm]
  ring

/-- The Poisson integral of a real function on the circle. -/
@[expose] noncomputable def poissonInt (v : UnitAddCircle → ℝ) (z : ℂ) : ℝ :=
  ∫ s : UnitAddCircle, poissonKernel 0 z (toCircle s) * v s ∂haarAddCircle

/-- The Poisson kernel of a point of the disc is nonnegative on the circle. -/
lemma poissonKernel_circle_nonneg {z : ℂ} (hz : ‖z‖ < 1) (s : UnitAddCircle) :
    0 ≤ poissonKernel 0 z (toCircle s) :=
  TauCeti.poissonKernel_nonneg (by simpa using hz.le)

/-- The integrand of the Poisson integral is integrable. -/
lemma integrable_poissonKernel_mul {v : UnitAddCircle → ℝ}
    (hv : Integrable v haarAddCircle) {z : ℂ} (hz : ‖z‖ < 1) :
    Integrable (fun s : UnitAddCircle ↦ poissonKernel 0 z (toCircle s) * v s) haarAddCircle :=
  hv.continuous_mul_of_compactSpace (TauCeti.continuous_poissonKernel_toCircle (T := 1) hz)

/-- The Poisson kernel has integral one. -/
lemma integral_poissonKernel_circle {z : ℂ} (hz : ‖z‖ < 1) :
    ∫ s : UnitAddCircle, poissonKernel 0 z (toCircle s) ∂haarAddCircle = 1 :=
  TauCeti.integral_poissonKernel_toCircle (T := 1) hz

/-- The Poisson integral is `2 re (P v) - ∫ v`. -/
lemma poissonInt_eq {v : UnitAddCircle → ℝ} (hv : Integrable v haarAddCircle) {z : ℂ}
    (hz : ‖z‖ < 1) : poissonInt v z =
      2 * (rieszProj (fun t ↦ (v t : ℂ)) z).re - ∫ t, v t ∂haarAddCircle := by
  have hint := integrable_cauchy_mul (integrable_coe hv) hz
  have hre := integral_re hint
  simp only [RCLike.re_to_complex] at hre
  have hre2 : Integrable (fun t ↦ 2 * ((1 - z * AddCircle.fourier (-1) t)⁻¹ * (v t : ℂ)).re)
      haarAddCircle := hint.re.const_mul 2
  rw [rieszProj_eq_integral (integrable_coe hv) hz, ← hre, ← integral_const_mul,
    ← integral_sub hre2 hv]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  have hζ : ‖(toCircle t : ℂ)‖ = 1 := Circle.norm_coe _
  have h := congrArg Complex.re (TauCeti.ofReal_poissonKernel_eq hζ hz)
  have hc : (1 - starRingEnd ℂ z * toCircle t)⁻¹ =
      starRingEnd ℂ (1 - z * starRingEnd ℂ (toCircle t))⁻¹ := by
    rw [map_inv₀, map_sub, map_one, map_mul, Complex.conj_conj]
  have he : AddCircle.fourier (-1) t = starRingEnd ℂ (toCircle t : ℂ) := by
    rw [AddCircle.fourier_neg, AddCircle.fourier_one]
  rw [Complex.ofReal_re, hc, Complex.sub_re, Complex.add_re, Complex.conj_re,
    Complex.one_re] at h
  change poissonKernel 0 z (toCircle t) * v t =
    2 * ((1 - z * AddCircle.fourier (-1) t)⁻¹ * (v t : ℂ)).re - v t
  rw [he, Complex.re_mul_ofReal, h]
  ring

private lemma poissonKernel_mul_toCircle_comm (R : ℝ) (s t : UnitAddCircle) :
    poissonKernel 0 (R * toCircle s) (toCircle t)
      = poissonKernel 0 (R * toCircle t) (toCircle s) := by
  have h : ‖(toCircle t : ℂ) - R * toCircle s‖ = ‖(toCircle s : ℂ) - R * toCircle t‖ := by
    have hs : (toCircle s : ℂ) * starRingEnd ℂ (toCircle s : ℂ) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]; simp
    have ht : (toCircle t : ℂ) * starRingEnd ℂ (toCircle t : ℂ) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]; simp
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (Complex.ofReal_injective ?_)
    push_cast
    rw [← Complex.mul_conj', ← Complex.mul_conj']
    simp only [map_sub, map_mul, Complex.conj_ofReal]
    linear_combination (1 - (R : ℂ) ^ 2) * ht - (1 - (R : ℂ) ^ 2) * hs
  simp only [poissonKernel_def, sub_zero, norm_mul, Circle.norm_coe, mul_one, h]

private lemma continuous_poissonKernel_radius {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    Continuous fun p : UnitAddCircle × UnitAddCircle ↦
      poissonKernel 0 (ρ * toCircle p.1) (toCircle p.2) := by
  have h1 := continuous_toCircle_coe.comp (continuous_fst (X := UnitAddCircle)
    (Y := UnitAddCircle))
  have h2 := continuous_toCircle_coe.comp (continuous_snd (X := UnitAddCircle)
    (Y := UnitAddCircle))
  simp only [poissonKernel_def, sub_zero]
  refine Continuous.div ((h2.norm.pow 2).sub ((continuous_const.mul h1).norm.pow 2))
    ((h2.sub (continuous_const.mul h1)).norm.pow 2) fun p ↦ pow_ne_zero 2 ?_
  refine norm_ne_zero_iff.2 (sub_ne_zero.2 fun h ↦ ?_)
  have h3 := mem_ball_zero_iff.1 (ofReal_mul_toCircle_mem_ball hρ p.1)
  rw [← h] at h3
  change ‖(toCircle p.2 : ℂ)‖ < 1 at h3
  rw [Circle.norm_coe] at h3
  exact lt_irrefl _ h3

/-- The Poisson means are continuous. -/
lemma continuous_poissonInt_radius {v : UnitAddCircle → ℝ}
    (hv : Integrable v haarAddCircle) {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    Continuous fun t : UnitAddCircle ↦ poissonInt v (ρ * toCircle t) := by
  have he : (fun t : UnitAddCircle ↦ poissonInt v (ρ * toCircle t)) = fun t : UnitAddCircle ↦
      2 * (rieszProj (fun t ↦ (v t : ℂ)) (ρ * toCircle t)).re - ∫ t, v t ∂haarAddCircle :=
    funext fun t ↦ poissonInt_eq hv (mem_ball_zero_iff.1 (ofReal_mul_toCircle_mem_ball hρ t))
  rw [he]
  exact (continuous_const.mul (Complex.continuous_re.comp
    (continuous_comp_radius (differentiableOn_rieszProj (integrable_coe hv)) hρ))).sub
    continuous_const

/-- The Poisson means are contractions of `L¹`. -/
private lemma integral_norm_poissonInt_le {v : UnitAddCircle → ℝ}
    (hv : Integrable v haarAddCircle) {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    ∫ t : UnitAddCircle, ‖poissonInt v (ρ * toCircle t)‖ ∂haarAddCircle ≤
      ∫ t, ‖v t‖ ∂haarAddCircle := by
  have hz : ∀ t : UnitAddCircle, ‖(ρ : ℂ) * toCircle t‖ < 1 := fun t ↦
    mem_ball_zero_iff.1 (ofReal_mul_toCircle_mem_ball hρ t)
  set K : UnitAddCircle → UnitAddCircle → ℝ := fun t s ↦
    poissonKernel 0 (ρ * toCircle t) (toCircle s) * ‖v s‖ with hK
  have hKi : Integrable (Function.uncurry K)
      ((haarAddCircle (T := 1)).prod haarAddCircle) := by
    obtain ⟨C, hC⟩ := (isCompact_univ (X := UnitAddCircle × UnitAddCircle))
      |>.exists_bound_of_continuousOn (continuous_poissonKernel_radius hρ).continuousOn
    exact (hv.norm.comp_snd haarAddCircle).bdd_mul (c := C)
      (continuous_poissonKernel_radius hρ).aestronglyMeasurable
      (ae_of_all _ fun p ↦ hC p (mem_univ _))
  have h1 : ∀ t : UnitAddCircle, ‖poissonInt v (ρ * toCircle t)‖ ≤
      ∫ s, K t s ∂haarAddCircle := fun t ↦ by
    refine (norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (ae_of_all _ fun s ↦ ?_))
    change ‖poissonKernel 0 (ρ * toCircle t) (toCircle s) * v s‖ = K t s
    rw [norm_mul, Real.norm_of_nonneg (poissonKernel_circle_nonneg (hz t) s)]
  refine (integral_mono ((continuous_poissonInt_radius hv hρ).norm
    |>.integrable_of_hasCompactSupport (.of_compactSpace _)) hKi.integral_prod_left h1).trans_eq
    ?_
  refine (integral_integral_swap hKi).trans (integral_congr_ae (ae_of_all _ fun s ↦ ?_))
  change ∫ t, K t s ∂haarAddCircle = ‖v s‖
  have h2 : ∀ t : UnitAddCircle, K t s =
      poissonKernel 0 (ρ * toCircle s) (toCircle t) * ‖v s‖ := fun t ↦ by
    rw [hK]
    simp only
    rw [poissonKernel_mul_toCircle_comm]
  simp only [h2]
  rw [integral_mul_const, integral_poissonKernel_circle (hz s), one_mul]

private lemma tendsto_poissonInt_of_continuous {v : UnitAddCircle → ℝ} (hv : Continuous v)
    (t : UnitAddCircle) :
    Tendsto (fun ρ : ℝ ↦ poissonInt v (ρ * toCircle t)) (𝓝[<] 1) (𝓝 (v t)) := by
  set e := AddCircle.homeomorphCircle (T := 1) one_ne_zero
  have hcoe : ∀ s : UnitAddCircle, e s = toCircle s := fun s ↦
    AddCircle.homeomorphCircle_apply one_ne_zero s
  have hmem : ∀ s : UnitAddCircle, (toCircle s : ℂ) ∈ sphere (0 : ℂ) 1 := fun s ↦ by
    rw [mem_sphere_zero_iff_norm, Circle.norm_coe]
  classical
  set G : ℂ → ℝ := fun z ↦ if h : z ∈ sphere (0 : ℂ) 1 then v (e.symm ⟨z, h⟩) else 0 with hG
  have hGv : ∀ s : UnitAddCircle, G (toCircle s) = v s := fun s ↦ by
    rw [hG]
    exact (dite_eq_left (hmem s)).trans (congrArg v ((Homeomorph.symm_apply_eq e).2
      (Subtype.ext (congrArg Subtype.val (hcoe s)).symm)))
  have hGc : ContinuousOn G (sphere 0 |1|) := by
    rw [abs_one, continuousOn_iff_continuous_domRestrict]
    have : (sphere (0 : ℂ) 1).domRestrict G = fun z ↦ v (e.symm z) := by
      funext z
      simp only [Set.domRestrict_apply, hG, dite_eq_left z.property]
      rfl
    rw [this]
    exact hv.comp e.symm.continuous
  have h := TauCeti.tendsto_planarPoissonIntegral (c := 0) (R := 1) (z := toCircle t) hGc
    (by rw [abs_one]; exact hmem t)
  have hpath : Tendsto (fun ρ : ℝ ↦ (ρ : ℂ) * toCircle t) (𝓝[<] 1)
      (𝓝[ball (0 : ℂ) |1|] (toCircle t)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : Continuous fun ρ : ℝ ↦ (ρ : ℂ) * toCircle t := by fun_prop
      simpa using (h1.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ hρ
      rw [abs_one]
      exact ofReal_mul_toCircle_mem_ball ⟨hρ.1.le, hρ.2⟩ t
  rw [hGv] at h
  refine (h.comp hpath).congr fun ρ ↦ ?_
  rw [Function.comp_apply, TauCeti.planarPoissonIntegral_def,
    circleAverage_eq_integral_toCircle _ 1]
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  simp only [Complex.ofReal_one, one_mul, Pi.smul_apply', smul_eq_mul, hGv]

private lemma tendsto_integral_norm_poissonInt_sub_of_continuous {v : UnitAddCircle → ℝ}
    (hv : Continuous v) :
    Tendsto (fun ρ : ℝ ↦ ∫ t : UnitAddCircle, ‖poissonInt v (ρ * toCircle t) - v t‖
      ∂haarAddCircle) (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨C, hC⟩ := (isCompact_univ (X := UnitAddCircle)).exists_bound_of_continuousOn
    hv.continuousOn
  have hvi : Integrable v haarAddCircle :=
    hv.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hIoo : ∀ᶠ ρ : ℝ in 𝓝[<] 1, ρ ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  have hb : ∀ ρ ∈ Ioo (0 : ℝ) 1, ∀ t : UnitAddCircle,
      ‖poissonInt v (ρ * toCircle t)‖ ≤ C := by
    intro ρ hρ t
    have hz := mem_ball_zero_iff.1 (ofReal_mul_toCircle_mem_ball ⟨hρ.1.le, hρ.2⟩ t)
    have hP := (TauCeti.continuous_poissonKernel_toCircle (T := 1) hz)
      |>.integrable_of_hasCompactSupport (μ := haarAddCircle) (.of_compactSpace _)
    refine (norm_integral_le_of_norm_le (hP.mul_const C) (ae_of_all _ fun s ↦ ?_)).trans_eq ?_
    · rw [norm_mul, Real.norm_of_nonneg (poissonKernel_circle_nonneg hz s)]
      exact mul_le_mul_of_nonneg_left (hC s (mem_univ _)) (poissonKernel_circle_nonneg hz s)
    · rw [integral_mul_const, integral_poissonKernel_circle hz, one_mul]
  have h := tendsto_integral_filter_of_dominated_convergence (μ := haarAddCircle)
    (l := 𝓝[<] (1 : ℝ))
    (F := fun (ρ : ℝ) (t : UnitAddCircle) ↦ ‖poissonInt v (ρ * toCircle t) - v t‖)
    (f := fun _ ↦ (0 : ℝ)) (fun t ↦ C + ‖v t‖) ?_ ?_ ?_ ?_
  · simpa using h
  · filter_upwards [hIoo] with ρ hρ
    exact ((continuous_poissonInt_radius hvi ⟨hρ.1.le, hρ.2⟩).sub hv).norm.aestronglyMeasurable
  · filter_upwards [hIoo] with ρ hρ
    refine ae_of_all _ fun t ↦ ?_
    rw [norm_norm]
    exact (norm_sub_le _ _).trans (add_le_add (hb ρ hρ t) le_rfl)
  · exact (integrable_const C).add hvi.norm
  · refine ae_of_all _ fun t ↦ ?_
    simpa using ((tendsto_poissonInt_of_continuous hv t).sub_const (v t)).norm

/-- The Poisson means of an integrable function converge to it in `L¹`. -/
lemma tendsto_integral_norm_poissonInt_sub {v : UnitAddCircle → ℝ}
    (hv : Integrable v haarAddCircle) :
    Tendsto (fun ρ : ℝ ↦ ∫ t : UnitAddCircle, ‖poissonInt v (ρ * toCircle t) - v t‖
      ∂haarAddCircle) (𝓝[<] 1) (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨a, ha, hai⟩ := hv.exists_boundedContinuous_integral_sub_le (ε := ε / 3) (by positivity)
  have hIoo : ∀ᶠ ρ : ℝ in 𝓝[<] 1, ρ ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  filter_upwards [hIoo, (tendsto_integral_norm_poissonInt_sub_of_continuous
    a.continuous).eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 3 by positivity))] with ρ hρ h
  have hρ' : ρ ∈ Ico (0 : ℝ) 1 := ⟨hρ.1.le, hρ.2⟩
  have hi : ∀ {w : UnitAddCircle → ℝ}, Integrable w haarAddCircle →
      Integrable (fun t : UnitAddCircle ↦ poissonInt w (ρ * toCircle t)) haarAddCircle :=
    fun hw ↦ (continuous_poissonInt_radius hw hρ').integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hd : Integrable (fun t ↦ v t - a t) haarAddCircle := hv.sub hai
  have hsub : ∀ t : UnitAddCircle, poissonInt v (ρ * toCircle t) =
      poissonInt (fun t ↦ v t - a t) (ρ * toCircle t) + poissonInt a (ρ * toCircle t) := by
    intro t
    have hz := mem_ball_zero_iff.1 (ofReal_mul_toCircle_mem_ball hρ' t)
    unfold poissonInt
    rw [← integral_add (integrable_poissonKernel_mul hd hz)
      (integrable_poissonKernel_mul hai hz)]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    ring
  have i1 : Integrable (fun t : UnitAddCircle ↦
      ‖poissonInt (fun t ↦ v t - a t) (ρ * toCircle t)‖) haarAddCircle := (hi hd).norm
  have i2 : Integrable (fun t : UnitAddCircle ↦ ‖poissonInt a (ρ * toCircle t) - a t‖)
      haarAddCircle := ((hi hai).sub hai).norm
  have i3 : Integrable (fun t ↦ ‖v t - a t‖) haarAddCircle := hd.norm
  have i12 : Integrable (fun t : UnitAddCircle ↦
      ‖poissonInt (fun t ↦ v t - a t) (ρ * toCircle t)‖ +
        ‖poissonInt a (ρ * toCircle t) - a t‖) haarAddCircle := i1.add i2
  have i123 : Integrable (fun t : UnitAddCircle ↦
      ‖poissonInt (fun t ↦ v t - a t) (ρ * toCircle t)‖ +
        ‖poissonInt a (ρ * toCircle t) - a t‖ + ‖v t - a t‖) haarAddCircle := i12.add i3
  have hle : ∫ t : UnitAddCircle, ‖poissonInt v (ρ * toCircle t) - v t‖ ∂haarAddCircle ≤
      ∫ t : UnitAddCircle, (‖poissonInt (fun t ↦ v t - a t) (ρ * toCircle t)‖ +
        ‖poissonInt a (ρ * toCircle t) - a t‖ + ‖v t - a t‖) ∂haarAddCircle := by
    refine integral_mono ((hi hv).sub hv).norm i123 fun t ↦ ?_
    have e : poissonInt v (ρ * toCircle t) - v t =
        poissonInt (fun t ↦ v t - a t) (ρ * toCircle t) +
          (poissonInt a (ρ * toCircle t) - a t) - (v t - a t) := by
      rw [hsub]
      ring
    change ‖poissonInt v (ρ * toCircle t) - v t‖ ≤ _
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  rw [integral_add i12 i3, integral_add i1 i2] at hle
  have h1 := integral_norm_poissonInt_le hd hρ'
  rw [Real.dist_0_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  linarith

/-- Along a subsequence of radii the Poisson means converge almost everywhere. -/
lemma exists_seq_ae_tendsto_poissonInt {v : UnitAddCircle → ℝ}
    (hv : Integrable v haarAddCircle) {r : ℕ → ℝ} (hr : ∀ n, r n ∈ Ioo (0 : ℝ) 1)
    (hr1 : Tendsto r atTop (𝓝[<] 1)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ t : UnitAddCircle ∂haarAddCircle,
      Tendsto (fun n ↦ poissonInt v (r (ns n) * toCircle t)) atTop (𝓝 (v t)) := by
  have hrI : ∀ n, r n ∈ Ico (0 : ℝ) 1 := fun n ↦ ⟨(hr n).1.le, (hr n).2⟩
  refine TendstoInMeasure.exists_seq_tendsto_ae (tendstoInMeasure_of_tendsto_eLpNorm (p := 1)
    (f := fun (n : ℕ) (t : UnitAddCircle) ↦ poissonInt v (r n * toCircle t)) (g := v)
    one_ne_zero ?_)
  have h := ENNReal.tendsto_ofReal ((tendsto_integral_norm_poissonInt_sub hv).comp hr1)
  rw [ENNReal.ofReal_zero] at h
  refine h.congr fun n ↦ ?_
  have hd : Integrable (fun t : UnitAddCircle ↦ poissonInt v (r n * toCircle t) - v t)
      haarAddCircle := ((continuous_poissonInt_radius hv (hrI n))
    |>.integrable_of_hasCompactSupport (.of_compactSpace _)).sub hv
  change ENNReal.ofReal (∫ t : UnitAddCircle, ‖poissonInt v (r n * toCircle t) - v t‖
      ∂haarAddCircle) = eLpNorm (fun t : UnitAddCircle ↦
        poissonInt v (r n * toCircle t) - v t) 1 haarAddCircle
  rw [eLpNorm_one_eq_lintegral_eNorm hd.aestronglyMeasurable,
    ofReal_integral_norm_eq_lintegral_eNorm hd]

/-- Jensen's inequality for the Poisson integral of an exponential. -/
lemma exp_poissonInt_le {u w : UnitAddCircle → ℝ} (hu : Integrable u haarAddCircle)
    (hw : Integrable w haarAddCircle) (h : (fun t ↦ Real.exp (u t)) =ᵐ[haarAddCircle] w)
    {z : ℂ} (hz : ‖z‖ < 1) : Real.exp (poissonInt u z) ≤ poissonInt w z := by
  have he : (fun s : UnitAddCircle ↦ poissonKernel 0 z (toCircle s) * Real.exp (u s))
      =ᵐ[haarAddCircle] fun s ↦ poissonKernel 0 z (toCircle s) * w s :=
    h.mono fun s hs ↦ by simp only [hs]
  refine (exp_integral_mul_le (poissonKernel_circle_nonneg hz) (integral_poissonKernel_circle hz)
    (integrable_poissonKernel_mul hu hz)
    ((integrable_poissonKernel_mul hw hz).congr he.symm)).trans_eq (integral_congr_ae he)

end ContractiveHardy
