/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ContractiveHardy.Circle
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Poisson integrals on the circle

The Poisson integral `poissonInt v` of an integrable function on the circle, with values in a real
normed space: the Poisson means `t ↦ poissonInt v (ρ e(t))` are continuous, they are contractions
of `L^r(𝕋)`, `1 ≤ r ≤ ∞`, and for a real `v ∈ L¹(𝕋)` they converge to `v` in `L¹(𝕋)`. The last
lemma is Jensen's inequality for the exponential of a Poisson integral.
-/

open MeasureTheory Metric Set Filter Topology AddCircle
open scoped ENNReal NNReal Real

public section

namespace ContractiveHardy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℝ≥0∞} {ρ : ℝ} {z : ℂ}

/-- The Poisson integral of a function on the circle. -/
@[expose] noncomputable def poissonInt (v : UnitAddCircle → E) (z : ℂ) : E :=
  ∫ s : UnitAddCircle, poissonKernel 0 z (toCircle s) • v s ∂haarAddCircle

/-! ### The Poisson kernel -/

/-- The Poisson kernel of a point of the disc is nonnegative on the circle. -/
theorem poissonKernel_circle_nonneg (hz : ‖z‖ < 1) (s : UnitAddCircle) :
    0 ≤ poissonKernel 0 z (toCircle s) :=
  TauCeti.poissonKernel_nonneg (by simpa using hz.le)

/-- The norm of the Poisson kernel has integral one. -/
private theorem lintegral_eNorm_poissonKernel (hz : ‖z‖ < 1) :
    ∫⁻ s : UnitAddCircle, ‖poissonKernel 0 z (toCircle s)‖ₑ ∂haarAddCircle = 1 := by
  rw [← ofReal_integral_norm_eq_lintegral_eNorm
    (TauCeti.continuous_poissonKernel_toCircle hz).integrable_of_compactSpace]
  simp_rw [Real.norm_of_nonneg (poissonKernel_circle_nonneg hz _)]
  rw [TauCeti.integral_poissonKernel_toCircle hz, ENNReal.ofReal_one]

/-- The Poisson kernel at two points of the circle depends only on the angle between them. -/
private theorem poissonKernel_mul_toCircle_add (ρ : ℝ) (t u : UnitAddCircle) :
    poissonKernel 0 (ρ * toCircle t) (toCircle (t + u)) = poissonKernel 0 ρ (toCircle u) := by
  have h : (toCircle (t + u) : ℂ) - ρ * toCircle t = toCircle t * (toCircle u - ρ) := by
    rw [toCircle_add, Circle.coe_mul]
    ring
  simp only [poissonKernel_def, sub_zero, h, norm_mul, Circle.norm_coe, one_mul, mul_one]

/-- The Poisson kernel on a circle of radius `ρ < 1` is continuous in both variables. -/
private theorem continuous_poissonKernel_mul_toCircle (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    Continuous fun p : UnitAddCircle × UnitAddCircle ↦
      poissonKernel 0 (ρ * toCircle p.1) (toCircle p.2) := by
  have h1 := (continuous_mul_toCircle ρ).comp (continuous_fst (Y := UnitAddCircle))
  have h2 := continuous_toCircle_coe.comp (continuous_snd (X := UnitAddCircle))
  simp only [poissonKernel_def, sub_zero]
  refine ((h2.norm.pow 2).sub (h1.norm.pow 2)).div ((h2.sub h1).norm.pow 2) fun p ↦
    pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 fun h ↦ ?_))
  have h3 := norm_mul_toCircle hρ.1 p.1
  rw [← show (toCircle p.2 : ℂ) = ρ * toCircle p.1 from h, Circle.norm_coe] at h3
  exact hρ.2.ne h3.symm

/-! ### Poisson means -/

/-- The integrand of the Poisson integral is integrable. -/
theorem integrable_poissonKernel_smul {v : UnitAddCircle → E} (hv : Integrable v haarAddCircle)
    (hz : ‖z‖ < 1) :
    Integrable (fun s : UnitAddCircle ↦ poissonKernel 0 z (toCircle s) • v s) haarAddCircle := by
  have hc : Continuous fun s : UnitAddCircle ↦ poissonKernel 0 z (toCircle s) :=
    TauCeti.continuous_poissonKernel_toCircle hz
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact hv.bdd_smul C hc.aestronglyMeasurable (ae_of_all _ fun s ↦ hC s (mem_univ s))

/-- The Poisson integral of a difference. -/
theorem poissonInt_sub {v w : UnitAddCircle → E} (hv : Integrable v haarAddCircle)
    (hw : Integrable w haarAddCircle) (hz : ‖z‖ < 1) :
    poissonInt (v - w) z = poissonInt v z - poissonInt w z := by
  simp only [poissonInt, Pi.sub_apply, smul_sub]
  exact integral_sub (integrable_poissonKernel_smul hv hz) (integrable_poissonKernel_smul hw hz)

/-- The Poisson integral takes its values in the balls centred at `0` that contain almost all values
of the function. -/
theorem eNorm_poissonInt_le {v : UnitAddCircle → E} {C : ℝ≥0∞}
    (hC : ∀ᵐ s ∂haarAddCircle, ‖v s‖ₑ ≤ C) (hz : ‖z‖ < 1) : ‖poissonInt v z‖ₑ ≤ C := by
  have hm : Measurable fun s : UnitAddCircle ↦ ‖poissonKernel 0 z (toCircle s)‖ₑ :=
    (TauCeti.continuous_poissonKernel_toCircle hz).measurable.eNorm
  calc ‖poissonInt v z‖ₑ
      ≤ ∫⁻ s, ‖poissonKernel 0 z (toCircle s) • v s‖ₑ ∂haarAddCircle :=
        eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ s, ‖poissonKernel 0 z (toCircle s)‖ₑ * C ∂haarAddCircle :=
        lintegral_mono_ae (hC.mono fun s hs ↦ by rw [eNorm_smul]; gcongr)
    _ = C := by rw [lintegral_mul_const _ hm, lintegral_eNorm_poissonKernel hz, one_mul]

/-- The Poisson means are continuous. -/
theorem continuous_poissonInt {v : UnitAddCircle → E} (hv : Integrable v haarAddCircle)
    (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    Continuous fun t : UnitAddCircle ↦ poissonInt v (ρ * toCircle t) := by
  have hK := continuous_poissonKernel_mul_toCircle hρ
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuousOn
  refine continuous_of_dominated (bound := fun s ↦ C * ‖v s‖) (fun t ↦
    (integrable_poissonKernel_smul hv (mem_ball_zero_iff.1
      (mul_toCircle_mem_ball hρ t))).aestronglyMeasurable)
    (fun t ↦ ae_of_all _ fun s ↦ ?_) (hv.norm.const_mul C) (ae_of_all _ fun s ↦ ?_)
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hC (t, s) (mem_univ _)) (norm_nonneg _)
  · exact (hK.comp (continuous_id.prodMk continuous_const)).smul continuous_const

/-- The Poisson means as a convolution. -/
private theorem poissonInt_mul_toCircle (v : UnitAddCircle → E) (ρ : ℝ) (t : UnitAddCircle) :
    poissonInt v (ρ * toCircle t) =
      ∫ u : UnitAddCircle, poissonKernel 0 ρ (toCircle u) • v (t + u) ∂haarAddCircle := by
  rw [poissonInt, ← integral_add_left_eq_self _ t]
  simp only [poissonKernel_mul_toCircle_add]

/-- The Poisson means are contractions of `L^r(𝕋)`, `1 ≤ r ≤ ∞`. -/
theorem eLpNorm_poissonInt_le {v : UnitAddCircle → E} (hr : 1 ≤ r) (hv : MemLp v r haarAddCircle)
    (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    eLpNorm (fun t : UnitAddCircle ↦ poissonInt v (ρ * toCircle t)) r haarAddCircle ≤
      eLpNorm v r haarAddCircle := by
  rcases eq_or_ne r ∞ with rfl | hrt
  · rw [eLpNorm_exponent_top (continuous_poissonInt (hv.integrable hr) hρ).aestronglyMeasurable,
      eLpNorm_exponent_top hv.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun t ↦ eNorm_poissonInt_le
      (eNorm_ae_le_eLpNormEssSup v haarAddCircle)
      (mem_ball_zero_iff.1 (mul_toCircle_mem_ball hρ t)))
  have hρ1 : ‖(ρ : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg hρ.1]; exact hρ.2
  have hP : Continuous fun u : UnitAddCircle ↦ poissonKernel 0 ρ (toCircle u) :=
    TauCeti.continuous_poissonKernel_toCircle hρ1
  have hmeas : AEStronglyMeasurable (fun x : UnitAddCircle × UnitAddCircle ↦
      poissonKernel 0 ρ (toCircle x.2) • v (x.1 + x.2)) (haarAddCircle.prod haarAddCircle) :=
    (hP.comp continuous_snd).aestronglyMeasurable.smul
      (hv.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_add haarAddCircle haarAddCircle))
  have he (u : UnitAddCircle) :
      eLpNorm (fun t ↦ poissonKernel 0 ρ (toCircle u) • v (t + u)) r haarAddCircle =
        ‖poissonKernel 0 ρ (toCircle u)‖ₑ * eLpNorm v r haarAddCircle := by
    rw [← eLpNorm_comp_measurePreserving hv.aestronglyMeasurable
      (measurePreserving_add_right haarAddCircle u)]
    exact eLpNorm_const_smul _ (v ∘ fun t ↦ t + u) r haarAddCircle
  simp only [poissonInt_mul_toCircle]
  refine (TauCeti.eLpNorm_integral_le_lintegral_eLpNorm_of_ne_top
    (F := fun t u ↦ poissonKernel 0 ρ (toCircle u) • v (t + u)) hmeas hr hrt).trans_eq ?_
  simp_rw [he]
  rw [lintegral_mul_const _ hP.measurable.eNorm, lintegral_eNorm_poissonKernel hρ1, one_mul]

/-! ### Convergence in `L¹(𝕋)` -/

/-- The Poisson means of a continuous function converge pointwise. -/
private theorem tendsto_poissonInt_of_continuous {v : UnitAddCircle → ℝ} (hv : Continuous v)
    (t : UnitAddCircle) :
    Tendsto (fun ρ : ℝ ↦ poissonInt v (ρ * toCircle t)) (𝓝[<] 1) (𝓝 (v t)) := by
  -- `v` is the restriction to the circle of a function `G` on the plane
  let e := AddCircle.homeomorphCircle (T := 1) one_ne_zero
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq (Y := ℝ) (isClosed_sphere (x := (0 : ℂ))
    (ε := 1)) ⟨fun z ↦ v (e.symm z), hv.comp e.symm.continuous⟩
  have hGv (s : UnitAddCircle) : G (toCircle s) = v s := by
    have h : G (e s) = v (e.symm (e s)) := DFunLike.congr_fun hG (e s)
    rwa [e.symm_apply_apply, AddCircle.homeomorphCircle_apply] at h
  have h := TauCeti.tendsto_planarPoissonIntegral (c := 0) (R := 1) (z := toCircle t)
    G.continuous.continuousOn (by simp)
  have hpath : Tendsto (fun ρ : ℝ ↦ (ρ : ℂ) * toCircle t) (𝓝[<] 1)
      (𝓝[ball (0 : ℂ) |1|] (toCircle t)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : Continuous fun ρ : ℝ ↦ (ρ : ℂ) * toCircle t := by fun_prop
      simpa using (h1.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ hρ
      rw [abs_one]
      exact mul_toCircle_mem_ball (Ioo_subset_Ico_self hρ) t
  rw [hGv] at h
  refine (h.comp hpath).congr fun ρ ↦ ?_
  rw [Function.comp_apply, TauCeti.planarPoissonIntegral_def,
    circleAverage_eq_integral_toCircle _ 1]
  simp only [Complex.ofReal_one, one_mul, Pi.smul_apply', hGv, poissonInt]

/-- The Poisson means of a continuous function converge to it in `L¹(𝕋)`. -/
private theorem tendsto_eLpNorm_poissonInt_sub_of_continuous {v : UnitAddCircle → ℝ}
    (hv : Continuous v) :
    Tendsto (fun ρ : ℝ ↦ eLpNorm (fun t : UnitAddCircle ↦ poissonInt v (ρ * toCircle t) - v t) 1
      haarAddCircle) (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  have hvi : Integrable v haarAddCircle := hv.integrable_of_compactSpace
  have hC' : ∀ᵐ s ∂haarAddCircle, ‖v s‖ₑ ≤ ENNReal.ofReal C := ae_of_all _ fun s ↦ by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hC s (mem_univ s))
  have hIoo : ∀ᶠ ρ : ℝ in 𝓝[<] 1, ρ ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  have hm : ∀ᶠ ρ : ℝ in 𝓝[<] 1, Continuous fun t : UnitAddCircle ↦
      poissonInt v (ρ * toCircle t) - v t := hIoo.mono fun ρ hρ ↦
    (continuous_poissonInt hvi (Ioo_subset_Ico_self hρ)).sub hv
  have h : Tendsto (fun ρ : ℝ ↦ ∫⁻ t : UnitAddCircle, ‖poissonInt v (ρ * toCircle t) - v t‖ₑ
      ∂haarAddCircle) (𝓝[<] 1) (𝓝 (∫⁻ _ : UnitAddCircle, 0 ∂haarAddCircle)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence
      (fun _ ↦ ENNReal.ofReal C + ENNReal.ofReal C) (hm.mono fun ρ h ↦ h.measurable.eNorm)
      (hIoo.mono fun ρ hρ ↦ hC'.mono fun t ht ↦ ?_) (by simp) (ae_of_all _ fun t ↦ ?_)
    · exact eNorm_sub_le.trans (add_le_add (eNorm_poissonInt_le hC' (mem_ball_zero_iff.1
        (mul_toCircle_mem_ball (Ioo_subset_Ico_self hρ) t))) ht)
    · simpa using ((tendsto_poissonInt_of_continuous hv t).sub_const (v t)).eNorm
  rw [lintegral_zero] at h
  exact h.congr' (hm.mono fun ρ h ↦ (eLpNorm_one_eq_lintegral_eNorm h.aestronglyMeasurable).symm)

/-- The Poisson means of an integrable function converge to it in `L¹(𝕋)`. -/
theorem tendsto_eLpNorm_poissonInt_sub {v : UnitAddCircle → ℝ} (hv : Integrable v haarAddCircle) :
    Tendsto (fun ρ : ℝ ↦ eLpNorm (fun t : UnitAddCircle ↦ poissonInt v (ρ * toCircle t) - v t) 1
      haarAddCircle) (𝓝[<] 1) (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  have hε3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨a, ha, haL⟩ := (memLp_one_iff_integrable.2 hv).exists_boundedContinuous_eLpNorm_sub_le
    ENNReal.one_ne_top hε3.ne'
  have hai : Integrable a haarAddCircle := memLp_one_iff_integrable.1 haL
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one, ENNReal.tendsto_nhds_zero.1
    (tendsto_eLpNorm_poissonInt_sub_of_continuous a.continuous) (ε / 3) hε3] with ρ hρ h
  have he : (fun t : UnitAddCircle ↦ poissonInt v (ρ * toCircle t) - v t) =
      (fun t : UnitAddCircle ↦ poissonInt (v - ⇑a) (ρ * toCircle t)) +
        (fun t : UnitAddCircle ↦ poissonInt a (ρ * toCircle t) - a t) - (v - ⇑a) := by
    funext t
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [poissonInt_sub hv hai (mem_ball_zero_iff.1
      (mul_toCircle_mem_ball (Ioo_subset_Ico_self hρ) t))]
    ring
  rw [he]
  calc _ ≤ eLpNorm (v - ⇑a) 1 haarAddCircle + ε / 3 + eLpNorm (v - ⇑a) 1 haarAddCircle :=
        (eLpNorm_sub_le le_rfl).trans (add_le_add_left ((eLpNorm_add_le le_rfl).trans (add_le_add
          (eLpNorm_poissonInt_le le_rfl (memLp_one_iff_integrable.2 (hv.sub hai))
            (Ioo_subset_Ico_self hρ)) h)) _)
    _ ≤ ε / 3 + ε / 3 + ε / 3 := by gcongr
    _ = ε := ENNReal.add_thirds ε

/-- The Poisson means of an integrable function converge to it in `L¹(𝕋)`, with Bochner
integrals. -/
theorem tendsto_integral_norm_poissonInt_sub {v : UnitAddCircle → ℝ}
    (hv : Integrable v haarAddCircle) :
    Tendsto (fun ρ : ℝ ↦ ∫ t : UnitAddCircle, ‖poissonInt v (ρ * toCircle t) - v t‖
      ∂haarAddCircle) (𝓝[<] 1) (𝓝 0) := by
  refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_eLpNorm_poissonInt_sub hv)).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ hρ
  have hi : Integrable (fun t : UnitAddCircle ↦ poissonInt v (ρ * toCircle t) - v t)
      haarAddCircle :=
    (continuous_poissonInt hv (Ioo_subset_Ico_self hρ)).integrable_of_compactSpace.sub hv
  rw [Function.comp_apply, hi.eLpNorm_one_eq_ofReal_integral_norm,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]

/-- Along a subsequence of radii the Poisson means converge almost everywhere. -/
theorem exists_seq_ae_tendsto_poissonInt {v : UnitAddCircle → ℝ}
    (hv : Integrable v haarAddCircle) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝[<] 1)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ t : UnitAddCircle ∂haarAddCircle,
      Tendsto (fun n ↦ poissonInt v (r (ns n) * toCircle t)) atTop (𝓝 (v t)) :=
  (tendstoInMeasure_of_tendsto_eLpNorm (p := 1)
    (f := fun (n : ℕ) (t : UnitAddCircle) ↦ poissonInt v (r n * toCircle t)) one_ne_zero
    ((tendsto_eLpNorm_poissonInt_sub hv).comp hr)).exists_seq_tendsto_ae

/-! ### Jensen's inequality -/

/-- Jensen's inequality for the exponential and a density `p`. -/
private theorem exp_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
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
  have hle (x : α) : Real.exp m * (p x * a x + (1 - m) * p x) ≤ p x * Real.exp (a x) := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a x - m)) (Real.exp_pos m).le
    rw [← Real.exp_add, add_sub_cancel] at h
    exact le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left h (hp x))
  refine le_of_eq_of_le ?_ (integral_mono hi hpe hle)
  rw [integral_const_mul, integral_add hpa (hpi.const_mul _), integral_const_mul, h1, ← hm]
  ring

/-- Jensen's inequality for the Poisson integral of an exponential. -/
theorem exp_poissonInt_le {u w : UnitAddCircle → ℝ} (hu : Integrable u haarAddCircle)
    (hw : Integrable w haarAddCircle) (h : (fun t ↦ Real.exp (u t)) =ᵐ[haarAddCircle] w)
    (hz : ‖z‖ < 1) : Real.exp (poissonInt u z) ≤ poissonInt w z := by
  have he : (fun s : UnitAddCircle ↦ poissonKernel 0 z (toCircle s) * Real.exp (u s))
      =ᵐ[haarAddCircle] fun s ↦ poissonKernel 0 z (toCircle s) * w s :=
    h.mono fun s hs ↦ by simp only [hs]
  exact (exp_integral_mul_le (poissonKernel_circle_nonneg hz)
    (TauCeti.integral_poissonKernel_toCircle hz) (integrable_poissonKernel_smul hu hz)
    ((integrable_poissonKernel_smul hw hz).congr he.symm)).trans_eq (integral_congr_ae he)

end ContractiveHardy
