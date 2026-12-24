/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ContractiveHardy.Hardy.Basic
import AnalysisToolkit.CirclePolynomials.Riesz
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Integral.Circle.Haar
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# The Riesz projection

The analytic projection `P f(z) = ∑_{n ≥ 0} f̂(n) zⁿ` of an integrable function on the circle: its
coefficients, its Cauchy integral, the Poisson means of `f`, self-adjointness, the duality of
Lemma 8 and the theorem of M. Riesz.

## Implementation notes

* The Poisson means are obtained from the Cauchy integral
  `P f(ρ e(t)) = ∫ (1 - ρ e(t - s))⁻¹ f(s) ds`; the self-adjointness of `P` follows from it by
  Fubini.
* `differentiableOn_rieszProj` and `taylorCoeff_rieszProj` would hold without `Integrable f`, since
  the Fourier coefficients of a function that is not integrable are `0` in Lean.
-/

open MeasureTheory Metric Set Filter Topology AddCircle AnalysisToolkit
open scoped ENNReal NNReal Real

public section

namespace ContractiveHardy

variable {f g : UnitAddCircle → ℂ} {r r' q q' : ℝ≥0∞}

private theorem norm_fourierCoeff_le (hf : Integrable f haarAddCircle) (n : ℤ) :
    ‖AddCircle.fourierCoeff f n‖ ≤ ∫ t, ‖f t‖ ∂haarAddCircle :=
  norm_integral_le_of_norm_le hf.norm <| Eventually.of_forall fun t ↦ by
    rw [norm_smul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]

private theorem hasSum_rieszProj (hf : Integrable f haarAddCircle) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ AddCircle.fourierCoeff f n * z ^ n) (rieszProj f z) := by
  refine (Summable.of_norm_bounded (g := fun n ↦ (∫ t, ‖f t‖ ∂haarAddCircle) * ‖z‖ ^ n)
    ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left _) fun n ↦ ?_).hasSum
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (norm_fourierCoeff_le hf n) (by positivity)

/-- The Riesz projection of an integrable function is analytic in the disc. -/
theorem differentiableOn_rieszProj (hf : Integrable f haarAddCircle) :
    DifferentiableOn ℂ (rieszProj f) (ball 0 1) :=
  differentiableOn_of_hasSum fun _ hz ↦ hasSum_rieszProj hf (mem_ball_zero_iff.1 hz)

/-- The coefficients of the Riesz projection. -/
theorem taylorCoeff_rieszProj (hf : Integrable f haarAddCircle) (n : ℕ) :
    taylorCoeff (rieszProj f) n = AddCircle.fourierCoeff f n :=
  taylorCoeff_eq_of_hasSum (fun _ hz ↦ hasSum_rieszProj hf (mem_ball_zero_iff.1 hz)) n

private theorem norm_radius_mul_toCircle {ρ : ℝ} (hρ : 0 ≤ ρ) (u : UnitAddCircle) :
    ‖(ρ : ℂ) * toCircle u‖ = ρ := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hρ]

private theorem one_sub_radius_mul_toCircle_ne_zero {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1)
    (u : UnitAddCircle) : 1 - (ρ : ℂ) * toCircle u ≠ 0 := by
  intro h
  have := congrArg norm (sub_eq_zero.1 h)
  rw [norm_one, norm_radius_mul_toCircle hρ.1] at this
  exact hρ.2.ne this.symm

/-- The Cauchy kernel `(1 - ρ e(u))⁻¹`. -/
private noncomputable def cauchyKer (ρ : ℝ) (u : UnitAddCircle) : ℂ := (1 - (ρ : ℂ) * toCircle u)⁻¹

private theorem continuous_cauchyKer {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    Continuous (cauchyKer ρ) :=
  (continuous_const.sub (continuous_const.mul
    (continuous_subtypeVal.comp AddCircle.continuous_toCircle))).inv₀
      (one_sub_radius_mul_toCircle_ne_zero hρ)

private theorem norm_cauchyKer_le {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) (u : UnitAddCircle) :
    ‖cauchyKer ρ u‖ ≤ (1 - ρ)⁻¹ := by
  rw [cauchyKer, norm_inv]
  refine inv_anti₀ (sub_pos.2 hρ.2) ?_
  have := norm_sub_norm_le 1 ((ρ : ℂ) * toCircle u)
  rwa [norm_one, norm_radius_mul_toCircle hρ.1] at this

private theorem integrable_cauchyKer_mul (hf : Integrable f haarAddCircle) {ρ : ℝ}
    (hρ : ρ ∈ Ico (0 : ℝ) 1) (t : UnitAddCircle) :
    Integrable (fun s ↦ cauchyKer ρ (t - s) * f s) haarAddCircle :=
  hf.bdd_mul
    ((continuous_cauchyKer hρ).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun _ ↦ norm_cauchyKer_le hρ _)

private theorem toCircle_sub_pow (t s : UnitAddCircle) (n : ℕ) :
    (toCircle (t - s) : ℂ) ^ n = (toCircle t : ℂ) ^ n * AddCircle.fourier (-(n : ℤ)) s := by
  rw [AddCircle.fourier_apply, neg_smul, natCast_zsmul, sub_eq_add_neg, AddCircle.toCircle_add,
    AddCircle.toCircle_neg, AddCircle.toCircle_neg, AddCircle.toCircle_nsmul, Circle.coe_mul,
    mul_pow, Circle.coe_inv, Circle.coe_inv, Circle.coe_pow, inv_pow]

/-- The Riesz projection as a Cauchy integral. -/
private theorem rieszProj_eq_integral_cauchyKer (hf : Integrable f haarAddCircle) {ρ : ℝ}
    (hρ : ρ ∈ Ico (0 : ℝ) 1) (t : UnitAddCircle) :
    rieszProj f (ρ * toCircle t) = ∫ s, cauchyKer ρ (t - s) * f s ∂haarAddCircle := by
  have key : HasSum (fun n : ℕ ↦ ∫ s, ((ρ : ℂ) * toCircle (t - s)) ^ n * f s ∂haarAddCircle)
      (∫ s, cauchyKer ρ (t - s) * f s ∂haarAddCircle) := by
    refine hasSum_integral_of_dominated_convergence (fun n s ↦ ρ ^ n * ‖f s‖) (fun n ↦ ?_)
      (fun n ↦ Eventually.of_forall fun s ↦ ?_) (Eventually.of_forall fun s ↦ ?_) ?_
      (Eventually.of_forall fun s ↦ ?_)
    · exact (((continuous_const.mul (continuous_subtypeVal.comp (AddCircle.continuous_toCircle.comp
        (continuous_const.sub continuous_id)))).pow n).aestronglyMeasurable).mul
          hf.aestronglyMeasurable
    · rw [norm_mul, norm_pow, norm_radius_mul_toCircle hρ.1]
    · exact (summable_geometric_of_lt_one hρ.1 hρ.2).mul_right _
    · simp_rw [tsum_mul_right]
      exact hf.norm.const_mul _
    · exact (hasSum_geometric_of_norm_lt_one
        ((norm_radius_mul_toCircle hρ.1 _).trans_lt hρ.2)).mul_right _
  refine (key.congr_fun fun n ↦ ?_).tsum_eq
  simp_rw [mul_pow, toCircle_sub_pow, mul_assoc, integral_const_mul]
  rw [AddCircle.fourierCoeff]
  simp only [smul_eq_mul]
  ring

private theorem integral_cauchyKer {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    ∫ u, cauchyKer ρ u ∂haarAddCircle = 1 := by
  have h : DiffContOnCl ℂ (fun z : ℂ ↦ (1 - ρ * z)⁻¹) (ball 0 |(1 : ℝ)|) := by
    refine DifferentiableOn.diffContOnCl fun z hz ↦ ?_
    rw [abs_one] at hz
    have hz' : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 (closure_ball_subset_closedBall hz)
    have : 1 - (ρ : ℂ) * z ≠ 0 := by
      intro h0
      have := congrArg norm (sub_eq_zero.1 h0)
      rw [norm_one, norm_mul, Complex.norm_of_nonneg hρ.1] at this
      nlinarith [hρ.1, hρ.2, norm_nonneg z]
    exact (((differentiableAt_const _).sub (differentiableAt_id.const_mul _)).inv
      this).differentiableWithinAt
  simpa [cauchyKer] using AddCircle.integral_haarAddCircle_comp_toCircle_eq_apply (T := 1) h

/-- The Poisson kernel `(1 - ρ²) / |1 - ρ e(u)|²`. -/
private noncomputable def poissonDens (ρ : ℝ) (u : UnitAddCircle) : ℝ :=
  (1 - ρ ^ 2) / ‖1 - (ρ : ℂ) * toCircle u‖ ^ 2

private theorem poissonDens_nonneg {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) (u : UnitAddCircle) :
    0 ≤ poissonDens ρ u :=
  div_nonneg (by nlinarith [hρ.1, hρ.2]) (sq_nonneg _)

private theorem continuous_poissonDens {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    Continuous (poissonDens ρ) :=
  continuous_const.div ((continuous_const.sub (continuous_const.mul
    (continuous_subtypeVal.comp AddCircle.continuous_toCircle))).norm.pow 2)
      fun u ↦ pow_ne_zero _ (norm_ne_zero_iff.2 (one_sub_radius_mul_toCircle_ne_zero hρ u))

private theorem ofReal_poissonDens {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) (u : UnitAddCircle) :
    (poissonDens ρ u : ℂ) = cauchyKer ρ u + starRingEnd ℂ (cauchyKer ρ u) - 1 := by
  have h0 := one_sub_radius_mul_toCircle_ne_zero hρ u
  have h0' : starRingEnd ℂ (1 - (ρ : ℂ) * toCircle u) ≠ 0 := (map_ne_zero _).2 h0
  have hw : (ρ : ℂ) * toCircle u * starRingEnd ℂ ((ρ : ℂ) * toCircle u) = (ρ : ℂ) ^ 2 := by
    rw [Complex.mul_conj', norm_radius_mul_toCircle hρ.1]
  rw [poissonDens, Complex.ofReal_div, Complex.ofReal_pow ‖_‖, ← Complex.mul_conj', cauchyKer,
    map_inv₀]
  field_simp
  rw [map_sub, map_one]
  push_cast
  linear_combination hw

private theorem integral_poissonDens {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    ∫ u, poissonDens ρ u ∂haarAddCircle = 1 := by
  have hK : Integrable (cauchyKer ρ) haarAddCircle :=
    (continuous_cauchyKer hρ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hK' : Integrable (fun u ↦ starRingEnd ℂ (cauchyKer ρ u)) haarAddCircle :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hK
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [ofReal_poissonDens hρ]
  rw [integral_sub (hK.fun_add hK') (integrable_const _), integral_add hK hK', integral_conj,
    integral_cauchyKer hρ]
  simp

/-- The antianalytic part of `f`, conjugated. -/
private noncomputable def antiPart (f : UnitAddCircle → ℂ) (z : ℂ) : ℂ :=
  rieszProj (fun t ↦ starRingEnd ℂ (f t)) z - starRingEnd ℂ (AddCircle.fourierCoeff f 0)

private theorem integrable_conj (hf : Integrable f haarAddCircle) :
    Integrable (fun t ↦ starRingEnd ℂ (f t)) haarAddCircle :=
  Complex.conjCLE.toContinuousLinearMap.integrable_comp hf

private theorem differentiableOn_antiPart (hf : Integrable f haarAddCircle) :
    DifferentiableOn ℂ (antiPart f) (ball 0 1) :=
  (differentiableOn_rieszProj (integrable_conj hf)).sub_const _

private theorem antiPart_zero (hf : Integrable f haarAddCircle) : antiPart f 0 = 0 := by
  have h := hasSum_rieszProj (integrable_conj hf) (z := 0) (by simp)
  have h0 : rieszProj (fun t ↦ starRingEnd ℂ (f t)) 0 =
      AddCircle.fourierCoeff (fun t ↦ starRingEnd ℂ (f t)) 0 := by
    refine h.unique ?_
    convert hasSum_single (f := fun n : ℕ ↦
      AddCircle.fourierCoeff (fun t ↦ starRingEnd ℂ (f t)) n * (0 : ℂ) ^ n) 0
        (fun n hn ↦ by simp [zero_pow hn]) using 1
    simp
  rw [antiPart, h0, sub_eq_zero]
  simp [AddCircle.fourierCoeff, integral_conj]

/-- The Poisson means of `f` are the sum of `P f` and of the conjugate of the antianalytic part. -/
private theorem rieszProj_add_conj_antiPart (hf : Integrable f haarAddCircle) {ρ : ℝ}
    (hρ : ρ ∈ Ico (0 : ℝ) 1) (t : UnitAddCircle) :
    rieszProj f (ρ * toCircle t) + starRingEnd ℂ (antiPart f (ρ * toCircle t)) =
      ∫ u, (poissonDens ρ u : ℂ) * f (t - u) ∂haarAddCircle := by
  have h1 := integrable_cauchyKer_mul hf hρ t
  have h2 : Integrable (fun s ↦ starRingEnd ℂ (cauchyKer ρ (t - s)) * f s) haarAddCircle :=
    hf.bdd_mul (Complex.continuous_conj.comp ((continuous_cauchyKer hρ).comp
      (continuous_const.sub continuous_id))).aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ (RCLike.norm_conj _).trans_le (norm_cauchyKer_le hρ _))
  have h3 : starRingEnd ℂ (antiPart f (ρ * toCircle t)) =
      ∫ s, starRingEnd ℂ (cauchyKer ρ (t - s)) * f s ∂haarAddCircle -
        ∫ s, f s ∂haarAddCircle := by
    rw [antiPart, rieszProj_eq_integral_cauchyKer (integrable_conj hf) hρ, map_sub, ← integral_conj,
      Complex.conj_conj]
    congr 1
    · simp_rw [map_mul, Complex.conj_conj]
    · simp [AddCircle.fourierCoeff]
  have h4 := integral_sub_left_eq_self
    (fun s ↦ (poissonDens ρ (t - s) : ℂ) * f s) haarAddCircle t
  simp only [sub_sub_cancel] at h4
  rw [h4, h3, rieszProj_eq_integral_cauchyKer hf hρ]
  simp_rw [ofReal_poissonDens hρ, sub_mul, add_mul, one_mul]
  rw [integral_sub (h1.fun_add h2) hf, integral_add h1 h2]
  ring

private theorem eLpNorm_poisson_le {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) (hr : 1 ≤ r)
    (hf : MemLp f r haarAddCircle) :
    eLpNorm (fun t ↦ ∫ u, (poissonDens ρ u : ℂ) * f (t - u) ∂haarAddCircle) r haarAddCircle ≤
      eLpNorm f r haarAddCircle := by
  have hP : ∫⁻ u, ‖(poissonDens ρ u : ℂ)‖ₑ ∂haarAddCircle = 1 := by
    have hi : Integrable (poissonDens ρ) haarAddCircle :=
      (continuous_poissonDens hρ).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have he (u : UnitAddCircle) : ‖(poissonDens ρ u : ℂ)‖ₑ = ENNReal.ofReal (poissonDens ρ u) := by
      rw [← ofReal_norm, Complex.norm_of_nonneg (poissonDens_nonneg hρ u)]
    simp_rw [he]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (poissonDens_nonneg hρ)),
      integral_poissonDens hρ, ENNReal.ofReal_one]
  have hmeas : AEStronglyMeasurable
      (fun x : UnitAddCircle × UnitAddCircle ↦ (poissonDens ρ x.2 : ℂ) * f (x.1 - x.2))
      (haarAddCircle.prod haarAddCircle) :=
    ((Complex.continuous_ofReal.comp ((continuous_poissonDens hρ).comp
      continuous_snd)).aestronglyMeasurable).mul
      (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub haarAddCircle haarAddCircle))
  have hPm : Measurable fun u ↦ ‖(poissonDens ρ u : ℂ)‖ₑ :=
    (Complex.continuous_ofReal.comp (continuous_poissonDens hρ)).measurable.eNorm
  rcases eq_or_ne r ∞ with rfl | hrt
  · rw [eLpNorm_exponent_top hmeas.integral_prod_right', eLpNorm_exponent_top
      hf.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun t ↦ ?_)
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    have hm := Measure.measurePreserving_sub_left haarAddCircle t
    have hb : ∀ᵐ u ∂haarAddCircle, ‖f (t - u)‖ₑ ≤ eLpNormEssSup f haarAddCircle :=
      hm.quasiMeasurePreserving.ae (eNorm_ae_le_eLpNormEssSup f haarAddCircle)
    calc ∫⁻ u, ‖(poissonDens ρ u : ℂ) * f (t - u)‖ₑ ∂haarAddCircle
        ≤ ∫⁻ u, ‖(poissonDens ρ u : ℂ)‖ₑ * eLpNormEssSup f haarAddCircle ∂haarAddCircle := by
          refine lintegral_mono_ae (hb.mono fun u hu ↦ ?_)
          rw [eNorm_mul]
          gcongr
      _ = eLpNormEssSup f haarAddCircle := by
          rw [lintegral_mul_const _ hPm, hP, one_mul]
  · refine (TauCeti.eLpNorm_integral_le_lintegral_eLpNorm_of_ne_top
      (F := fun t u ↦ (poissonDens ρ u : ℂ) * f (t - u)) hmeas hr hrt).trans_eq ?_
    have he (u : UnitAddCircle) :
        eLpNorm (fun t ↦ (poissonDens ρ u : ℂ) * f (t - u)) r haarAddCircle =
          ‖(poissonDens ρ u : ℂ)‖ₑ * eLpNorm f r haarAddCircle := by
      have hm := measurePreserving_sub_right haarAddCircle u
      rw [← eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hm]
      exact eLpNorm_const_smul (poissonDens ρ u : ℂ) (f ∘ fun t ↦ t - u) r haarAddCircle
    simp_rw [he]
    rw [lintegral_mul_const _ hPm, hP, one_mul]

/-- The Poisson means of `f`: an analytic part, which is `P f`, and an antianalytic part without
constant term, with a norm that is at most that of `f`. -/
theorem exists_poisson_split (hr : 1 ≤ r) (hf : MemLp f r haarAddCircle) :
    ∃ k : ℂ → ℂ, DifferentiableOn ℂ k (ball 0 1) ∧ k 0 = 0 ∧ ∀ ρ ∈ Ioo (0 : ℝ) 1,
      eLpNorm (fun t : UnitAddCircle ↦ rieszProj f (ρ * toCircle t) +
        starRingEnd ℂ (k (ρ * toCircle t))) r haarAddCircle ≤ eLpNorm f r haarAddCircle := by
  have hfi := hf.integrable hr
  refine ⟨antiPart f, differentiableOn_antiPart hfi, antiPart_zero hfi, fun ρ hρ ↦ ?_⟩
  have hρ' : ρ ∈ Ico (0 : ℝ) 1 := ⟨hρ.1.le, hρ.2⟩
  simp_rw [rieszProj_add_conj_antiPart hfi hρ']
  exact eLpNorm_poisson_le hρ' hr hf

/-- The Riesz projection is self-adjoint. -/
theorem integral_rieszProj_mul_conj (hf : Integrable f haarAddCircle)
    (hg : Integrable g haarAddCircle)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    ∫ t, rieszProj f (ρ * toCircle t) * starRingEnd ℂ (g t) ∂haarAddCircle =
      ∫ t, f t * starRingEnd ℂ (rieszProj g (ρ * toCircle t)) ∂haarAddCircle := by
  have hρ' : ρ ∈ Ico (0 : ℝ) 1 := ⟨hρ.1.le, hρ.2⟩
  have hconj (u v : UnitAddCircle) :
      starRingEnd ℂ (cauchyKer ρ (u - v)) = cauchyKer ρ (v - u) := by
    rw [cauchyKer, cauchyKer, map_inv₀, map_sub, map_one, map_mul, Complex.conj_ofReal,
      ← Circle.coe_inv_eq_conj, ← AddCircle.toCircle_neg, neg_sub]
  have hint : Integrable (Function.uncurry fun t s ↦
      cauchyKer ρ (t - s) * f s * starRingEnd ℂ (g t)) (haarAddCircle.prod haarAddCircle) := by
    have h := ((integrable_conj hg).mul_prod hf).bdd_mul
      (f := fun x : UnitAddCircle × UnitAddCircle ↦ cauchyKer ρ (x.1 - x.2))
      ((continuous_cauchyKer hρ').comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ norm_cauchyKer_le hρ' _)
    refine h.congr (Eventually.of_forall fun x ↦ ?_)
    simp only [Function.uncurry]
    ring
  calc ∫ t, rieszProj f (ρ * toCircle t) * starRingEnd ℂ (g t) ∂haarAddCircle
      = ∫ t, ∫ s, cauchyKer ρ (t - s) * f s * starRingEnd ℂ (g t) ∂haarAddCircle
          ∂haarAddCircle := by
        simp_rw [rieszProj_eq_integral_cauchyKer hf hρ', integral_mul_const]
    _ = ∫ s, ∫ t, cauchyKer ρ (t - s) * f s * starRingEnd ℂ (g t) ∂haarAddCircle
          ∂haarAddCircle := integral_integral_swap hint
    _ = ∫ t, f t * starRingEnd ℂ (rieszProj g (ρ * toCircle t)) ∂haarAddCircle := by
        refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
        simp only
        rw [rieszProj_eq_integral_cauchyKer hg hρ', ← integral_conj, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        simp only [map_mul, hconj]
        ring

private theorem continuous_radius_circle {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    Continuous fun t : UnitAddCircle ↦ h (ρ * toCircle t) :=
  hh.continuousOn.comp_continuous (continuous_const.mul
    (continuous_subtypeVal.comp AddCircle.continuous_toCircle))
    fun t ↦ mem_ball_zero_iff.2 ((norm_radius_mul_toCircle hρ.1 t).trans_lt hρ.2)

private theorem rieszContractive_conj {r r' q q' : ℝ≥0∞} [r.HolderConjugate r']
    [q.HolderConjugate q'] (h : RieszContractive r q) : RieszContractive q' r' := by
  have : r'.HolderConjugate r := ENNReal.HolderConjugate.symm
  have : q'.HolderConjugate q := ENNReal.HolderConjugate.symm
  have hr : 1 ≤ r := ENNReal.HolderConjugate.one_le r r'
  have hq' : 1 ≤ q' := ENNReal.HolderConjugate.one_le q' q
  intro g hg
  have hgi := hg.integrable hq'
  refine iSup₂_le fun ρ hρ ↦ ?_
  have hρ' : ρ ∈ Ico (0 : ℝ) 1 := ⟨hρ.1.le, hρ.2⟩
  have hH : MemLp (fun t : UnitAddCircle ↦ rieszProj g (ρ * toCircle t)) r' haarAddCircle :=
    (continuous_radius_circle (differentiableOn_rieszProj hgi) hρ').memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine hH.eLpNorm_le_of_forall_enorm_integral_mul_le (q' := r) fun φ hφ ↦ ?_
  have hψ : MemLp (fun t ↦ starRingEnd ℂ (φ t)) r haarAddCircle := hφ.star
  have hψi := hψ.integrable hr
  have hPψ : MemLp (fun t : UnitAddCircle ↦
      rieszProj (fun t ↦ starRingEnd ℂ (φ t)) (ρ * toCircle t)) q haarAddCircle :=
    (continuous_radius_circle (differentiableOn_rieszProj hψi) hρ').memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have e1 := integral_rieszProj_mul_conj hgi hψi hρ
  simp only [Complex.conj_conj] at e1
  rw [e1]
  have hnorm : eLpNorm (fun t ↦ starRingEnd ℂ (φ t)) r haarAddCircle =
      eLpNorm φ r haarAddCircle := eLpNorm_star
  have hbound : eLpNorm (fun t : UnitAddCircle ↦
      rieszProj (fun t ↦ starRingEnd ℂ (φ t)) (ρ * toCircle t)) q haarAddCircle ≤
      eLpNorm φ r haarAddCircle :=
    ((le_iSup₂ (f := fun (ρ : ℝ) (_ : ρ ∈ Ioo (0 : ℝ) 1) ↦ eLpNorm (fun t : UnitAddCircle ↦
      rieszProj (fun t ↦ starRingEnd ℂ (φ t)) (ρ * toCircle t)) q haarAddCircle) ρ hρ).trans
        (h _ hψ)).trans_eq hnorm
  calc ‖∫ t, g t * starRingEnd ℂ (rieszProj (fun t ↦ starRingEnd ℂ (φ t)) (ρ * toCircle t))
        ∂haarAddCircle‖ₑ
      ≤ eLpNorm (fun t ↦ g t * starRingEnd ℂ
          (rieszProj (fun t ↦ starRingEnd ℂ (φ t)) (ρ * toCircle t))) 1 haarAddCircle := by
        have hm : AEStronglyMeasurable (fun t ↦ g t * starRingEnd ℂ
            (rieszProj (fun t ↦ starRingEnd ℂ (φ t)) (ρ * toCircle t))) haarAddCircle :=
          hg.aestronglyMeasurable.fun_mul hPψ.star.aestronglyMeasurable
        rw [eLpNorm_one_eq_lintegral_eNorm hm]
        exact eNorm_integral_le_lintegral_eNorm _
    _ ≤ eLpNorm g q' haarAddCircle * eLpNorm (fun t : UnitAddCircle ↦
          rieszProj (fun t ↦ starRingEnd ℂ (φ t)) (ρ * toCircle t)) q haarAddCircle := by
        have := eLpNorm_le_eLpNorm_mul_eLpNorm (p := q') (q := q) (r := 1)
          (fun x y : ℂ ↦ x * y) 1 continuous_mul hg.aestronglyMeasurable
          hPψ.star.aestronglyMeasurable (Eventually.of_forall fun _ ↦ by simp)
        simpa using this
    _ ≤ eLpNorm g q' haarAddCircle * eLpNorm φ r haarAddCircle := mul_le_mul_right hbound _

/-- **The duality of Lemma 8**: `P : L^r → H^q` is contractive if and only if `P : L^{q*} → H^{r*}`
is. -/
theorem rieszContractive_iff_conj [r.HolderConjugate r'] [q.HolderConjugate q'] :
    RieszContractive r q ↔ RieszContractive q' r' := by
  have : r'.HolderConjugate r := ENNReal.HolderConjugate.symm
  have : q'.HolderConjugate q := ENNReal.HolderConjugate.symm
  exact ⟨rieszContractive_conj, rieszContractive_conj⟩

private theorem integral_fourier (n : ℤ) :
    ∫ t : UnitAddCircle, AddCircle.fourier n t ∂haarAddCircle = if n = 0 then 1 else 0 := by
  split_ifs with h
  · simp [h]
  · exact integral_eq_zero_of_add_right_eq_neg (AddCircle.fourier_add_half_inv_index h one_pos)

/-- The Fourier coefficients of an absolutely convergent trigonometric series. -/
theorem hasSum_fourierCoeff_series {a : ℕ → ℂ} (ha : Summable fun n ↦ ‖a n‖) (c : ℕ → ℤ)
    (m : ℤ) : HasSum (fun n ↦ if c n = m then a n else 0)
      (AddCircle.fourierCoeff
        (fun t : UnitAddCircle ↦ ∑' n, a n * AddCircle.fourier (c n) t) m) := by
  have hn (n : ℕ) (t : UnitAddCircle) : ‖a n * AddCircle.fourier (c n) t‖ = ‖a n‖ := by
    rw [norm_mul, AddCircle.fourier_apply, Circle.norm_coe, mul_one]
  set e := fun n : ℤ ↦ ⇑(AddCircle.fourier (T := 1) n)
  have key : HasSum (fun n ↦ ∫ t, e (-m) t * (a n * e (c n) t) ∂haarAddCircle)
      (∫ t, e (-m) t * (∑' n, a n * e (c n) t) ∂haarAddCircle) := by
    refine hasSum_integral_of_dominated_convergence (fun n _ ↦ ‖a n‖) (fun n ↦ ?_)
      (fun n ↦ Eventually.of_forall fun t ↦ ?_) (Eventually.of_forall fun _ ↦ ha)
      (integrable_const _) (Eventually.of_forall fun t ↦ ?_)
    · exact ((AddCircle.fourier (-m)).continuous.mul
        (continuous_const.mul (AddCircle.fourier (c n)).continuous)).aestronglyMeasurable
    · simp only [e]
      rw [norm_mul, hn, AddCircle.fourier_apply, Circle.norm_coe, one_mul]
    · exact (Summable.of_norm (ha.congr fun n ↦ (hn n t).symm)).hasSum.mul_left _
  refine key.congr_fun fun n ↦ ?_
  have h (t : UnitAddCircle) : e (-m) t * (a n * e (c n) t) = a n * e (-m + c n) t := by
    simp only [e, AddCircle.fourier_add]
    ring
  simp_rw [h, integral_const_mul, e, integral_fourier, neg_add_eq_zero, eq_comm (a := m)]
  split_ifs <;> simp

private theorem fourier_natCast (n : ℕ) (t : UnitAddCircle) :
    AddCircle.fourier (n : ℤ) t = (toCircle t : ℂ) ^ n := by
  rw [AddCircle.fourier_apply, natCast_zsmul, AddCircle.toCircle_nsmul, Circle.coe_pow]

/-- The coefficients of the Poisson means, for nonnegative frequencies. -/
private theorem fourierCoeff_poissonMean (hf : Integrable f haarAddCircle) {ρ : ℝ}
    (hρ : ρ ∈ Ico (0 : ℝ) 1) (m : ℕ) :
    AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ rieszProj f (ρ * toCircle t) +
      starRingEnd ℂ (antiPart f (ρ * toCircle t))) m = ρ ^ m * AddCircle.fourierCoeff f m := by
  have hfc := integrable_conj hf
  have hs {h : UnitAddCircle → ℂ} (hh : Integrable h haarAddCircle) :
      Summable fun n : ℕ ↦ ‖AddCircle.fourierCoeff h n * (ρ : ℂ) ^ n‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one hρ.1 hρ.2).mul_left (∫ t, ‖h t‖ ∂haarAddCircle))
    rw [norm_mul, norm_pow, Complex.norm_of_nonneg hρ.1]
    exact mul_le_mul_of_nonneg_right (norm_fourierCoeff_le hh n) (pow_nonneg hρ.1 n)
  set a : ℕ → ℂ := fun n ↦ AddCircle.fourierCoeff f n * (ρ : ℂ) ^ n with ha
  set b : ℕ → ℂ := fun n ↦ if n = 0 then 0 else
    starRingEnd ℂ (AddCircle.fourierCoeff (fun t ↦ starRingEnd ℂ (f t)) n * (ρ : ℂ) ^ n) with hb
  have hbs : Summable fun n ↦ ‖b n‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (hs hfc)
    simp only [hb]
    split_ifs
    · rw [norm_zero]
      exact norm_nonneg _
    · rw [RCLike.norm_conj]
  have hn (t : UnitAddCircle) : ‖(ρ : ℂ) * toCircle t‖ < 1 :=
    (norm_radius_mul_toCircle hρ.1 t).trans_lt hρ.2
  have h1 : (fun t : UnitAddCircle ↦ rieszProj f (ρ * toCircle t)) =
      fun t ↦ ∑' n : ℕ, a n * AddCircle.fourier (n : ℤ) t := by
    funext t
    refine tsum_congr fun n ↦ ?_
    rw [fourier_natCast, mul_pow, ha, mul_assoc]
  have h2 : (fun t : UnitAddCircle ↦ starRingEnd ℂ (antiPart f (ρ * toCircle t))) =
      fun t ↦ ∑' n : ℕ, b n * AddCircle.fourier (-(n : ℤ)) t := by
    funext t
    have h := (hasSum_rieszProj hfc (hn t)).sub (hasSum_ite_eq (0 : ℕ)
      (starRingEnd ℂ (AddCircle.fourierCoeff f 0)))
    have h' : HasSum (fun n : ℕ ↦ if n = 0 then 0 else
        AddCircle.fourierCoeff (fun t ↦ starRingEnd ℂ (f t)) n * ((ρ : ℂ) * toCircle t) ^ n)
        (antiPart f (ρ * toCircle t)) := by
      refine h.congr_fun fun n ↦ ?_
      rcases eq_or_ne n 0 with rfl | h0
      · simp [AddCircle.fourierCoeff, integral_conj]
      · simp [h0]
    refine (Complex.hasSum_conj'.2 h').tsum_eq.symm.trans (tsum_congr fun n ↦ ?_)
    simp only [hb]
    split_ifs
    · rw [map_zero, zero_mul]
    · rw [AddCircle.fourier_neg, fourier_natCast, mul_pow, ← mul_assoc, map_mul,
        map_pow (starRingEnd ℂ) (toCircle t : ℂ)]
  have c1 : Continuous fun t : UnitAddCircle ↦ rieszProj f (ρ * toCircle t) :=
    continuous_radius_circle (differentiableOn_rieszProj hf) hρ
  have c2 : Continuous fun t : UnitAddCircle ↦ starRingEnd ℂ (antiPart f (ρ * toCircle t)) :=
    Complex.continuous_conj.comp (continuous_radius_circle (differentiableOn_antiPart hf) hρ)
  have hadd := fourierCoeff_add
    (c1.integrable_of_hasCompactSupport (μ := haarAddCircle) (HasCompactSupport.of_compactSpace _))
    (c2.integrable_of_hasCompactSupport (μ := haarAddCircle) (HasCompactSupport.of_compactSpace _))
  refine (congrFun hadd m).trans ?_
  have e1 : AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ rieszProj f (ρ * toCircle t)) m =
      a m := by
    rw [h1]
    refine (hasSum_fourierCoeff_series (hs hf) (fun n ↦ (n : ℤ)) m).unique ?_
    convert hasSum_ite_eq m (a m) using 2 with n
    simp only [Nat.cast_inj]
    split_ifs with h
    · rw [h]
    · rfl
  have e2 : AddCircle.fourierCoeff
      (fun t : UnitAddCircle ↦ starRingEnd ℂ (antiPart f (ρ * toCircle t))) m = 0 := by
    rw [h2]
    refine (hasSum_fourierCoeff_series hbs (fun n ↦ -(n : ℤ)) m).unique ?_
    convert hasSum_zero with n
    split_ifs with h
    · have : n = 0 := by omega
      simp [hb, this]
    · rfl
  rw [Pi.add_apply, e1, e2, add_zero, ha, mul_comm]

private theorem circleAverage_partialSum_tendsto {a : ℕ → ℂ} (ha : Summable fun n ↦ ‖a n‖)
    {p : ℝ} (hp : 0 ≤ p) :
    Tendsto (fun N ↦ Real.circleAverage (fun z ↦ ‖∑ n ∈ Finset.range (N + 1), a n * z ^ n‖ ^ p) 0 1)
      atTop (𝓝 (Real.circleAverage (fun z ↦ ‖∑' n, a n * z ^ n‖ ^ p) 0 1)) := by
  have hz (θ : ℝ) (n : ℕ) : ‖a n * circleMap 0 1 θ ^ n‖ = ‖a n‖ := by
    rw [norm_mul, norm_pow, norm_circleMap_zero, abs_one, one_pow, mul_one]
  have hcont (N : ℕ) : Continuous fun θ ↦
      ‖∑ n ∈ Finset.range (N + 1), a n * circleMap 0 1 θ ^ n‖ ^ p :=
    (continuous_finsetSum _ fun n _ ↦
      continuous_const.mul ((continuous_circleMap 0 1).pow n)).norm.rpow_const fun _ ↦ Or.inr hp
  simp only [Real.circleAverage_def]
  refine Tendsto.const_smul (intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ (∑' n, ‖a n‖) ^ p) (Eventually.of_forall fun N ↦ (hcont N).aestronglyMeasurable)
    (Eventually.of_forall fun N ↦ Eventually.of_forall fun θ _ ↦ ?_) intervalIntegrable_const
    (Eventually.of_forall fun θ _ ↦ ?_)) _
  · rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    refine Real.rpow_le_rpow (norm_nonneg _) ((norm_sum_le _ _).trans ?_) hp
    simp_rw [hz]
    exact ha.sum_le_tsum _ fun _ _ ↦ norm_nonneg _
  · have h : Summable fun n ↦ a n * circleMap 0 1 θ ^ n :=
      Summable.of_norm (ha.congr fun n ↦ (hz θ n).symm)
    exact (h.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).norm.rpow_const (Or.inr hp)

/-- **The theorem of M. Riesz**: `P` is bounded from `L^q(𝕋)` to `H^q`, `1 < q < ∞`. -/
theorem exists_hardyNorm_rieszProj_le_mul {q : ℝ} (hq : 1 < q) : ∃ C : ℝ≥0,
    ∀ g : UnitAddCircle → ℂ, MemLp g (ENNReal.ofReal q) haarAddCircle →
      hardyNorm (ENNReal.ofReal q) (rieszProj g) ≤ C * eLpNorm g
        (ENNReal.ofReal q) haarAddCircle := by
  obtain ⟨C, hC, h⟩ := exists_circleAverage_norm_sum_fourierCoeff_rpow_le hq
  have hq0 : 0 < q := zero_lt_one.trans hq
  refine ⟨C.toNNReal ^ (1 / q), fun g hg ↦ iSup₂_le fun ρ hρ ↦ ?_⟩
  have hρ' : ρ ∈ Ico (0 : ℝ) 1 := ⟨hρ.1.le, hρ.2⟩
  have hr : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.2 hq.le
  have hgi := hg.integrable hr
  set F : ℂ → ℂ := fun z ↦ rieszProj g (ρ * z)
  set G : ℂ → ℂ := fun z ↦ rieszProj g (ρ * z) + starRingEnd ℂ (antiPart g (ρ * z)) with hG
  have hmaps : MapsTo (fun z : ℂ ↦ (ρ : ℂ) * z) (sphere 0 |(1 : ℝ)|) (ball 0 1) := by
    intro z hz
    rw [abs_one, mem_sphere_zero_iff_norm] at hz
    rw [mem_ball_zero_iff, norm_mul, hz, mul_one, Complex.norm_of_nonneg hρ.1.le]
    exact hρ.2
  have hFc : ContinuousOn F (sphere 0 |(1 : ℝ)|) :=
    (differentiableOn_rieszProj hgi).continuousOn.comp
      (continuousOn_const.mul continuousOn_id) hmaps
  have hGc : ContinuousOn G (sphere 0 |(1 : ℝ)|) :=
    hFc.add (Complex.continuous_conj.comp_continuousOn
      ((differentiableOn_antiPart hgi).continuousOn.comp
        (continuousOn_const.mul continuousOn_id) hmaps))
  set a : ℕ → ℂ := fun n ↦ AddCircle.fourierCoeff g n * (ρ : ℂ) ^ n with ha
  have has : Summable fun n ↦ ‖a n‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one hρ.1.le hρ.2).mul_left (∫ t, ‖g t‖ ∂haarAddCircle))
    rw [ha, norm_mul, norm_pow, Complex.norm_of_nonneg hρ.1.le]
    exact mul_le_mul_of_nonneg_right (norm_fourierCoeff_le hgi n) (pow_nonneg hρ.1.le n)
  have hcoef (k : ℕ) :
      AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ G (toCircle t)) k = a k := by
    change _ = AddCircle.fourierCoeff g k * (ρ : ℂ) ^ k
    rw [mul_comm]
    exact fourierCoeff_poissonMean hgi hρ' k
  have htsum (z : ℂ) : ∑' n, a n * z ^ n = F z :=
    tsum_congr fun n ↦ by
      simp only [ha, mul_pow, mul_assoc]
  have hmain : Real.circleAverage (fun z ↦ ‖F z‖ ^ q) 0 1 ≤
      C * Real.circleAverage (fun z ↦ ‖G z‖ ^ q) 0 1 := by
    simp_rw [← htsum]
    refine le_of_tendsto' (circleAverage_partialSum_tendsto has hq0.le) fun N ↦ ?_
    have := h N G (by rwa [abs_one] at hGc)
    simpa only [hcoef] using this
  have eF := eLpNorm_circle_eq (f := F) hq0 (r := 1) hFc
  have eG := eLpNorm_circle_eq (f := G) hq0 (r := 1) hGc
  simp only [Complex.ofReal_one, one_mul] at eF eG
  have hGle : eLpNorm (fun t : UnitAddCircle ↦ G (toCircle t)) (ENNReal.ofReal q) haarAddCircle ≤
      eLpNorm g (ENNReal.ofReal q) haarAddCircle := by
    simp only [hG, rieszProj_add_conj_antiPart hgi hρ']
    exact eLpNorm_poisson_le hρ' hr hg
  refine eF.trans_le (le_trans ?_ (mul_le_mul_right hGle _))
  rw [eG, ENNReal.coe_rpow_of_nonneg _ (one_div_nonneg.2 hq0.le),
    ← ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hq0.le)]
  refine ENNReal.rpow_le_rpow ?_ (one_div_nonneg.2 hq0.le)
  change _ ≤ ENNReal.ofReal C * _
  rw [← ENNReal.ofReal_mul hC.le]
  exact ENNReal.ofReal_le_ofReal hmain

end ContractiveHardy
