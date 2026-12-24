/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ContractiveHardy.Riesz.Contractive
public import ContractiveHardy.Dirichlet
public import ContractiveHardy.WeakType.Main
import TauCeti.MeasureTheory.Function.Lp.Dual

/-!
# Duality and Theorem 10

## Implementation notes

The functional of `exists_rieszProj_eq_of_hardyDualNorm` is first defined on the polynomials in
`L^p(𝕋)`; Hahn–Banach and `(L^p)* = L^r` give the density. The two inequalities for the pairing in
`A²_α` and `D_α` come from one Cauchy–Schwarz inequality.

In the proof of Theorem 10 the paper writes "Conjecture 3 with `r`" for Conjecture 4 and
"Corollary 1" for Conjecture 1 (NOTEBOOK).
-/

open MeasureTheory Metric Set Filter Topology AddCircle
open scoped ENNReal NNReal Real

public section

namespace ContractiveHardy

variable {f : ℂ → ℂ} {p r : ℝ≥0∞}

/-- The Hardy norm depends only on the values in the disc. -/
private lemma hardyNorm_congr_ball {g : ℂ → ℂ} (h : EqOn f g (ball 0 1)) :
    hardyNorm p f = hardyNorm p g := by
  refine iSup_congr fun ρ ↦ iSup_congr fun hρ ↦ ?_
  congr 1
  funext t
  refine h (mem_ball_zero_iff.2 ?_)
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hρ.1.le]
  exact hρ.2

private lemma continuous_eval_toCircle (h : Polynomial ℂ) :
    Continuous fun t : UnitAddCircle ↦ h.eval (toCircle t : ℂ) :=
  h.continuous.comp (continuous_subtypeVal.comp AddCircle.continuous_toCircle)

private lemma hardyNorm_eval (hp : p ≠ 0) (h : Polynomial ℂ) :
    hardyNorm p (fun z ↦ h.eval z) =
      eLpNorm (fun t : UnitAddCircle ↦ h.eval (toCircle t : ℂ)) p haarAddCircle :=
  hardyNorm_eq_eLpNorm (R := 2) one_lt_two h.differentiable.differentiableOn hp

private lemma taylorCoeff_eval (h : Polynomial ℂ) (n : ℕ) :
    taylorCoeff (fun z ↦ h.eval z) n = h.coeff n := by
  refine taylorCoeff_eq_of_hasSum (fun z _ ↦ ?_) n
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  exact hasSum_sum_of_ne_finset_zero fun m hm ↦ by
    rw [Polynomial.notMem_support_iff.1 hm, zero_mul]

/-- The pairing of a polynomial with the Fourier coefficients of `g` is an integral. -/
private lemma sum_coeff_mul_conj_fourierCoeff {g : UnitAddCircle → ℂ}
    (hg : Integrable g haarAddCircle) (h : Polynomial ℂ) :
    ∑ n ∈ h.support, h.coeff n * starRingEnd ℂ (AddCircle.fourierCoeff g n) =
      ∫ t : UnitAddCircle, h.eval (toCircle t : ℂ) * starRingEnd ℂ (g t) ∂haarAddCircle := by
  have hgc : Integrable (fun t ↦ starRingEnd ℂ (g t)) haarAddCircle :=
    (RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.integrable_comp hg
  have hi : ∀ n : ℕ, Integrable (fun t : UnitAddCircle ↦
      h.coeff n * ((toCircle t : ℂ) ^ n * starRingEnd ℂ (g t))) haarAddCircle := fun n ↦
    (hgc.bdd_mul (c := 1)
      ((continuous_subtypeVal.comp AddCircle.continuous_toCircle).pow n).aestronglyMeasurable
      (ae_of_all _ fun t ↦ by
        change ‖(toCircle t : ℂ) ^ n‖ ≤ 1
        rw [norm_pow, Circle.norm_coe, one_pow])).const_mul _
  have hc : ∀ n : ℕ, starRingEnd ℂ (AddCircle.fourierCoeff g n) =
      ∫ t : UnitAddCircle, (toCircle t : ℂ) ^ n * starRingEnd ℂ (g t) ∂haarAddCircle := by
    intro n
    rw [AddCircle.fourierCoeff, ← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    change starRingEnd ℂ (AddCircle.fourier (-(n : ℤ)) t * g t) =
      (toCircle t : ℂ) ^ n * starRingEnd ℂ (g t)
    rw [map_mul, AddCircle.fourier_neg, Complex.conj_conj, AddCircle.fourier_apply,
      natCast_zsmul, toCircle_nsmul, Circle.coe_pow]
  simp only [hc, ← integral_const_mul]
  rw [← integral_finsetSum _ fun n _ ↦ hi n]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  simp only [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul, mul_assoc]

/-- Hölder's inequality for the pairing of a polynomial with a function of the circle. -/
private lemma enorm_integral_eval_mul_conj_le [p.HolderConjugate r] {g : UnitAddCircle → ℂ}
    (hg : AEStronglyMeasurable g haarAddCircle) (h : Polynomial ℂ) :
    ‖∫ t : UnitAddCircle, h.eval (toCircle t : ℂ) * starRingEnd ℂ (g t) ∂haarAddCircle‖ₑ ≤
      eLpNorm (fun t : UnitAddCircle ↦ h.eval (toCircle t : ℂ)) p haarAddCircle *
        eLpNorm g r haarAddCircle := by
  have hgc : AEStronglyMeasurable (fun t ↦ starRingEnd ℂ (g t)) haarAddCircle :=
    Complex.continuous_conj.comp_aestronglyMeasurable hg
  have hm := (continuous_eval_toCircle h).aestronglyMeasurable (μ := haarAddCircle)
  have h1 := eLpNorm_smul_le_mul_eLpNorm (p := p) (q := r) (r := 1) hm hgc
  have h2 : eLpNorm (fun t ↦ starRingEnd ℂ (g t)) r haarAddCircle =
      eLpNorm g r haarAddCircle :=
    eLpNorm_congr_norm_ae hgc hg (ae_of_all _ fun t ↦ RCLike.norm_conj _)
  rw [h2, eLpNorm_one_eq_lintegral_eNorm (hm.smul hgc)] at h1
  exact (eNorm_integral_le_lintegral_eNorm _).trans h1

/-- The Fourier coefficients of `f` on the circle of radius `ρ`. -/
private lemma fourierCoeff_circle (hf : DifferentiableOn ℂ f (ball 0 1)) {ρ : ℝ}
    (hρ : ρ ∈ Ico (0 : ℝ) 1) (n : ℕ) :
    AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ f (ρ * toCircle t)) n =
      taylorCoeff f n * ρ ^ n := by
  set c : ℤ → ℂ := Function.extend (Nat.cast : ℕ → ℤ) (fun m ↦ taylorCoeff f m * ρ ^ m) 0
   
  have hinj : Function.Injective (Nat.cast : ℕ → ℤ) := Nat.cast_injective
  have hcn : ∀ m : ℕ, c m = taylorCoeff f m * ρ ^ m := fun m ↦ hinj.extend_apply _ _ m
  have hc0 : ∀ i ∉ range (Nat.cast : ℕ → ℤ), c i = 0 := fun i hi ↦
    Function.extend_apply' _ _ _ hi
  have hmem : ∀ z : ℂ, ‖z‖ = 1 → (ρ : ℂ) * z ∈ ball (0 : ℂ) 1 := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul, hz, mul_one, Complex.norm_of_nonneg hρ.1]
    exact hρ.2
  have hsum : Summable (‖c ·‖) := by
    rw [← hinj.summable_iff fun i hi ↦ by rw [hc0 i hi, norm_zero]]
    refine (hasSum_taylorCoeff hf (hmem 1 norm_one)).summable.norm.congr fun m ↦ ?_
    simp only [Function.comp_apply, hcn, mul_one]
  have h := AddCircle.fourierCoeff_eq_of_hasSum_of_summable_norm (T := 1)
    (f := fun t : UnitAddCircle ↦ f (ρ * toCircle t)) (c := c) (fun t ↦ ?_) hsum
  · rw [h, hcn]
  rw [← hinj.hasSum_iff fun i hi ↦ by rw [hc0 i hi, smul_zero]]
  refine (hasSum_taylorCoeff hf (hmem _ (Circle.norm_coe (toCircle t)))).congr_fun fun m ↦ ?_
  simp only [Function.comp_apply, hcn, smul_eq_mul, AddCircle.fourier_apply, natCast_zsmul,
    toCircle_nsmul, Circle.coe_pow, mul_pow]
  ring

/-- Cauchy–Schwarz for the pairing, in `A²_α` and `D_α`. -/
private lemma enorm_pairing_le {α : ℝ} (hα : 0 < α) (f : ℂ → ℂ) (h : Polynomial ℂ) :
    ‖∑ n ∈ h.support, h.coeff n * starRingEnd ℂ (taylorCoeff f n)‖ₑ ≤
      coeffNorm α (fun z ↦ h.eval z) * dirichletNorm α f := by
  have hc := binomCoeff_pos hα
  set s := h.support
  set u : ℕ → ℝ := fun n ↦ ‖h.coeff n‖ / √(binomCoeff α n) with hu
  set v : ℕ → ℝ := fun n ↦ ‖taylorCoeff f n‖ * √(binomCoeff α n) with hv
  have hu2 : ∀ n, u n ^ 2 = ‖h.coeff n‖ ^ 2 / binomCoeff α n := fun n ↦ by
    rw [hu, div_pow, Real.sq_sqrt (hc n).le]
  have hv2 : ∀ n, v n ^ 2 = ‖taylorCoeff f n‖ ^ 2 * binomCoeff α n := fun n ↦ by
    rw [hv, mul_pow, Real.sq_sqrt (hc n).le]
  have h1 : ‖∑ n ∈ s, h.coeff n * starRingEnd ℂ (taylorCoeff f n)‖ ≤
      √(∑ n ∈ s, u n ^ 2) * √(∑ n ∈ s, v n ^ 2) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ ↦ le_of_eq ?_).trans
      (Real.sum_mul_le_sqrt_mul_sqrt s u v))
    have : √(binomCoeff α n) ≠ 0 := (Real.sqrt_pos.2 (hc n)).ne'
    rw [norm_mul, RCLike.norm_conj, hu, hv]
    field_simp
  have key : ∀ w : ℕ → ℝ, ENNReal.ofReal (√(∑ n ∈ s, w n ^ 2)) =
      (∑ n ∈ s, ENNReal.ofReal (w n ^ 2)) ^ (1 / 2 : ℝ) := fun w ↦ by
    rw [← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ sq_nonneg (w n), Real.sqrt_eq_rpow,
      ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun n _ ↦ sq_nonneg (w n)) (by norm_num)]
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), key, key]
  refine mul_le_mul' (ENNReal.rpow_le_rpow ?_ (by norm_num))
    (ENNReal.rpow_le_rpow ?_ (by norm_num))
  · refine (Finset.sum_le_sum fun n _ ↦ le_of_eq ?_).trans (sum_le_tsum s)
    rw [hu2, taylorCoeff_eval]
  · refine (Finset.sum_le_sum fun n _ ↦ le_of_eq ?_).trans (sum_le_tsum s)
    rw [hv2]

/-- The easy half: `‖f‖_{(H^p)^*} ≤ ‖g‖_r` if `P g = f`. -/
theorem hardyDualNorm_le_eLpNorm [p.HolderConjugate r] {g : UnitAddCircle → ℂ}
    (hg : MemLp g r haarAddCircle) (hgf : EqOn (rieszProj g) f (ball 0 1)) :
    hardyDualNorm p f ≤ eLpNorm g r haarAddCircle := by
  have hr : 1 ≤ r := (ENNReal.HolderConjugate.symm : r.HolderConjugate p).one_le
  have hp : p ≠ 0 := (zero_lt_one.trans_le (ENNReal.HolderConjugate.one_le p r)).ne'
  have hgi : Integrable g haarAddCircle := hg.integrable hr
  have hco : ∀ n : ℕ, taylorCoeff f n = AddCircle.fourierCoeff g n := fun n ↦ by
    rw [← taylorCoeff_rieszProj hgi]
    have he : rieszProj g =ᶠ[𝓝 0] f :=
      hgf.eventuallyEq_of_mem (ball_mem_nhds 0 one_pos)
    rw [taylorCoeff, taylorCoeff, he.iteratedDeriv_eq]
  refine iSup₂_le fun h hh ↦ ?_
  simp only [hco]
  rw [sum_coeff_mul_conj_fourierCoeff hgi]
  refine (enorm_integral_eval_mul_conj_le (p := p) (r := r) hg.aestronglyMeasurable h).trans ?_
  rw [← hardyNorm_eval hp]
  exact mul_le_of_le_one_left' hh

/-- The norm of `(H^p)^*` is at most the norm of `H^r`. -/
theorem hardyDualNorm_le_hardyNorm [p.HolderConjugate r] (hf : DifferentiableOn ℂ f (ball 0 1)) :
    hardyDualNorm p f ≤ hardyNorm r f := by
  have hp : p ≠ 0 := (zero_lt_one.trans_le (ENNReal.HolderConjugate.one_le p r)).ne'
  refine iSup₂_le fun h hh ↦ ?_
  set S : ℝ → ℂ := fun ρ ↦
    ∑ n ∈ h.support, h.coeff n * starRingEnd ℂ (taylorCoeff f n * (ρ : ℂ) ^ n) with hS
  have hSc : Continuous S := by
    refine continuous_finsetSum _ fun n _ ↦ continuous_const.mul ?_
    exact Complex.continuous_conj.comp
      (continuous_const.mul (Complex.continuous_ofReal.pow n))
  have hS1 : S 1 = ∑ n ∈ h.support, h.coeff n * starRingEnd ℂ (taylorCoeff f n) := by
    simp [hS]
  rw [← hS1]
  refine le_of_tendsto ((hSc.tendsto 1).eNorm.mono_left (nhdsWithin_le_nhds (s := Iio 1))) ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ hρ
  have hcont : Continuous fun t : UnitAddCircle ↦ f (ρ * toCircle t) := by
    refine hf.continuousOn.comp_continuous (continuous_const.mul
      (continuous_subtypeVal.comp AddCircle.continuous_toCircle)) fun t ↦ ?_
    rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hρ.1.le]
    exact hρ.2
  have hSρ : S ρ = ∫ t : UnitAddCircle, h.eval (toCircle t : ℂ) *
      starRingEnd ℂ (f (ρ * toCircle t)) ∂haarAddCircle := by
    rw [← sum_coeff_mul_conj_fourierCoeff
      (g := fun t : UnitAddCircle ↦ f (ρ * toCircle t))
      (hcont.integrable_of_hasCompactSupport (.of_compactSpace _))]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [fourierCoeff_circle hf ⟨hρ.1.le, hρ.2⟩]
  rw [hSρ]
  refine (enorm_integral_eval_mul_conj_le (p := p) (r := r) hcont.aestronglyMeasurable h).trans ?_
  rw [← hardyNorm_eval hp]
  refine (mul_le_of_le_one_left' hh).trans ?_
  exact le_iSup₂ (f := fun ρ (_ : ρ ∈ Ioo (0 : ℝ) 1) ↦
    eLpNorm (fun t : UnitAddCircle ↦ f (ρ * toCircle t)) r haarAddCircle) ρ hρ

/-- The Hahn–Banach step: the pairing with `f` is given by a function of `L^r`. -/
private lemma exists_pairing_representation (hp : p ≠ ∞) [p.HolderConjugate r]
    (hfin : hardyDualNorm p f < ∞) :
    ∃ g : UnitAddCircle → ℂ, AEStronglyMeasurable g haarAddCircle ∧
      eLpNorm g r haarAddCircle ≤ hardyDualNorm p f ∧
      ∀ h : Polynomial ℂ, ∑ n ∈ h.support, h.coeff n * starRingEnd ℂ (taylorCoeff f n) =
        ∫ t : UnitAddCircle, h.eval (toCircle t : ℂ) * starRingEnd ℂ (g t) ∂haarAddCircle := by
  have hrp : r.HolderConjugate p := ENNReal.HolderConjugate.symm
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p r⟩
  have : Fact (1 ≤ r) := ⟨ENNReal.HolderConjugate.one_le r p⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out : (0 : ℝ≥0∞) < p).ne'
  set M := hardyDualNorm p f with hM
  set e : C(UnitAddCircle, ℂ) := AddCircle.fourier 1 with he
  set T : Polynomial ℂ →ₗ[ℂ] Lp ℂ p (haarAddCircle (T := 1)) :=
    (ContinuousMap.toLp p haarAddCircle ℂ).toLinearMap ∘ₗ (Polynomial.aeval e).toLinearMap
  have hTae : ∀ h : Polynomial ℂ, T h =ᵐ[haarAddCircle]
      fun t : UnitAddCircle ↦ h.eval (toCircle t : ℂ) := fun h ↦ by
    refine (ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℂ) haarAddCircle
      (Polynomial.aeval e h)).trans (ae_of_all _ fun t ↦ ?_)
    rw [Polynomial.aeval_continuousMap_apply, he, AddCircle.fourier_one]
  have hTn : ∀ h : Polynomial ℂ, hardyNorm p (fun z ↦ h.eval z) = ‖T h‖ₑ := fun h ↦ by
    rw [hardyNorm_eval hp0, Lp.eNorm_def, eLpNorm_congr_ae (hTae h)]
  set Λ : Polynomial ℂ →ₗ[ℂ] ℂ := Polynomial.lsum fun n ↦
    LinearMap.toSpanSingleton ℂ ℂ (starRingEnd ℂ (taylorCoeff f n)) with hΛ
  have hΛa : ∀ h : Polynomial ℂ,
      Λ h = ∑ n ∈ h.support, h.coeff n * starRingEnd ℂ (taylorCoeff f n) := fun h ↦ by
    rw [hΛ, Polynomial.lsum_apply, Polynomial.sum_def]
    rfl
  have hbound : ∀ h : Polynomial ℂ, ‖Λ h‖ ≤ M.toReal * ‖T h‖ := by
    intro h
    rcases eq_or_ne ‖T h‖ 0 with h0 | h0
    · have h1 : hardyNorm p (fun z ↦ h.eval z) = 0 := by
        rw [hTn, ← ofReal_norm, h0, ENNReal.ofReal_zero]
      have h2 := (hardyNorm_eq_zero_iff h.differentiable.differentiableOn hp0).1 h1
      have h3 : h = 0 := by
        ext n
        rw [← taylorCoeff_eval h n, Polynomial.coeff_zero]
        exact (forall_taylorCoeff_eq_zero_iff h.differentiable.differentiableOn).2 h2 n
      simp [h3]
    set k : Polynomial ℂ := ((‖T h‖⁻¹ : ℝ) : ℂ) • h with hk
    have hTk : ‖T k‖ = 1 := by
      rw [hk, map_smul, norm_smul, Complex.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
        inv_mul_cancel₀ h0]
    have h1 : ‖Λ k‖ₑ ≤ M := by
      rw [hΛa, hM]
      refine le_iSup₂ (f := fun (h : Polynomial ℂ) (_ : hardyNorm p (fun z ↦ h.eval z) ≤ 1) ↦
        ‖∑ n ∈ h.support, h.coeff n * starRingEnd ℂ (taylorCoeff f n)‖ₑ) k ?_
      rw [hTn, ← ofReal_norm, hTk, ENNReal.ofReal_one]
    have h2 := ENNReal.toReal_mono hfin.ne h1
    rw [toReal_eNorm, hk, map_smul, norm_smul,
      Complex.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)), inv_mul_eq_div,
      div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) h0.symm)] at h2
    exact h2
  have hker : LinearMap.ker T ≤ LinearMap.ker Λ := fun h hh ↦ by
    have := hbound h
    rw [LinearMap.mem_ker.1 hh, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.1 this
  set φ₀ : LinearMap.range T →ₗ[ℂ] ℂ :=
    (LinearMap.ker T).liftQ Λ hker ∘ₗ T.quotKerEquivRange.symm.toLinearMap with hφ₀
  have hφT : ∀ h, φ₀ ⟨T h, LinearMap.mem_range_self T h⟩ = Λ h := fun h ↦ by
    have : T.quotKerEquivRange.symm ⟨T h, LinearMap.mem_range_self T h⟩ =
        Submodule.Quotient.mk h := by
      rw [LinearEquiv.symm_apply_eq]
      exact Subtype.ext (T.quotKerEquivRange_apply_mk h).symm
    rw [hφ₀, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, this, Submodule.liftQ_apply]
  have hφb : ∀ x, ‖φ₀ x‖ ≤ M.toReal * ‖x‖ := by
    rintro ⟨x, h, rfl⟩
    rw [hφT]
    exact hbound h
  set φ := φ₀.mkContinuous M.toReal hφb
  obtain ⟨g', hg', hn⟩ := exists_extension_norm_eq (LinearMap.range T) φ
  obtain ⟨G, hG⟩ := Lp.toDual_surjective (𝕜 := ℂ) (μ := haarAddCircle) (p := r) (q := p) hp g'
  have hGM : ‖G‖ₑ ≤ M := by
    have h1 : ‖G‖ ≤ M.toReal := by
      rw [← (Lp.toDual ℂ haarAddCircle r p).norm_map G, hG, hn]
      exact φ₀.mkContinuous_norm_le ENNReal.toReal_nonneg hφb
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal h1).trans ENNReal.ofReal_toReal_le
  set g : UnitAddCircle → ℂ := fun t ↦ starRingEnd ℂ (G t) with hg
  have hGm : AEStronglyMeasurable G haarAddCircle := Lp.aestronglyMeasurable G
  have hgm : AEStronglyMeasurable g haarAddCircle :=
    Complex.continuous_conj.comp_aestronglyMeasurable hGm
  refine ⟨g, hgm, ?_, fun h ↦ ?_⟩
  · refine le_of_eq_of_le ?_ hGM
    rw [Lp.eNorm_def]
    exact eLpNorm_congr_norm_ae hgm hGm (ae_of_all _ fun t ↦ RCLike.norm_conj _)
  rw [← hΛa, ← hφT]
  refine ((hg' ⟨_, LinearMap.mem_range_self T _⟩).symm).trans ?_
  rw [← hG, Lp.toDual_apply]
  refine integral_congr_ae ?_
  filter_upwards [hTae h] with t ht
  rw [ht, hg]
  simp only [Complex.conj_conj, mul_comm]

/-- **The dual of `H^p` is a quotient of `L^r`**, `1 ≤ p < ∞`, `1 / p + 1 / r = 1`: the norm of `f`
in
`(H^p)^*` is the infimum of the norms of the `g ∈ L^r(𝕋)` with `P g = f`, and it is attained. -/
theorem exists_rieszProj_eq_of_hardyDualNorm (hp : p ≠ ∞) [p.HolderConjugate r]
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hfin : hardyDualNorm p f < ∞) :
    ∃ g : UnitAddCircle → ℂ, MemLp g r haarAddCircle ∧ EqOn (rieszProj g) f (ball 0 1) ∧
      eLpNorm g r haarAddCircle = hardyDualNorm p f := by
  have hr : 1 ≤ r := (ENNReal.HolderConjugate.symm : r.HolderConjugate p).one_le
  obtain ⟨g, _, hgn, hrep⟩ := exists_pairing_representation (r := r) hp hfin
  have hgL : MemLp g r haarAddCircle := by
    rw [memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hr).ne']
    exact hgn.trans_lt hfin
  have hgi : Integrable g haarAddCircle := hgL.integrable hr
  have hco : ∀ n : ℕ, AddCircle.fourierCoeff g n = taylorCoeff f n := by
    intro n
    have h1 := (hrep (Polynomial.X ^ n)).trans
      (sum_coeff_mul_conj_fourierCoeff hgi (Polynomial.X ^ n)).symm
    rw [Polynomial.support_X_pow n, Finset.sum_singleton, Finset.sum_singleton,
      Polynomial.coeff_X_pow_self, one_mul, one_mul] at h1
    exact ((starRingEnd ℂ).injective h1).symm
  have hEq : EqOn (rieszProj g) f (ball 0 1) := fun z hz ↦ by
    simp only [rieszProj, hco]
    exact (hasSum_taylorCoeff hf hz).tsum_eq
  exact ⟨g, hgL, hEq, le_antisymm hgn (hardyDualNorm_le_eLpNorm hgL hEq)⟩

/-- **The dual of `A²_α` is `D_α`**, isometrically, for the pairing of `L²(𝕋)`. -/
theorem iSup_pairing_bergman_eq {α : ℝ} (hα : 1 ≤ α) (f : ℂ → ℂ) :
    ⨆ (h : Polynomial ℂ) (_ : bergmanNorm 2 α (fun z ↦ h.eval z) ≤ 1),
      ‖∑ n ∈ h.support, h.coeff n * starRingEnd ℂ (taylorCoeff f n)‖ₑ = dirichletNorm α f := by
  have hα0 : 0 < α := zero_lt_one.trans_le hα
  have hbn : ∀ h : Polynomial ℂ, bergmanNorm 2 α (fun z ↦ h.eval z) =
      coeffNorm α (fun z ↦ h.eval z) := fun h ↦
    (coeffNorm_eq_bergmanNorm hα h.differentiable.differentiableOn).symm
  refine le_antisymm (iSup₂_le fun h hh ↦ ?_) ?_
  · rw [hbn] at hh
    exact (enorm_pairing_le hα0 f h).trans (mul_le_of_le_one_left' hh)
  rw [dirichletNorm, one_div, ENNReal.rpow_inv_le_iff two_pos, ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun m ↦ ?_
  rw [← ENNReal.rpow_inv_le_iff two_pos]
  have hc := binomCoeff_pos hα0
  set S := ∑ n ∈ Finset.range m, ‖taylorCoeff f n‖ ^ 2 * binomCoeff α n with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun n _ ↦ mul_nonneg (sq_nonneg _) (hc n).le
  have hsum : ∑ n ∈ Finset.range m, ENNReal.ofReal (‖taylorCoeff f n‖ ^ 2 * binomCoeff α n) =
      ENNReal.ofReal S :=
    (ENNReal.ofReal_sum_of_nonneg fun n _ ↦ mul_nonneg (sq_nonneg _) (hc n).le).symm
  rw [hsum, ENNReal.ofReal_rpow_of_nonneg hS0 (by norm_num), ← one_div, ← Real.sqrt_eq_rpow]
  rcases hS0.eq_or_lt with h0 | h0
  · rw [← h0, Real.sqrt_zero, ENNReal.ofReal_zero]
    exact zero_le
  have hsq : 0 < √S := Real.sqrt_pos.2 h0
  set b : ℕ → ℂ := fun n ↦ taylorCoeff f n * (binomCoeff α n / √S : ℝ) with hb
  set h : Polynomial ℂ := ∑ n ∈ Finset.range m, Polynomial.monomial n (b n) with hh
  have hco : ∀ n, h.coeff n = if n ∈ Finset.range m then b n else 0 := fun n ↦ by
    simp only [hh, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply]
    exact Finset.sum_ite_eq' (Finset.range m) n b
  have hsupp : h.support ⊆ Finset.range m := fun n hn ↦ by
    by_contra hnm
    exact Polynomial.mem_support_iff.1 hn (by rw [hco, ite_eq_right hnm])
  have hnorm : coeffNorm α (fun z ↦ h.eval z) ≤ 1 := by
    refine ENNReal.rpow_le_one ?_ (by norm_num)
    simp only [taylorCoeff_eval]
    rw [tsum_eq_sum (s := Finset.range m) fun n hn ↦ by
      rw [hco, ite_eq_right hn]; simp]
    rw [← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ div_nonneg (sq_nonneg _) (hc n).le,
      ENNReal.ofReal_le_one]
    have : ∀ n ∈ Finset.range m, ‖h.coeff n‖ ^ 2 / binomCoeff α n =
        ‖taylorCoeff f n‖ ^ 2 * binomCoeff α n / S := fun n hn ↦ by
      rw [hco, ite_eq_left hn, hb, norm_mul, Complex.norm_of_nonneg (div_nonneg (hc n).le hsq.le),
        mul_pow, div_pow, Real.sq_sqrt hS0]
      have := (hc n).ne'
      field_simp
    rw [Finset.sum_congr rfl this, ← Finset.sum_div, ← hS, div_self h0.ne']
  have hpair : ∑ n ∈ h.support, h.coeff n * starRingEnd ℂ (taylorCoeff f n) = (√S : ℂ) := by
    rw [Finset.sum_subset hsupp fun n _ hn ↦ by
      rw [Polynomial.notMem_support_iff.1 hn, zero_mul]]
    have : ∀ n ∈ Finset.range m, h.coeff n * starRingEnd ℂ (taylorCoeff f n) =
        ((‖taylorCoeff f n‖ ^ 2 * binomCoeff α n / √S : ℝ) : ℂ) := fun n hn ↦ by
      rw [hco, ite_eq_left hn, hb, mul_right_comm, Complex.mul_conj']
      push_cast
      ring
    rw [Finset.sum_congr rfl this, ← Complex.ofReal_sum, ← Finset.sum_div, ← hS,
      Real.div_sqrt]
  refine le_iSup₂_of_le h (by rwa [hbn]) (le_of_eq ?_)
  rw [hpair, ← ofReal_norm, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- The dual of (3): `‖f‖_{(H^p)^*} ≤ ‖f‖_{D_{2/p}}`, `1 ≤ p ≤ 2`. -/
theorem hardyDualNorm_le_dirichletNorm {p : ℝ} (hp : 1 ≤ p) (hp2 : p ≤ 2) (h : Conjecture1At p)
    (f : ℂ → ℂ) : hardyDualNorm (ENNReal.ofReal p) f ≤ dirichletNorm (2 / p) f := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hα : 1 ≤ 2 / p := by rwa [one_le_div hp0]
  refine iSup₂_le fun k hk ↦ ?_
  refine (enorm_pairing_le (zero_lt_one.trans_le hα) f k).trans (mul_le_of_le_one_left' ?_)
  exact (h _ k.differentiable.differentiableOn).trans hk

/-- (17) holds for `β = 2 (1 - 1 / q)`, `2 ≤ q < ∞`, with a constant. -/
theorem exists_hardyNorm_le_dirichletNorm {q : ℝ} (hq : 2 ≤ q) : ∃ C : ℝ≥0, ∀ f : ℂ → ℂ,
    DifferentiableOn ℂ f (ball 0 1) →
      hardyNorm (ENNReal.ofReal q) f ≤ C * dirichletNorm (2 * (1 - 1 / q)) f := by
  have hq1 : 1 < q := by linarith
  set p := Real.conjExponent q with hpdef
  have hqp : q.HolderConjugate p := Real.HolderConjugate.conjExponent hq1
  have : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) := hqp.symm.ennrealOfReal
  have hp0 : 0 < p := hqp.symm.pos
  have hα : 2 * (1 - 1 / q) = 2 / p := by
    rw [hpdef, Real.conjExponent]
    have : q - 1 ≠ 0 := by linarith
    have : q ≠ 0 := by linarith
    field_simp
  have hp2 : p ≤ 2 := by
    rw [hpdef, Real.conjExponent, div_le_iff₀ (by linarith)]
    linarith
  obtain ⟨C₀, hC₀⟩ := exists_coeffNorm_le
  obtain ⟨C₁, hC₁⟩ := exists_hardyNorm_rieszProj_le_mul hq1
  refine ⟨C₁ * C₀ + 1, fun f hf ↦ ?_⟩
  rw [hα]
  set D := dirichletNorm (2 / p) f
  rcases eq_or_ne D ∞ with htop | htop
  · rw [htop, ENNReal.mul_top (by simp)]
    exact le_top
  have hdual : hardyDualNorm (ENNReal.ofReal p) f ≤ C₀ * D := by
    refine iSup₂_le fun k hk ↦ ?_
    refine (enorm_pairing_le (div_pos two_pos hp0) f k).trans (mul_le_mul' ?_ le_rfl)
    exact (hC₀ p hp0 hp2 _ k.differentiable.differentiableOn).trans (mul_le_of_le_one_right' hk)
  obtain ⟨g, hg, hgf, hgn⟩ := exists_rieszProj_eq_of_hardyDualNorm (r := ENNReal.ofReal q)
    ENNReal.ofReal_ne_top hf
    (hdual.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top htop.lt_top))
  rw [← hardyNorm_congr_ball hgf]
  refine (hC₁ g hg).trans ?_
  rw [hgn]
  refine (mul_le_mul' le_rfl hdual).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul' ?_ le_rfl
  push_cast
  exact le_self_add

/-- (17) is not contractive for `β = 2 (1 - 1 / q)` unless `q = 2`. -/
theorem not_forall_hardyNorm_le_dirichletNorm {q : ℝ} (hq : 2 < q) :
    ¬ ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) →
      hardyNorm (ENNReal.ofReal q) f ≤ dirichletNorm (2 * (1 - 1 / q)) f := by
  intro h
  have hq0 : 0 < q := by linarith
  have hβ : 0 < 2 * (1 - 1 / q) := by
    have : 1 / q < 1 := (div_lt_one hq0).2 (by linarith)
    linarith
  have h1 := half_le_of_forall_hardyNorm_le hq0 hβ h
  have h2 : 2 * (1 - 1 / q) < q / 2 := by
    have h3 : q / 2 - 2 * (1 - 1 / q) = (q - 2) ^ 2 / (2 * q) := by
      field_simp
      ring
    have h4 : 0 < (q - 2) ^ 2 / (2 * q) :=
      div_pos (pow_pos (by linarith) 2) (by linarith)
    linarith
  linarith

/-- Theorem 10 for `2 < q < 4`. -/
private lemma conjecture3At_of_lt_four (h1 : ∀ p : ℝ, 1 < p → p < 2 → Conjecture1At p)
    (h4 : ∀ r : ℝ, 2 < r → Conjecture4At (ENNReal.ofReal r)) {q : ℝ} (hq : 2 < q)
    (hq4 : q < 4) : Conjecture3At q := by
  intro f hf
  have hq0 : 0 < q := by linarith
  have h4q : 0 < 4 - q := by linarith
  set p : ℝ := 4 / q with hp
  set r : ℝ := 4 / (4 - q) with hr
  have hp1 : 1 < p := (one_lt_div hq0).2 hq4
  have hp2 : p < 2 := by rw [hp, div_lt_iff₀ hq0]; linarith
  have hr2 : 2 < r := by rw [hr, lt_div_iff₀ h4q]; linarith
  have hpr : p.HolderConjugate r := by
    refine Real.holderConjugate_iff.2 ⟨hp1, ?_⟩
    rw [hp, hr, inv_div, inv_div]
    ring
  have : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal r) := hpr.ennrealOfReal
  have hα : q / 2 = 2 / p := by
    rw [hp]
    field_simp
    ring
  have hexp : 4 * (1 - (ENNReal.ofReal r)⁻¹) = ENNReal.ofReal q := by
    have hr0 : 0 < r := by linarith
    rw [← ENNReal.ofReal_inv_of_pos hr0, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 (inv_nonneg.2 hr0.le), ← ENNReal.ofReal_ofNat 4,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    rw [hr, inv_div]
    ring
  rw [hα]
  rcases eq_or_ne (dirichletNorm (2 / p) f) ∞ with htop | htop
  · rw [htop]
    exact le_top
  have hdual := hardyDualNorm_le_dirichletNorm hp1.le hp2.le (h1 p hp1 hp2) f
  obtain ⟨g, hg, hgf, hgn⟩ := exists_rieszProj_eq_of_hardyDualNorm (r := ENNReal.ofReal r)
    ENNReal.ofReal_ne_top hf (hdual.trans_lt htop.lt_top)
  have h := h4 r hr2 g hg
  rw [hexp, hardyNorm_congr_ball hgf, hgn] at h
  exact h.trans hdual

/-- **Theorem 10.** Conjecture 1 for `1 < p < 2` and Conjecture 4 for `2 < r < ∞` imply Conjecture 3
for `2 < q < ∞`. -/
theorem theorem10 (h1 : ∀ p : ℝ, 1 < p → p < 2 → Conjecture1At p)
    (h4 : ∀ r : ℝ, 2 < r → Conjecture4At (ENNReal.ofReal r)) {q : ℝ} (hq : 2 < q) :
    Conjecture3At q := by
  rcases lt_or_ge q 4 with hq4 | hq4
  · exact conjecture3At_of_lt_four h1 h4 hq hq4
  intro f hf
  set k : ℕ := ⌊q / 2⌋₊
  have hk2 : 2 ≤ k := Nat.le_floor (by push_cast; linarith)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hkle : (k : ℝ) ≤ q / 2 := Nat.floor_le (by linarith)
  have hklt : q / 2 < k + 1 := Nat.lt_floor_add_one _
  set q' : ℝ := q / k with hq'
  have hq'2 : 2 ≤ q' := by rw [hq', le_div_iff₀ hk0]; linarith
  have hq'4 : q' < 4 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    rw [hq', div_lt_iff₀ hk0]
    linarith
  have hbase : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) →
      hardyNorm (ENNReal.ofReal q') g ≤ dirichletNorm (q' / 2) g := by
    rcases hq'2.eq_or_lt with h2 | h2
    · intro g hg
      rw [← h2, ENNReal.ofReal_ofNat, div_self two_ne_zero]
      exact (hardyNorm_two_eq_dirichletNorm hg).le
    · exact conjecture3At_of_lt_four h1 h4 h2 hq'4
  have h := lemma7 (q := q') (β := q' / 2) (by linarith) (by linarith) hbase (k := k)
    (by omega) hf
  have e1 : (k : ℝ) * q' = q := by rw [hq']; field_simp
  have e2 : (k : ℝ) * (q' / 2) = q / 2 := by rw [← mul_div_assoc, e1]
  rwa [e1, e2] at h

end ContractiveHardy
