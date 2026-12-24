/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ContractiveHardy.Riesz.Contractive
public import ContractiveHardy.Dirichlet
public import ContractiveHardy.Necessity
public import ContractiveHardy.WeakType.Main
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Function.Lp.Dual
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Duality and Theorem 10

The dual of `H^p` as a quotient of `L^r(𝕋)`, the dual of the weighted Bergman spaces `A²_α`, and
Theorem 10: Conjecture 1 and Conjecture 4 imply Conjecture 3.

## Implementation notes

* The functional of `exists_rieszProj_eq_of_hardyDualNorm` is first defined on the polynomials;
  Hahn–Banach and `(L^p)* = L^r` give the density.
* The two inequalities for the pairing in `A²_α` and `D_α` come from one Cauchy–Schwarz inequality.
* In the proof of Theorem 10 the paper writes "Conjecture 3 with `r`" for Conjecture 4 and
  "Corollary 1" for Conjecture 1.
-/

open MeasureTheory Metric Set Filter Topology AddCircle
open scoped ENNReal NNReal Real

public section

namespace ContractiveHardy

variable {f : ℂ → ℂ} {p r : ℝ≥0∞}

/-- The norm of a polynomial in `H^p` is its norm in `L^p(𝕋)`. -/
private lemma hardyNorm_eval (hp : p ≠ 0) (h : Polynomial ℂ) :
    hardyNorm p (fun z ↦ h.eval z) =
      eLpNorm (fun t : UnitAddCircle ↦ h.eval (toCircle t : ℂ)) p haarAddCircle :=
  hardyNorm_eq_eLpNorm (R := 2) one_lt_two h.differentiable.differentiableOn hp

/-- The pairing of a polynomial with the Fourier coefficients of `g` is an integral. -/
private lemma sum_coeff_mul_conj_fourierCoeff {g : UnitAddCircle → ℂ}
    (hg : Integrable g haarAddCircle) (h : Polynomial ℂ) :
    ∑ n ∈ h.support, h.coeff n * starRingEnd ℂ (AddCircle.fourierCoeff g n) =
      ∫ t : UnitAddCircle, h.eval (toCircle t : ℂ) * starRingEnd ℂ (g t) ∂haarAddCircle := by
  have hi (n : ℕ) : Integrable (fun t : UnitAddCircle ↦
      h.coeff n * ((toCircle t : ℂ) ^ n * starRingEnd ℂ (g t))) haarAddCircle :=
    ((integrable_conj hg).bdd_mul (c := 1) (continuous_toCircle_coe.pow n).aestronglyMeasurable
      (ae_of_all _ fun t ↦ by simp)).const_mul _
  have hc (n : ℕ) : starRingEnd ℂ (AddCircle.fourierCoeff g n) =
      ∫ t : UnitAddCircle, (toCircle t : ℂ) ^ n * starRingEnd ℂ (g t) ∂haarAddCircle := by
    rw [AddCircle.fourierCoeff, ← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp only [smul_eq_mul, map_mul, AddCircle.fourier_neg, Complex.conj_conj,
      ← TauCeti.fourier_one_pow_apply, AddCircle.fourier_one]
  simp only [hc, ← integral_const_mul]
  rw [← integral_finsetSum _ fun n _ ↦ hi n]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  simp only [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul, mul_assoc]

/-- Cauchy–Schwarz for the pairing, in `A²_α` and `D_α`. -/
private lemma eNorm_pairing_le {α : ℝ} (hα : 0 < α) (f : ℂ → ℂ) (h : Polynomial ℂ) :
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
  refine (eNorm_integral_mul_conj_le (r := p) (r' := r) _ g).trans ?_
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
  have hρ' := Ioo_subset_Ico_self hρ
  have hcont : Continuous fun t : UnitAddCircle ↦ f (ρ * toCircle t) :=
    continuous_comp_mul_toCircle hf.continuousOn hρ'
  have hSρ : S ρ = ∫ t : UnitAddCircle, h.eval (toCircle t : ℂ) *
      starRingEnd ℂ (f (ρ * toCircle t)) ∂haarAddCircle := by
    rw [← sum_coeff_mul_conj_fourierCoeff hcont.integrable_of_compactSpace]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [fourierCoeff_comp_mul_toCircle hf hρ']
  rw [hSρ]
  refine (eNorm_integral_mul_conj_le (r := p) (r' := r) _ _).trans ?_
  rw [← hardyNorm_eval hp]
  exact (mul_le_of_le_one_left' hh).trans (eLpNorm_circle_le_hardyNorm r f hρ)

/-- Hahn–Banach for a functional `Λ` that is dominated by the norm of the image under a linear map
`T`: it factors through a bounded functional on the target of `T`. -/
private lemma exists_strongDual_comp_eq {V E : Type*} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (T : V →ₗ[ℂ] E) (Λ : V →ₗ[ℂ] ℂ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ v, ‖Λ v‖ ≤ M * ‖T v‖) : ∃ φ : StrongDual ℂ E, ‖φ‖ ≤ M ∧ ∀ v, φ (T v) = Λ v := by
  have hker : LinearMap.ker T ≤ LinearMap.ker Λ := fun v hv ↦ by
    have := h v
    rw [LinearMap.mem_ker.1 hv, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.1 this
  set φ₀ : LinearMap.range T →ₗ[ℂ] ℂ :=
    (LinearMap.ker T).liftQ Λ hker ∘ₗ T.quotKerEquivRange.symm.toLinearMap with hφ₀
  have hφT (v : V) : φ₀ ⟨T v, LinearMap.mem_range_self T v⟩ = Λ v := by
    have : T.quotKerEquivRange.symm ⟨T v, LinearMap.mem_range_self T v⟩ =
        Submodule.Quotient.mk v := by
      rw [LinearEquiv.symm_apply_eq]
      exact Subtype.ext (T.quotKerEquivRange_apply_mk v).symm
    rw [hφ₀, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, this, Submodule.liftQ_apply]
  have hφb : ∀ x, ‖φ₀ x‖ ≤ M * ‖x‖ := by
    rintro ⟨x, v, rfl⟩
    rw [hφT]
    exact h v
  obtain ⟨φ, hφ, hn⟩ := exists_extension_norm_eq (LinearMap.range T) (φ₀.mkContinuous M hφb)
  exact ⟨φ, hn.trans_le (φ₀.mkContinuous_norm_le hM hφb), fun v ↦
    (hφ ⟨_, LinearMap.mem_range_self T v⟩).trans (hφT v)⟩

/-- The pairing of polynomials with `f`, as a linear functional. -/
private noncomputable def pairing (f : ℂ → ℂ) : Polynomial ℂ →ₗ[ℂ] ℂ :=
  Polynomial.lsum fun n ↦ LinearMap.toSpanSingleton ℂ ℂ (starRingEnd ℂ (taylorCoeff f n))

/-- The value of the functional `pairing f`. -/
private lemma pairing_apply (f : ℂ → ℂ) (h : Polynomial ℂ) :
    pairing f h = ∑ n ∈ h.support, h.coeff n * starRingEnd ℂ (taylorCoeff f n) := by
  rw [pairing, Polynomial.lsum_apply, Polynomial.sum_def]
  rfl

/-- The pairing of a polynomial with `f` is bounded by the norms in `H^p` and in `(H^p)^*`. -/
private lemma eNorm_pairing_le_hardyDualNorm (hp : p ≠ 0) (f : ℂ → ℂ) (h : Polynomial ℂ) :
    ‖pairing f h‖ₑ ≤
      hardyDualNorm p f * hardyNorm p (fun z ↦ h.eval z) := by
  have hd : DifferentiableOn ℂ (fun z ↦ h.eval z) (ball 0 1) := h.differentiable.differentiableOn
  rcases eq_or_ne (hardyNorm p fun z ↦ h.eval z) 0 with h0 | h0
  · have h3 : h = 0 := by
      ext n
      rw [← taylorCoeff_eval h n, Polynomial.coeff_zero]
      exact (forall_taylorCoeff_eq_zero_iff hd).2 ((hardyNorm_eq_zero_iff hd hp).1 h0) n
    simp [h3]
  have ht : hardyNorm p (fun z ↦ h.eval z) ≠ ∞ := (memHardy_of_analyticOnNhd
    (fun z _ ↦ h.differentiable.analyticAt z) p).hardyNorm_lt_top.ne
  set c : ℂ := ((hardyNorm p fun z ↦ h.eval z)⁻¹.toReal : ℂ) with hc
  have hcn : ‖c‖ₑ = (hardyNorm p fun z ↦ h.eval z)⁻¹ := by
    rw [hc, ← ofReal_norm, Complex.norm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 h0)]
  have h1 : ‖pairing f (c • h)‖ₑ ≤ hardyDualNorm p f := by
    rw [pairing_apply]
    refine le_iSup₂ (f := fun (h : Polynomial ℂ) (_ : hardyNorm p (fun z ↦ h.eval z) ≤ 1) ↦
      ‖∑ n ∈ h.support, h.coeff n * starRingEnd ℂ (taylorCoeff f n)‖ₑ) (c • h) ?_
    simp only [Polynomial.eval_smul, smul_eq_mul]
    rw [hardyNorm_const_mul, hcn, ENNReal.inv_mul_cancel h0 ht]
  rwa [map_smul, smul_eq_mul, eNorm_mul, hcn, mul_comm, ← div_eq_mul_inv,
    ENNReal.div_le_iff h0 ht] at h1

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
  obtain ⟨φ, hφn, hφ⟩ := exists_strongDual_comp_eq T (pairing f)
    (M := (hardyDualNorm p f).toReal) ENNReal.toReal_nonneg fun h ↦ by
      have h1 := eNorm_pairing_le_hardyDualNorm hp0 f h
      rw [hTn] at h1
      simpa using ENNReal.toReal_mono (ENNReal.mul_ne_top hfin.ne eNorm_ne_top) h1
  obtain ⟨G, hG⟩ := Lp.toDual_surjective (𝕜 := ℂ) (μ := haarAddCircle) (p := r) (q := p) hp φ
  have hGM : ‖G‖ₑ ≤ hardyDualNorm p f := by
    rw [← ofReal_norm, ← (Lp.toDual ℂ haarAddCircle r p).norm_map G, hG]
    exact (ENNReal.ofReal_le_ofReal hφn).trans ENNReal.ofReal_toReal_le
  set g : UnitAddCircle → ℂ := fun t ↦ starRingEnd ℂ (G t) with hg
  have hGm : AEStronglyMeasurable G haarAddCircle := Lp.aestronglyMeasurable G
  have hgm : AEStronglyMeasurable g haarAddCircle :=
    Complex.continuous_conj.comp_aestronglyMeasurable hGm
  refine ⟨g, hgm, ?_, fun h ↦ ?_⟩
  · refine le_of_eq_of_le ?_ hGM
    rw [Lp.eNorm_def]
    exact eLpNorm_congr_norm_ae hgm hGm (ae_of_all _ fun t ↦ RCLike.norm_conj _)
  rw [← pairing_apply, ← hφ, ← hG, Lp.toDual_apply]
  refine integral_congr_ae ?_
  filter_upwards [hTae h] with t ht
  rw [ht, hg]
  simp only [Complex.conj_conj, mul_comm]

/-- **The dual of `H^p` is a quotient of `L^r`**, `1 ≤ p < ∞`, `1 / p + 1 / r = 1`: the norm of `f`
in `(H^p)^*` is the infimum of the norms of the `g ∈ L^r(𝕋)` with `P g = f`, and it is attained. -/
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

/-- Equality in Cauchy–Schwarz: a polynomial with norm at most one for which the pairing with `f` is
the norm in `D_α` of the Taylor polynomial of `f` with `m` terms. -/
private lemma exists_eNorm_pairing_eq {α : ℝ} (hα : 0 < α) (f : ℂ → ℂ) (m : ℕ) :
    ∃ h : Polynomial ℂ, coeffNorm α (fun z ↦ h.eval z) ≤ 1 ∧
      ‖∑ n ∈ h.support, h.coeff n * starRingEnd ℂ (taylorCoeff f n)‖ₑ =
        (∑ n ∈ Finset.range m, ENNReal.ofReal (‖taylorCoeff f n‖ ^ 2 * binomCoeff α n)) ^
          (1 / 2 : ℝ) := by
  have hc := binomCoeff_pos hα
  set S := ∑ n ∈ Finset.range m, ‖taylorCoeff f n‖ ^ 2 * binomCoeff α n with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun n _ ↦ mul_nonneg (sq_nonneg _) (hc n).le
  have hsum : ∑ n ∈ Finset.range m, ENNReal.ofReal (‖taylorCoeff f n‖ ^ 2 * binomCoeff α n) =
      ENNReal.ofReal S :=
    (ENNReal.ofReal_sum_of_nonneg fun n _ ↦ mul_nonneg (sq_nonneg _) (hc n).le).symm
  rw [hsum, ENNReal.ofReal_rpow_of_nonneg hS0 (by norm_num), ← Real.sqrt_eq_rpow]
  rcases hS0.eq_or_lt with h0 | h0
  · exact ⟨0, by simp [coeffNorm, taylorCoeff], by simp [← h0]⟩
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
  exact ⟨h, hnorm, by rw [hpair, ← ofReal_norm, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]⟩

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
    exact (eNorm_pairing_le hα0 f h).trans (mul_le_of_le_one_left' hh)
  rw [dirichletNorm, one_div, ENNReal.rpow_inv_le_iff two_pos, ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun m ↦ ?_
  rw [← ENNReal.rpow_inv_le_iff two_pos]
  obtain ⟨h, hh, he⟩ := exists_eNorm_pairing_eq hα0 f m
  rw [← one_div, ← he]
  exact le_iSup₂_of_le h (by rwa [hbn]) le_rfl

/-- The dual of (3): `‖f‖_{(H^p)^*} ≤ ‖f‖_{D_{2/p}}`, `1 ≤ p ≤ 2`. -/
theorem hardyDualNorm_le_dirichletNorm {p : ℝ} (hp : 1 ≤ p) (hp2 : p ≤ 2) (h : Conjecture1At p)
    (f : ℂ → ℂ) : hardyDualNorm (ENNReal.ofReal p) f ≤ dirichletNorm (2 / p) f := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hα : 1 ≤ 2 / p := by rwa [one_le_div hp0]
  refine iSup₂_le fun k hk ↦ ?_
  refine (eNorm_pairing_le (zero_lt_one.trans_le hα) f k).trans (mul_le_of_le_one_left' ?_)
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
    refine (eNorm_pairing_le (div_pos two_pos hp0) f k).trans (mul_le_mul' ?_ le_rfl)
    exact (hC₀ p hp0 hp2 _ k.differentiable.differentiableOn).trans (mul_le_of_le_one_right' hk)
  obtain ⟨g, hg, hgf, hgn⟩ := exists_rieszProj_eq_of_hardyDualNorm (r := ENNReal.ofReal q)
    ENNReal.ofReal_ne_top hf
    (hdual.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top htop.lt_top))
  rw [← hardyNorm_congr hgf _]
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
  rw [hexp, hardyNorm_congr hgf _, hgn] at h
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
