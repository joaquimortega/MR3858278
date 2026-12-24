/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ContractiveHardy.Hardy.Basic
public import AnalysisToolkit.Disc.PseudoHyperbolic
import AnalysisToolkit.Disc.Area
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Möbius invariance

The measure `mobiusMeasure` and the space `H²` for the involutions `φ_a(z) = (a - z) / (1 - ā z)` of
the disc: the operator `h ↦ (h ∘ φ_a) √(1 - |a|²) / (1 - ā z)` is an isometry of `H²`, and it
composes `|h(z)|² (1 - |z|²)` with `φ_a`.

## Implementation notes

The isometry is proved first for polynomials: by the Poisson formula, the powers of an inner
function `φ` with `φ(a) = 0` are orthonormal for the harmonic measure at `a`, and both the powers of
`φ_a` for `a` and those of `z` for `0` are of this kind.
-/

open MeasureTheory Metric Set Filter Topology AddCircle
open scoped ENNReal NNReal Real
open TauCeti (one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one)

public section

namespace ContractiveHardy

variable {f : ℂ → ℂ}

/-- `mobiusMeasure` is the hyperbolic area divided by `π`. -/
private lemma mobiusMeasure_eq_smul :
    mobiusMeasure = ENNReal.ofReal π⁻¹ • AnalysisToolkit.hyperbolicArea := by
  rw [mobiusMeasure, AnalysisToolkit.hyperbolicArea, ← withDensity_smul' _ _
    ENNReal.ofReal_ne_top]
  congr 1
  funext z
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [inv_pow, one_div, div_eq_inv_mul]

/-- **Möbius invariance** of `mobiusMeasure`, for the involution `z ↦ (a - z) / (1 - ā z)`. -/
theorem lintegral_mobiusMeasure_comp {a : ℂ} (ha : ‖a‖ < 1) (F : ℂ → ℝ≥0∞) :
    ∫⁻ z, F ((a - z) / (1 - starRingEnd ℂ a * z)) ∂mobiusMeasure = ∫⁻ z, F z ∂mobiusMeasure := by
  rw [mobiusMeasure_eq_smul, lintegral_smul_measure, lintegral_smul_measure]
  congr 1
  exact AnalysisToolkit.lintegral_hyperbolicArea_comp_discInvolution ha F

/-- **Möbius invariance** of `mobiusMeasure`, for sets. -/
theorem mobiusMeasure_preimage_discInvolution {a : ℂ} (ha : ‖a‖ < 1) {S : Set ℂ}
    (hS : MeasurableSet S) :
    mobiusMeasure (ball 0 1 ∩ AnalysisToolkit.discInvolution a ⁻¹' S) = mobiusMeasure S := by
  have h : ball 0 1 ∩ AnalysisToolkit.discInvolution a ⁻¹' S
      =ᵐ[AnalysisToolkit.hyperbolicArea] AnalysisToolkit.discInvolution a ⁻¹' S := by
    filter_upwards [AnalysisToolkit.ae_mem_ball_hyperbolicArea] with z hz
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hz, h⟩⟩
  simp only [mobiusMeasure_eq_smul, smul_apply]
  rw [measure_congr h, (AnalysisToolkit.measurePreserving_discInvolution ha).measure_preimage
    hS.nullMeasurableSet]

/-- The weight `√(1 - |a|²) / (1 - ā z)`. -/
private noncomputable def moebiusWeight (a z : ℂ) : ℂ := √(1 - ‖a‖ ^ 2) / (1 - starRingEnd ℂ a * z)

/-- The square of the modulus of the weight is the Poisson kernel of `a` on the unit circle. -/
private lemma norm_sq_moebiusWeight {a : ℂ} (ha : ‖a‖ < 1) (z : ℂ) :
    ‖moebiusWeight a z‖ ^ 2 = (1 - ‖a‖ ^ 2) / ‖1 - starRingEnd ℂ a * z‖ ^ 2 := by
  have h : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  rw [moebiusWeight, norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg
    (Real.sqrt_nonneg _), Real.sq_sqrt h]

/-- The operator `h ↦ (h ∘ φ_a) √(1 - |a|²) / (1 - ā z)`. -/
noncomputable def moebiusOp (a : ℂ) (h : ℂ → ℂ) (z : ℂ) : ℂ :=
  h (AnalysisToolkit.discInvolution a z) * moebiusWeight a z

/-- The operator composes `|h(z)|² (1 - |z|²)` with `φ_a`. -/
theorem norm_sq_mul_moebiusOp {a z : ℂ} (ha : ‖a‖ < 1) (hz : z ∈ ball (0 : ℂ) 1)
    (h : ℂ → ℂ) : ‖moebiusOp a h z‖ ^ 2 * (1 - ‖z‖ ^ 2) =
      ‖h (AnalysisToolkit.discInvolution a z)‖ ^ 2 *
        (1 - ‖AnalysisToolkit.discInvolution a z‖ ^ 2) := by
  rw [moebiusOp, norm_mul, mul_pow, norm_sq_moebiusWeight ha,
    AnalysisToolkit.one_sub_norm_sq_discInvolution
      (one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (mem_ball_zero_iff.1 hz).le ha)]
  ring

/-- The involutions are analytic on the closed disc. -/
private lemma analyticOnNhd_discInvolution {a : ℂ} (ha : ‖a‖ < 1) :
    AnalyticOnNhd ℂ (AnalysisToolkit.discInvolution a) (closedBall 0 1) := fun _ hz ↦
  (analyticAt_const.sub analyticAt_id).div
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))
    (one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (mem_closedBall_zero_iff.1 hz) ha)

/-- The weights are analytic on the closed disc. -/
private lemma analyticOnNhd_moebiusWeight {a : ℂ} (ha : ‖a‖ < 1) :
    AnalyticOnNhd ℂ (moebiusWeight a) (closedBall 0 1) := fun _ hz ↦
  analyticAt_const.div (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))
    (one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (mem_closedBall_zero_iff.1 hz) ha)

/-- The operator maps analytic functions to analytic functions. -/
private lemma differentiableOn_moebiusOp {a : ℂ} (ha : ‖a‖ < 1) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) : DifferentiableOn ℂ (moebiusOp a h) (ball 0 1) :=
  (hh.comp (AnalysisToolkit.differentiableOn_discInvolution ha)
    (AnalysisToolkit.mapsTo_discInvolution ha)).mul
    ((analyticOnNhd_moebiusWeight ha).differentiableOn.mono ball_subset_closedBall)

/-- The **Poisson formula** for functions that are analytic near the closed disc. -/
private lemma integral_poisson {a : ℂ} (ha : ‖a‖ < 1) {h : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (closedBall 0 1)) :
    ∫ t : UnitAddCircle, h (toCircle t) * (‖moebiusWeight a (toCircle t)‖ ^ 2 : ℝ)
      ∂haarAddCircle = h a := by
  have hd : DiffContOnCl ℂ h (ball 0 1) := hh.differentiableOn.diffContOnCl_ball subset_rfl
  rw [← hd.circleAverage_poissonKernel_smul (mem_ball_zero_iff.2 ha),
    circleAverage_eq_integral_toCircle]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  have hz : ‖(toCircle t : ℂ)‖ = 1 := Circle.norm_coe _
  simp only [Complex.ofReal_one, one_mul, Pi.smul_apply', poissonKernel_def, sub_zero, hz,
    one_pow, norm_sq_moebiusWeight ha, Complex.real_smul]
  rw [Complex.norm_one_sub_conj_mul_comm, Complex.norm_one_sub_conj_mul hz, norm_sub_rev, mul_comm]

/-- The powers `φ^m` are orthonormal for the Poisson measure, if `φ` is inner with
`φ(a) = 0`. -/
private lemma integral_poisson_pow {a : ℂ} (ha : ‖a‖ < 1) {φ : ℂ → ℂ}
    (hφ : AnalyticOnNhd ℂ φ (closedBall 0 1)) (h1 : ∀ z : ℂ, ‖z‖ = 1 → ‖φ z‖ = 1) (h0 : φ a = 0)
    (m n : ℕ) :
    ∫ t : UnitAddCircle, φ (toCircle t) ^ m * starRingEnd ℂ (φ (toCircle t)) ^ n *
      (‖moebiusWeight a (toCircle t)‖ ^ 2 : ℝ) ∂haarAddCircle = if m = n then 1 else 0 := by
  have key : ∀ m n : ℕ, n ≤ m → ∫ t : UnitAddCircle, φ (toCircle t) ^ m *
      starRingEnd ℂ (φ (toCircle t)) ^ n * (‖moebiusWeight a (toCircle t)‖ ^ 2 : ℝ)
        ∂haarAddCircle = if m = n then 1 else 0 := fun m n hnm ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hnm
    have h : ∀ t : UnitAddCircle,
        φ (toCircle t) ^ (k + n) * starRingEnd ℂ (φ (toCircle t)) ^ n =
          φ (toCircle t) ^ k := fun t ↦ by
      rw [pow_add, mul_assoc, ← mul_pow, Complex.mul_conj', h1 _ (Circle.norm_coe _)]
      simp
    simp_rw [h]
    rw [integral_poisson ha (h := fun z ↦ φ z ^ k) (hφ.pow k), h0, zero_pow_eq]
    simp
  obtain hnm | hmn := le_total n m
  · exact key m n hnm
  · have h := congrArg (starRingEnd ℂ) (key n m hmn)
    rw [← integral_conj, apply_ite (starRingEnd ℂ), map_one, map_zero] at h
    simp only [eq_comm (a := m)]
    rw [← h]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [map_mul, map_pow, Complex.conj_conj, Complex.conj_ofReal]
    ring

/-- The `L²` norm of `q ∘ φ` for the Poisson measure at `a` does not depend on the inner function
`φ` with `φ(a) = 0`. -/
private lemma integral_poisson_polynomial {a : ℂ} (ha : ‖a‖ < 1) {φ : ℂ → ℂ}
    (hφ : AnalyticOnNhd ℂ φ (closedBall 0 1)) (h1 : ∀ z : ℂ, ‖z‖ = 1 → ‖φ z‖ = 1) (h0 : φ a = 0)
    (q : Polynomial ℂ) :
    ∫ t : UnitAddCircle, ‖q.eval (φ (toCircle t)) * moebiusWeight a (toCircle t)‖ ^ 2
      ∂haarAddCircle = ∑ m ∈ Finset.range (q.natDegree + 1), ‖q.coeff m‖ ^ 2 := by
  have hc1 := continuous_comp_toCircle hφ.continuousOn
  have hc2 := continuous_comp_toCircle (analyticOnNhd_moebiusWeight ha).continuousOn
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  set s := Finset.range (q.natDegree + 1)
  have hexp : ∀ t : UnitAddCircle,
      ((‖q.eval (φ (toCircle t)) * moebiusWeight a (toCircle t)‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ s, ∑ n ∈ s, (q.coeff m * starRingEnd ℂ (q.coeff n)) *
          (φ (toCircle t) ^ m * starRingEnd ℂ (φ (toCircle t)) ^ n *
            (‖moebiusWeight a (toCircle t)‖ ^ 2 : ℝ)) := fun t ↦ by
    rw [norm_mul, mul_pow, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj',
      Polynomial.eval_eq_sum_range, map_sum, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_mul, map_pow]
    ring
  have hint : ∀ m n : ℕ, Integrable (fun t : UnitAddCircle ↦
      (q.coeff m * starRingEnd ℂ (q.coeff n)) *
        (φ (toCircle t) ^ m * starRingEnd ℂ (φ (toCircle t)) ^ n *
          (‖moebiusWeight a (toCircle t)‖ ^ 2 : ℝ))) haarAddCircle := fun m n ↦
    Continuous.integrable_of_compactSpace (continuous_const.mul (((hc1.pow m).mul
      ((Complex.continuous_conj.comp hc1).pow n)).mul
        (Complex.continuous_ofReal.comp (hc2.norm.pow 2))))
  simp_rw [hexp]
  rw [integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun n _ ↦ hint m n,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [integral_finsetSum _ fun n _ ↦ hint m n]
  simp_rw [integral_const_mul, integral_poisson_pow ha hφ h1 h0]
  rw [Finset.sum_eq_single m (fun n _ hn ↦ by simp [Ne.symm hn]) (fun h ↦ absurd hm h),
    ite_eq_left rfl, mul_one, Complex.mul_conj', Complex.ofReal_pow]

/-- The operator preserves the `H²` norm of polynomials. -/
private lemma hardyNorm_moebiusOp_polynomial {a : ℂ} (ha : ‖a‖ < 1) (q : Polynomial ℂ) :
    hardyNorm 2 (moebiusOp a fun z ↦ q.eval z) = hardyNorm 2 (fun z ↦ q.eval z) := by
  have hq : AnalyticOnNhd ℂ (fun z ↦ q.eval z) univ := AnalyticOnNhd.eval_polynomial q
  have hT : AnalyticOnNhd ℂ (moebiusOp a fun z ↦ q.eval z) (closedBall 0 1) :=
    (hq.comp (analyticOnNhd_discInvolution ha) (mapsTo_univ _ _)).mul
      (analyticOnNhd_moebiusWeight ha)
  rw [hardyNorm_eq_eLpNorm_of_analyticOnNhd hT two_ne_zero,
    hardyNorm_eq_eLpNorm_of_analyticOnNhd (hq.mono (subset_univ _)) two_ne_zero]
  have hL2 : ∀ u : UnitAddCircle → ℂ, Continuous u → MemLp u 2 haarAddCircle := fun u hu ↦
    hu.memLp_of_hasCompactSupport (.of_compactSpace _)
  rw [(hL2 _ (continuous_comp_toCircle hT.continuousOn)).eLpNorm_two_eq_ofReal_sqrt_integral,
    (hL2 _ (continuous_comp_toCircle
      q.continuous.continuousOn)).eLpNorm_two_eq_ofReal_sqrt_integral]
  congr 2
  have hinner : ∀ z : ℂ, ‖z‖ = 1 → ‖AnalysisToolkit.discInvolution a z‖ = 1 := fun z hz ↦ by
    have h := AnalysisToolkit.one_sub_norm_sq_discInvolution
      (one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz.le ha)
    rw [hz, one_pow, sub_self, mul_zero, zero_div, sub_eq_zero] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h.symm
  have h1 := integral_poisson_polynomial ha (analyticOnNhd_discInvolution ha) hinner
    (AnalysisToolkit.discInvolution_self a) q
  have h2 := integral_poisson_polynomial (a := 0) (φ := id) (by simp) analyticOnNhd_id
    (fun _ h ↦ h) rfl q
  have hw : ∀ z, moebiusWeight 0 z = 1 := fun z ↦ by simp [moebiusWeight]
  simp only [hw, mul_one, id] at h2
  exact h1.trans h2.symm

/-- A crude bound of the operator on a circle, from the point evaluations of `H²`. -/
private lemma eLpNorm_moebiusOp_circle_le {a : ℂ} (ha : ‖a‖ < 1) {g : ℂ → ℂ} (hg : MemHardy 2 g)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    eLpNorm (fun t : UnitAddCircle ↦ moebiusOp a g (r * toCircle t)) 2 haarAddCircle ≤
      ENNReal.ofReal (√(1 - r ^ 2))⁻¹ * hardyNorm 2 g := by
  have hr' := Ioo_subset_Ico_self hr
  have hr2 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hpt : ∀ t : UnitAddCircle, ‖moebiusOp a g (r * toCircle t)‖ ≤
      (√(1 - r ^ 2))⁻¹ * (hardyNorm 2 g).toReal := fun t ↦ by
    have hmem := mul_toCircle_mem_ball hr' t
    have h2 := norm_sq_mul_le hg (AnalysisToolkit.mapsTo_discInvolution ha hmem)
    rw [← norm_sq_mul_moebiusOp ha hmem, norm_mul_toCircle hr.1.le, ← Real.sq_sqrt hr2.le,
      ← mul_pow] at h2
    rw [inv_mul_eq_div, le_div_iff₀ (Real.sqrt_pos.2 hr2)]
    exact (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) ENNReal.toReal_nonneg).1 h2
  refine (eLpNorm_le_of_ae_bound (continuous_comp_mul_toCircle (differentiableOn_moebiusOp ha
    hg.differentiableOn).continuousOn hr').aestronglyMeasurable (.of_forall hpt)).trans_eq ?_
  rw [measure_univ, ENNReal.one_rpow, one_mul, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_toReal hg.hardyNorm_lt_top.ne]

/-- The operator does not increase the `H²` norm. -/
private lemma hardyNorm_moebiusOp_le {a : ℂ} (ha : ‖a‖ < 1) (hf : MemHardy 2 f) :
    hardyNorm 2 (moebiusOp a f) ≤ hardyNorm 2 f := by
  refine iSup₂_le fun r hr ↦ ?_
  set c := ENNReal.ofReal (√(1 - r ^ 2))⁻¹
  have hbound : ∀ N, eLpNorm (fun t : UnitAddCircle ↦ moebiusOp a f (r * toCircle t)) 2
      haarAddCircle ≤
        hardyNorm 2 f + c * hardyNorm 2 (fun z ↦ f z - (taylorPoly f N).eval z) := fun N ↦ by
    set q := taylorPoly f N
    have hsplit : (fun t : UnitAddCircle ↦ moebiusOp a f (r * toCircle t)) =
        (fun t : UnitAddCircle ↦ moebiusOp a (fun z ↦ q.eval z) (r * toCircle t)) +
          fun t : UnitAddCircle ↦ moebiusOp a (fun z ↦ f z - q.eval z) (r * toCircle t) := by
      funext t
      simp only [moebiusOp, Pi.add_apply]
      ring
    rw [hsplit]
    refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_
      (eLpNorm_moebiusOp_circle_le ha (memHardy_sub_taylorPoly hf N) hr))
    refine (eLpNorm_circle_le_hardyNorm 2 (moebiusOp a fun z ↦ q.eval z) hr).trans ?_
    rw [hardyNorm_moebiusOp_polynomial ha q]
    exact hardyNorm_taylorPoly_le hf.differentiableOn N
  have hlim := (ENNReal.Tendsto.const_mul (tendsto_hardyNorm_sub_taylorPoly hf)
    (Or.inr (ENNReal.ofReal_ne_top (r := (√(1 - r ^ 2))⁻¹)))).const_add (hardyNorm 2 f)
  rw [mul_zero, add_zero] at hlim
  exact ge_of_tendsto' hlim hbound

/-- The operator is an involution. -/
private lemma moebiusOp_moebiusOp {a z : ℂ} (ha : ‖a‖ < 1) (f : ℂ → ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
    moebiusOp a (moebiusOp a f) z = f z := by
  have hz1 := (mem_ball_zero_iff.1 hz).le
  have h1 := one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz1 ha
  have h2 := one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
    (mem_ball_zero_iff.1 (AnalysisToolkit.mapsTo_discInvolution ha hz)).le ha
  have hs : ((√(1 - ‖a‖ ^ 2) : ℂ)) ^ 2 = 1 - starRingEnd ℂ a * a := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by nlinarith [norm_nonneg a]), Complex.conj_mul']
    push_cast
    rfl
  have hprod : (1 - starRingEnd ℂ a * AnalysisToolkit.discInvolution a z) *
      (1 - starRingEnd ℂ a * z) = (√(1 - ‖a‖ ^ 2) : ℂ) ^ 2 := by
    rw [hs, AnalysisToolkit.discInvolution]
    field_simp
    ring
  have hw : moebiusWeight a (AnalysisToolkit.discInvolution a z) * moebiusWeight a z = 1 := by
    rw [moebiusWeight, moebiusWeight, div_mul_div_comm, ← sq, hprod]
    exact div_self (hprod ▸ mul_ne_zero h2 h1)
  rw [moebiusOp, moebiusOp, AnalysisToolkit.discInvolution_discInvolution ha hz1, mul_assoc, hw,
    mul_one]

/-- The operator is an isometry of `H²`. -/
theorem hardyNorm_moebiusOp {a : ℂ} (ha : ‖a‖ < 1) (hf : MemHardy 2 f) :
    MemHardy 2 (moebiusOp a f) ∧ hardyNorm 2 (moebiusOp a f) = hardyNorm 2 f := by
  have hle := hardyNorm_moebiusOp_le ha hf
  have hm : MemHardy 2 (moebiusOp a f) :=
    ⟨differentiableOn_moebiusOp ha hf.differentiableOn, hle.trans_lt hf.hardyNorm_lt_top⟩
  refine ⟨hm, le_antisymm hle ?_⟩
  have hinv : EqOn (moebiusOp a (moebiusOp a f)) f (ball 0 1) := fun _ hz ↦
    moebiusOp_moebiusOp ha f hz
  rw [← hardyNorm_congr hinv 2]
  exact hardyNorm_moebiusOp_le ha hm

/-- The isometry `h ↦ (h ∘ φ_a) √(1 - |a|²) / (1 - ā z)` of `H²`, which is an involution and
composes `|h(z)|² (1 - |z|²)` with `φ_a(z) = (a - z) / (1 - ā z)`. -/
theorem exists_moebius (hf : MemHardy 2 f) {a : ℂ} (ha : ‖a‖ < 1) :
    ∃ g : ℂ → ℂ, MemHardy 2 g ∧ hardyNorm 2 g = hardyNorm 2 f ∧
      ‖g 0‖ ^ 2 = ‖f a‖ ^ 2 * (1 - ‖a‖ ^ 2) ∧
      ∀ z ∈ ball (0 : ℂ) 1, f z = g ((a - z) / (1 - starRingEnd ℂ a * z)) *
        (√(1 - ‖a‖ ^ 2) / (1 - starRingEnd ℂ a * z)) := by
  obtain ⟨hm, hn⟩ := hardyNorm_moebiusOp ha hf
  refine ⟨moebiusOp a f, hm, hn, ?_, fun z hz ↦ (moebiusOp_moebiusOp ha f hz).symm⟩
  have h0 := norm_sq_mul_moebiusOp ha (mem_ball_self one_pos) f
  rwa [norm_zero, zero_pow two_ne_zero, sub_zero, mul_one,
    AnalysisToolkit.discInvolution_zero_right] at h0

end ContractiveHardy
