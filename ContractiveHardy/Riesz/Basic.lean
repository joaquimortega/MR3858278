/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ContractiveHardy.Hardy.Basic
public import ContractiveHardy.Riesz.Poisson
import AnalysisToolkit.CirclePolynomials.Riesz
import TauCeti.Analysis.Complex.Poisson.Basic
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# The Riesz projection

The analytic projection `P f(z) = ∑_{n ≥ 0} f̂(n) zⁿ` of an integrable function on the circle: its
coefficients, its Cauchy integral, the Poisson means of `f`, self-adjointness, the duality of
Lemma 8 and the theorem of M. Riesz.

## Implementation notes

* The Poisson integral of `f` is expressed through `P f` and `P (conj f)` by the Cauchy integral
  `P f(z) = ∫ (1 - z e(-s))⁻¹ f(s) ds`, since the Poisson kernel is `2 Re (1 - z e(-s))⁻¹ - 1`.
* `differentiableOn_rieszProj` and `taylorCoeff_rieszProj` would hold without `Integrable f`, since
  the Fourier coefficients of a function that is not integrable are `0` in Lean.
-/

open MeasureTheory Metric Set Filter Topology AddCircle AnalysisToolkit
open scoped ENNReal NNReal Real

public section

namespace ContractiveHardy

variable {f g : UnitAddCircle → ℂ} {r r' q q' : ℝ≥0∞}

/-- The conjugate of an integrable function is integrable. -/
theorem integrable_conj (hf : Integrable f haarAddCircle) :
    Integrable (fun t ↦ starRingEnd ℂ (f t)) haarAddCircle :=
  Complex.conjCLE.toContinuousLinearMap.integrable_comp hf

/-- The Fourier coefficients of `f` are bounded by the norm of `f` in `L¹(𝕋)`. -/
theorem norm_fourierCoeff_le (hf : Integrable f haarAddCircle) (n : ℤ) :
    ‖AddCircle.fourierCoeff f n‖ ≤ ∫ t, ‖f t‖ ∂haarAddCircle :=
  norm_integral_le_of_norm_le hf.norm <| Eventually.of_forall fun t ↦ by
    rw [norm_smul, TauCeti.norm_fourier_apply, one_mul]

/-- The series that defines the Riesz projection converges in the disc. -/
theorem hasSum_rieszProj (hf : Integrable f haarAddCircle) {z : ℂ} (hz : ‖z‖ < 1) :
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

/-- The Riesz projection is additive. -/
theorem rieszProj_add {f g : UnitAddCircle → ℂ} (hf : Integrable f haarAddCircle)
    (hg : Integrable g haarAddCircle) {z : ℂ} (hz : ‖z‖ < 1) :
    rieszProj (f + g) z = rieszProj f z + rieszProj g z := by
  refine (hasSum_rieszProj (hf.add hg) hz).unique
    (((hasSum_rieszProj hf hz).add (hasSum_rieszProj hg hz)).congr_fun fun n ↦ ?_)
  rw [fourierCoeff_add hf hg, Pi.add_apply, add_mul]

/-- The Riesz projection commutes with scalars. -/
theorem rieszProj_smul (c : ℂ) (f : UnitAddCircle → ℂ) (z : ℂ) :
    rieszProj (c • f) z = c * rieszProj f z := by
  rw [rieszProj, rieszProj, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [fourierCoeff_const_smul, smul_eq_mul, mul_assoc]

/-- The value of the Riesz projection at the origin. -/
theorem rieszProj_zero (f : UnitAddCircle → ℂ) : rieszProj f 0 = ∫ t, f t ∂haarAddCircle := by
  rw [rieszProj, tsum_eq_single 0 fun n hn ↦ by rw [zero_pow hn, mul_zero]]
  simp [AddCircle.fourierCoeff]

/-- The Riesz projection is the Cauchy integral. -/
theorem rieszProj_eq_integral (hf : Integrable f haarAddCircle) {z : ℂ} (hz : ‖z‖ < 1) :
    rieszProj f z = ∫ t, (1 - z * AddCircle.fourier (-1) t)⁻¹ * f t ∂haarAddCircle := by
  rw [← (TauCeti.hasSum_integral_inv_one_sub_mul_fourier hf hz (-1)).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [mul_neg_one, neg_neg, mul_comm]

/-- The integrand of the Cauchy integral is integrable. -/
theorem integrable_cauchy_mul (hf : Integrable f haarAddCircle) {z : ℂ} (hz : ‖z‖ < 1) :
    Integrable (fun t ↦ (1 - z * AddCircle.fourier (-1) t)⁻¹ * f t) haarAddCircle :=
  hf.continuous_mul_of_compactSpace (TauCeti.continuous_inv_one_sub_mul_fourier (T := 1) hz (-1))

/-- The Poisson integral of `f` is the sum of `P f` and of the conjugate of `P (conj f)`, without
the constant term that is counted twice. -/
theorem poissonInt_eq_rieszProj_add_conj (hf : Integrable f haarAddCircle) {z : ℂ}
    (hz : ‖z‖ < 1) : poissonInt f z = rieszProj f z +
      starRingEnd ℂ (rieszProj (fun t ↦ starRingEnd ℂ (f t)) z) - ∫ t, f t ∂haarAddCircle := by
  have h2 : Integrable (fun t ↦ starRingEnd ℂ ((1 - z * AddCircle.fourier (-1) t)⁻¹ *
      starRingEnd ℂ (f t))) haarAddCircle :=
    integrable_conj (integrable_cauchy_mul (integrable_conj hf) hz)
  have h1 := integrable_cauchy_mul hf hz
  rw [rieszProj_eq_integral hf hz, rieszProj_eq_integral (integrable_conj hf) hz, ← integral_conj,
    ← integral_add h1 h2, ← integral_sub (h1.fun_add h2) hf]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  have h := TauCeti.ofReal_poissonKernel_eq (Circle.norm_coe (toCircle t)) hz
  simp only [Complex.real_smul, h, AddCircle.fourier_neg, AddCircle.fourier_one, map_mul, map_inv₀,
    map_sub, map_one, Complex.conj_conj]
  ring

/-- The Poisson integral of a real function is `2 re (P v) - ∫ v`. -/
theorem poissonInt_eq {v : UnitAddCircle → ℝ} (hv : Integrable v haarAddCircle) {z : ℂ}
    (hz : ‖z‖ < 1) : poissonInt v z =
      2 * (rieszProj (fun t ↦ (v t : ℂ)) z).re - ∫ t, v t ∂haarAddCircle := by
  have h := poissonInt_eq_rieszProj_add_conj hv.ofReal hz
  simp only [poissonInt, RCLike.ofReal_eq_complex_ofReal, Complex.conj_ofReal, Complex.add_conj,
    Complex.real_smul, ← Complex.ofReal_mul, integral_complex_ofReal, ← Complex.ofReal_sub] at h
  exact Complex.ofReal_injective h

/-- The Poisson means of `f`: an analytic part, which is `P f`, and an antianalytic part without
constant term, with a norm that is at most that of `f`. -/
theorem exists_poisson_split (hr : 1 ≤ r) (hf : MemLp f r haarAddCircle) :
    ∃ k : ℂ → ℂ, DifferentiableOn ℂ k (ball 0 1) ∧ k 0 = 0 ∧ ∀ ρ ∈ Ioo (0 : ℝ) 1,
      eLpNorm (fun t : UnitAddCircle ↦ rieszProj f (ρ * toCircle t) +
        starRingEnd ℂ (k (ρ * toCircle t))) r haarAddCircle ≤ eLpNorm f r haarAddCircle := by
  have hfi := hf.integrable hr
  refine ⟨fun z ↦ rieszProj (fun t ↦ starRingEnd ℂ (f t)) z - starRingEnd ℂ
    (∫ t, f t ∂haarAddCircle), (differentiableOn_rieszProj (integrable_conj hfi)).sub_const _,
    by simp only [rieszProj_zero, integral_conj, sub_self], fun ρ hρ ↦ ?_⟩
  refine le_of_eq_of_le (congrArg (eLpNorm · r haarAddCircle) (funext fun t ↦ ?_))
    (eLpNorm_poissonInt_le hr hf (Ioo_subset_Ico_self hρ))
  rw [poissonInt_eq_rieszProj_add_conj hfi (mem_ball_zero_iff.1
    (mul_toCircle_mem_ball (Ioo_subset_Ico_self hρ) t)), map_sub, Complex.conj_conj, add_sub_assoc]

/-- The pairing of `g` with the values of `P f` on a circle of radius `ρ < 1`, as a series. -/
private theorem hasSum_integral_rieszProj_mul_conj (hf : Integrable f haarAddCircle)
    (hg : Integrable g haarAddCircle) {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ ρ ^ n * (AddCircle.fourierCoeff f n *
      starRingEnd ℂ (AddCircle.fourierCoeff g n)))
      (∫ t, rieszProj f (ρ * toCircle t) * starRingEnd ℂ (g t) ∂haarAddCircle) := by
  have key : HasSum (fun n : ℕ ↦ ∫ t : UnitAddCircle, AddCircle.fourierCoeff f n *
      (ρ * toCircle t) ^ n * starRingEnd ℂ (g t) ∂haarAddCircle)
      (∫ t, rieszProj f (ρ * toCircle t) * starRingEnd ℂ (g t) ∂haarAddCircle) := by
    refine hasSum_integral_of_dominated_convergence
      (fun n t ↦ (∫ t, ‖f t‖ ∂haarAddCircle) * ρ ^ n * ‖g t‖) (fun n ↦ ?_)
      (fun n ↦ ae_of_all _ fun t ↦ ?_) (ae_of_all _ fun t ↦ ?_) ?_ (ae_of_all _ fun t ↦ ?_)
    · exact (continuous_const.mul ((continuous_mul_toCircle ρ).pow n)).aestronglyMeasurable.mul
        (integrable_conj hg).aestronglyMeasurable
    · rw [norm_mul, norm_mul, norm_pow, norm_mul_toCircle hρ.1, RCLike.norm_conj]
      gcongr
      · exact pow_nonneg hρ.1 n
      · exact norm_fourierCoeff_le hf n
    · exact ((summable_geometric_of_lt_one hρ.1 hρ.2).mul_left _).mul_right _
    · simp_rw [tsum_mul_right]
      exact hg.norm.const_mul _
    · exact (hasSum_rieszProj hf (mem_ball_zero_iff.1 (mul_toCircle_mem_ball hρ t))).mul_right _
  refine key.congr_fun fun n ↦ ?_
  rw [AddCircle.fourierCoeff, AddCircle.fourierCoeff, ← integral_conj, ← integral_const_mul,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  simp only [smul_eq_mul, map_mul, AddCircle.fourier_neg, Complex.conj_conj,
    ← TauCeti.fourier_one_pow_apply, AddCircle.fourier_one]
  ring

/-- The Riesz projection is self-adjoint. -/
theorem integral_rieszProj_mul_conj (hf : Integrable f haarAddCircle)
    (hg : Integrable g haarAddCircle)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    ∫ t, rieszProj f (ρ * toCircle t) * starRingEnd ℂ (g t) ∂haarAddCircle =
      ∫ t, f t * starRingEnd ℂ (rieszProj g (ρ * toCircle t)) ∂haarAddCircle := by
  have h := Complex.hasSum_conj'.2
    (hasSum_integral_rieszProj_mul_conj hg hf (Ioo_subset_Ico_self hρ))
  rw [← integral_conj] at h
  simp only [map_mul, Complex.conj_conj, map_pow, Complex.conj_ofReal] at h
  simp only [mul_comm (f _)]
  refine (hasSum_integral_rieszProj_mul_conj hf hg (Ioo_subset_Ico_self hρ)).unique
    (h.congr_fun fun n ↦ ?_)
  ring

/-- Hölder's inequality for the pairing of `L²(𝕋)`. -/
theorem eNorm_integral_mul_conj_le [r.HolderConjugate r'] (u v : UnitAddCircle → ℂ) :
    ‖∫ t, u t * starRingEnd ℂ (v t) ∂haarAddCircle‖ₑ ≤
      eLpNorm u r haarAddCircle * eLpNorm v r' haarAddCircle := by
  have h : eLpNorm (fun t ↦ starRingEnd ℂ (v t)) r' haarAddCircle = eLpNorm v r' haarAddCircle :=
    eLpNorm_star
  rw [← h]
  exact TauCeti.enorm_integral_smul_le (a := u) (f := fun t ↦ starRingEnd ℂ (v t))

/-- One direction of the duality of Lemma 8. -/
private theorem rieszContractive_conj {r r' q q' : ℝ≥0∞} [r.HolderConjugate r']
    [q.HolderConjugate q'] (h : RieszContractive r q) : RieszContractive q' r' := by
  have : r'.HolderConjugate r := ENNReal.HolderConjugate.symm
  have : q'.HolderConjugate q := ENNReal.HolderConjugate.symm
  intro g hg
  have hgi := hg.integrable (ENNReal.HolderConjugate.one_le q' q)
  refine iSup₂_le fun ρ hρ ↦ ?_
  have hc {u : UnitAddCircle → ℂ} (hu : Integrable u haarAddCircle) :
      Continuous fun t : UnitAddCircle ↦ rieszProj u (ρ * toCircle t) :=
    continuous_comp_mul_toCircle (differentiableOn_rieszProj hu).continuousOn
      (Ioo_subset_Ico_self hρ)
  have hH : MemLp (fun t : UnitAddCircle ↦ rieszProj g (ρ * toCircle t)) r' haarAddCircle :=
    (hc hgi).memLp_of_hasCompactSupport (.of_compactSpace _)
  refine hH.eLpNorm_le_of_forall_enorm_integral_mul_le (q' := r) fun φ hφ ↦ ?_
  set ψ : UnitAddCircle → ℂ := fun t ↦ starRingEnd ℂ (φ t) with hψ
  have hψr : MemLp ψ r haarAddCircle := hφ.star
  have hψi := hψr.integrable (ENNReal.HolderConjugate.one_le r r')
  have e : ∫ t : UnitAddCircle, rieszProj g (ρ * toCircle t) * φ t ∂haarAddCircle =
      ∫ t, g t * starRingEnd ℂ (rieszProj ψ (ρ * toCircle t)) ∂haarAddCircle := by
    simpa only [hψ, Complex.conj_conj] using integral_rieszProj_mul_conj hgi hψi hρ
  rw [e]
  refine (eNorm_integral_mul_conj_le (r := q') (r' := q) g _).trans (mul_le_mul_right ?_ _)
  exact ((eLpNorm_circle_le_hardyNorm q _ hρ).trans (h _ hψr)).trans_eq eLpNorm_star

/-- **The duality of Lemma 8**: `P : L^r → H^q` is contractive if and only if `P : L^{q*} → H^{r*}`
is. -/
theorem rieszContractive_iff_conj [r.HolderConjugate r'] [q.HolderConjugate q'] :
    RieszContractive r q ↔ RieszContractive q' r' := by
  have : r'.HolderConjugate r := ENNReal.HolderConjugate.symm
  have : q'.HolderConjugate q := ENNReal.HolderConjugate.symm
  exact ⟨rieszContractive_conj, rieszContractive_conj⟩

/-- The Fourier coefficients of an absolutely convergent trigonometric series. -/
theorem hasSum_fourierCoeff_series {a : ℕ → ℂ} (ha : Summable fun n ↦ ‖a n‖) (c : ℕ → ℤ)
    (m : ℤ) : HasSum (fun n ↦ if c n = m then a n else 0)
      (AddCircle.fourierCoeff
        (fun t : UnitAddCircle ↦ ∑' n, a n * AddCircle.fourier (c n) t) m) := by
  have hn (n : ℕ) (t : UnitAddCircle) : ‖a n * AddCircle.fourier (c n) t‖ = ‖a n‖ := by
    rw [norm_mul, TauCeti.norm_fourier_apply, mul_one]
  have key : HasSum (fun n ↦ AddCircle.fourierCoeff
        (fun t : UnitAddCircle ↦ a n * AddCircle.fourier (c n) t) m)
      (AddCircle.fourierCoeff
        (fun t : UnitAddCircle ↦ ∑' n, a n * AddCircle.fourier (c n) t) m) := by
    refine hasSum_integral_of_dominated_convergence (fun n _ ↦ ‖a n‖) (fun n ↦ ?_)
      (fun n ↦ ae_of_all _ fun t ↦ ?_) (ae_of_all _ fun _ ↦ ha)
      (integrable_const _) (ae_of_all _ fun t ↦ ?_)
    · exact ((AddCircle.fourier (-m)).continuous.mul
        (continuous_const.mul (AddCircle.fourier (c n)).continuous)).aestronglyMeasurable
    · rw [norm_smul, hn, TauCeti.norm_fourier_apply, one_mul]
    · exact (Summable.of_norm (ha.congr fun n ↦ (hn n t).symm)).hasSum.mul_left _
  refine key.congr_fun fun n ↦ ?_
  rw [AddCircle.fourierCoeff_const_mul, AddCircle.fourierCoeff_fourier, Pi.single_apply]
  simp [eq_comm]

/-- The Fourier coefficients of an analytic function on a circle of radius `ρ < 1`, as sums with at
most one term. -/
private theorem hasSum_fourierCoeff_comp_mul_toCircle {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) (m : ℤ) :
    HasSum (fun n : ℕ ↦ if (n : ℤ) = m then taylorCoeff h n * ρ ^ n else 0)
      (AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ h (ρ * toCircle t)) m) := by
  have ha : Summable fun n : ℕ ↦ ‖taylorCoeff h n * (ρ : ℂ) ^ n‖ := by
    simpa using (hasSum_taylorCoeff hh (mul_toCircle_mem_ball hρ 0)).summable.norm
  convert hasSum_fourierCoeff_series ha (fun n ↦ (n : ℤ)) m using 3 with t
  rw [← (hasSum_taylorCoeff hh (mul_toCircle_mem_ball hρ t)).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [← TauCeti.fourier_one_pow_apply, AddCircle.fourier_one, mul_pow, mul_assoc]

/-- The Fourier coefficients with nonnegative index of an analytic function on a circle of radius
`ρ < 1`. -/
theorem fourierCoeff_comp_mul_toCircle {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {ρ : ℝ}
    (hρ : ρ ∈ Ico (0 : ℝ) 1) (n : ℕ) :
    AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ h (ρ * toCircle t)) n =
      taylorCoeff h n * ρ ^ n := by
  refine (hasSum_fourierCoeff_comp_mul_toCircle hh hρ n).unique ?_
  simp only [Nat.cast_inj]
  exact (hasSum_ite_eq n (taylorCoeff h n * (ρ : ℂ) ^ n)).congr_fun fun m ↦ by
    split_ifs with e <;> simp [e]

/-- The Fourier coefficients with negative index of an analytic function on a circle of radius
`ρ < 1` vanish. -/
theorem fourierCoeff_comp_mul_toCircle_of_neg {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) {m : ℤ} (hm : m < 0) :
    AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ h (ρ * toCircle t)) m = 0 :=
  (hasSum_fourierCoeff_comp_mul_toCircle hh hρ m).unique
    (hasSum_zero.congr_fun fun n ↦ ite_eq_right (by omega))

/-- The conjugate of an analytic function without constant term does not contribute to the Fourier
coefficients with nonnegative index. -/
private theorem fourierCoeff_add_conj {h k : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    (hk : DifferentiableOn ℂ k (ball 0 1)) (hk0 : k 0 = 0) {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1)
    (n : ℕ) :
    AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ h (ρ * toCircle t) +
      starRingEnd ℂ (k (ρ * toCircle t))) n = taylorCoeff h n * ρ ^ n := by
  have hi {u : ℂ → ℂ} (hu : DifferentiableOn ℂ u (ball 0 1)) :
      Integrable (fun t : UnitAddCircle ↦ u (ρ * toCircle t)) haarAddCircle :=
    (continuous_comp_mul_toCircle hu.continuousOn hρ).integrable_of_compactSpace
  have h0 : AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ k (ρ * toCircle t)) (-n) = 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h := fourierCoeff_comp_mul_toCircle hk hρ 0
      simpa [taylorCoeff, hk0] using h
    · exact fourierCoeff_comp_mul_toCircle_of_neg hk hρ (by omega)
  have h1 := TauCeti.fourierCoeff_star (fun t : UnitAddCircle ↦ k (ρ * toCircle t)) (n : ℤ)
  rw [h0, star_zero] at h1
  refine (congrFun (AddCircle.fourierCoeff_add (hi hh) (integrable_conj (hi hk))) n).trans ?_
  rw [Pi.add_apply, fourierCoeff_comp_mul_toCircle hh hρ]
  exact (congrArg _ h1).trans (add_zero _)

/-- The means of the partial sums of an absolutely convergent power series converge to the means
of its sum. -/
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
  have hr : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.2 hq.le
  refine ⟨C.toNNReal ^ (1 / q), fun g hg ↦ iSup₂_le fun ρ hρ ↦ ?_⟩
  have hρ' := Ioo_subset_Ico_self hρ
  have hd := differentiableOn_rieszProj (hg.integrable hr)
  obtain ⟨k, hk, hk0, hle⟩ := exists_poisson_split hr hg
  set F : ℂ → ℂ := fun z ↦ rieszProj g (ρ * z)
  set G : ℂ → ℂ := fun z ↦ F z + starRingEnd ℂ (k (ρ * z))
  have hFc : ContinuousOn F (closedBall 0 1) := continuousOn_dilate hd.continuousOn hρ'
  have hGc : ContinuousOn G (closedBall 0 1) :=
    hFc.add (Complex.continuous_conj.comp_continuousOn (continuousOn_dilate hk.continuousOn hρ'))
  have hs (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) :
      HasSum (fun n ↦ taylorCoeff (rieszProj g) n * ρ ^ n * z ^ n) (F z) := by
    simpa only [mul_pow, mul_assoc] using
      hasSum_taylorCoeff hd (mul_mem_ball_of_mem_closedBall hρ' hz)
  have hmain : Real.circleAverage (fun z ↦ ‖F z‖ ^ q) 0 1 ≤
      C * Real.circleAverage (fun z ↦ ‖G z‖ ^ q) 0 1 := by
    have ht := circleAverage_partialSum_tendsto
      (a := fun n ↦ taylorCoeff (rieszProj g) n * (ρ : ℂ) ^ n)
      (by simpa only [one_pow, mul_one] using (hs 1 (by simp)).summable.norm) hq0.le
    have e : Real.circleAverage (fun z ↦ ‖F z‖ ^ q) 0 1 = Real.circleAverage
        (fun z ↦ ‖∑' n, taylorCoeff (rieszProj g) n * (ρ : ℂ) ^ n * z ^ n‖ ^ q) 0 1 :=
      Real.circleAverage_congr_sphere fun z hz ↦ by
        rw [abs_one] at hz
        simp only [(hs z (sphere_subset_closedBall hz)).tsum_eq]
    rw [e]
    refine le_of_tendsto' ht fun N ↦ ?_
    simpa only [G, F, fourierCoeff_add_conj hd hk hk0 hρ'] using
      h N G (hGc.mono sphere_subset_closedBall)
  have hsph : sphere (0 : ℂ) |(1 : ℝ)| ⊆ closedBall 0 1 := by
    rw [abs_one]
    exact sphere_subset_closedBall
  have eF := eLpNorm_circle_eq (f := F) hq0 (r := 1) (hFc.mono hsph)
  have eG := eLpNorm_circle_eq (f := G) hq0 (r := 1) (hGc.mono hsph)
  simp only [Complex.ofReal_one, one_mul] at eF eG
  refine eF.trans_le (le_trans ?_ (mul_le_mul_right (hle ρ hρ) _))
  rw [show eLpNorm (fun t : UnitAddCircle ↦ rieszProj g (ρ * toCircle t) + starRingEnd ℂ
      (k (ρ * toCircle t))) (ENNReal.ofReal q) haarAddCircle = _ from eG,
    ENNReal.coe_rpow_of_nonneg _ (one_div_nonneg.2 hq0.le),
    ← ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hq0.le)]
  refine ENNReal.rpow_le_rpow ?_ (one_div_nonneg.2 hq0.le)
  change _ ≤ ENNReal.ofReal C * _
  rw [← ENNReal.ofReal_mul hC.le]
  exact ENNReal.ofReal_le_ofReal hmain

end ContractiveHardy
