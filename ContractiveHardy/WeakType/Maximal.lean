/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ContractiveHardy.Hardy.Factorization
import TauCeti.MeasureTheory.Integral.MaximalFunction.RadialKernel
import TauCeti.MeasureTheory.Integral.MaximalFunction.Doubling
import TauCeti.MeasureTheory.Integral.Marcinkiewicz.InfiniteEndpoint

/-!
# The radial maximal function and radial limits
-/

open MeasureTheory Metric Set Filter Topology AddCircle
open scoped ENNReal NNReal Real

open TauCeti

public section

namespace ContractiveHardy

variable {f : ℂ → ℂ} {p : ℝ}

/-- The Haar measure of the circle is doubling. -/
private lemma isDoubling_haar : IsDoubling (haarAddCircle : Measure UnitAddCircle) 2 := by
  have hv : (haarAddCircle : Measure UnitAddCircle) = volume := by
    rw [volume_eq_smul_haarAddCircle]
    simp
  refine isDoubling_iff.2 fun x r ↦ ?_
  rw [hv, ← measure_congr closedBall_ae_eq_ball, ← measure_congr closedBall_ae_eq_ball,
    volume_closedBall, volume_closedBall]
  rw [show ((2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  rcases le_total 1 (2 * r) with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (by norm_num)
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans (by linarith)

/-- The strong `L²` bound of the uncentred maximal function of the circle. -/
private lemma exists_lintegral_uncentered_le : ∃ C : ℝ≥0, ∀ v : UnitAddCircle → ℂ,
    AEMeasurable v haarAddCircle →
      ∫⁻ t, uncenteredMaximalFunction haarAddCircle v t ^ 2 ∂haarAddCircle ≤
        C * ∫⁻ t, ‖v t‖ₑ ^ 2 ∂haarAddCircle := by
  let K : ℝ≥0∞ := ENNReal.ofReal (2 * (1 / 2) ^ (1 - 2 : ℝ) / (2 - 1)) *
    (ENNReal.ofReal (1 / 2 : ℝ)⁻¹ * (2 : ℝ≥0) ^ 2)
  have hK : K ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top))
  refine ⟨K.toNNReal, fun v hv ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hK]
  simp only [← ENNReal.rpow_two]
  exact lintegral_rpow_le_of_mul_meas_lt_le_of_le_eLpNormEssSup (b := 1)
    (T := fun g ↦ uncenteredMaximalFunction haarAddCircle g) hv
    (measurable_uncenteredMaximalFunction _ _).aemeasurable (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun g h hg _ ↦ .of_forall fun x ↦ uncenteredMaximalFunction_add_le hg.eNorm x)
    (fun g _ s ↦ mul_meas_lt_uncenteredMaximalFunction_le isDoubling_haar g s)
    (fun g _ ↦ .of_forall fun x ↦ by simpa using uncenteredMaximalFunction_le_eLpNormEssSup _ g x)

private lemma norm_mul_toCircle {r : ℝ} (hr : 0 ≤ r) (t : UnitAddCircle) :
    ‖(r : ℂ) * toCircle t‖ = r := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr]

private lemma mul_toCircle_mem_ball {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) (t : UnitAddCircle) :
    (r : ℂ) * toCircle t ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul_toCircle hr.1]
  exact hr.2

private lemma continuous_circle (hf : DifferentiableOn ℂ f (ball 0 1)) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) : Continuous fun t : UnitAddCircle ↦ f (r * toCircle t) :=
  hf.continuousOn.comp_continuous (by fun_prop) (mul_toCircle_mem_ball hr)

/-- A supremum of the moduli on circles is measurable, being lower semicontinuous. -/
private lemma measurable_iSup_circle (hf : DifferentiableOn ℂ f (ball 0 1)) {S : Set ℝ}
    (hS : S ⊆ Ico 0 1) :
    Measurable fun t : UnitAddCircle ↦ ⨆ r ∈ S, ‖f (r * toCircle t)‖ₑ :=
  (lowerSemicontinuous_biSup fun _ hr ↦
    (continuous_circle hf (hS hr)).eNorm.lowerSemicontinuous).measurable

/-- The circle averages as integrals over `ℝ / ℤ`. -/
private lemma circleAverage_eq_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℂ → E) (ρ : ℝ) :
    Real.circleAverage F 0 ρ = ∫ s : UnitAddCircle, F (ρ * toCircle s) ∂haarAddCircle := by
  have hv : (haarAddCircle : Measure UnitAddCircle) = volume := by
    rw [volume_eq_smul_haarAddCircle]
    simp
  have h (x : ℝ) : (ρ : ℂ) * toCircle (x : UnitAddCircle) = circleMap 0 ρ (2 * π * x) := by
    rw [toCircle_apply_mk, Circle.coe_exp, circleMap_zero, div_one]
  rw [hv, ← AddCircle.intervalIntegral_preimage 1 0]
  simp only [h]
  rw [intervalIntegral.integral_comp_mul_left (fun θ ↦ F (circleMap 0 ρ θ)) Real.two_pi_pos.ne',
    Real.circleAverage_def]
  simp

/-- The Poisson kernel as a function of the distance on the circle. -/
private noncomputable def kernelProfile (a d : ℝ) : ℝ :=
  (1 - a ^ 2) / (1 - 2 * a * Real.cos (2 * π * min d (1 / 2)) + a ^ 2)

private lemma kernelProfile_den_pos {a : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) (θ : ℝ) :
    0 < 1 - 2 * a * Real.cos θ + a ^ 2 := by
  have h1 : 0 < (1 - a) ^ 2 := pow_pos (sub_pos.2 ha.2) 2
  nlinarith [mul_le_mul_of_nonneg_left (Real.cos_le_one θ) ha.1]

private lemma antitoneOn_kernelProfile {a : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) :
    AntitoneOn (fun d ↦ ENNReal.ofReal (kernelProfile a d)) (Ici 0) := by
  intro x hx y _ hxy
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left ?_ (kernelProfile_den_pos ha _) ?_)
  · nlinarith [ha.1, ha.2]
  have hx0 : 0 ≤ min x (1 / 2) := le_min hx (by norm_num)
  have hcos : Real.cos (2 * π * min y (1 / 2)) ≤ Real.cos (2 * π * min x (1 / 2)) := by
    refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ (by gcongr)
    nlinarith [min_le_right y (1 / 2), Real.pi_pos]
  nlinarith [mul_le_mul_of_nonneg_left hcos ha.1]

private lemma poissonKernel_eq_kernelProfile {r ρ : ℝ} (hr : 0 ≤ r) (hrρ : r < ρ)
    (s t : UnitAddCircle) :
    poissonKernel 0 (r * toCircle t) (ρ * toCircle s) = kernelProfile (r / ρ) (dist s t) := by
  induction s using QuotientAddGroup.induction_on with | _ x
  induction t using QuotientAddGroup.induction_on with | _ y
  have hρ : 0 < ρ := hr.trans_lt hrρ
  have hcos : Real.cos (2 * π * min (dist (x : UnitAddCircle) y) (1 / 2)) =
      Real.cos (2 * π * x - 2 * π * y) := by
    have h : ‖((x - y : ℝ) : UnitAddCircle)‖ ≤ 1 / 2 := by
      simpa using AddCircle.norm_le_half_period 1 one_ne_zero
        (x := ((x - y : ℝ) : UnitAddCircle))
    rw [dist_eq_norm, ← AddCircle.coe_sub, min_eq_left h, UnitAddCircle.norm_eq,
      ← abs_of_pos Real.two_pi_pos, ← abs_mul, Real.cos_abs, abs_of_pos Real.two_pi_pos,
      ← Real.cos_sub_int_mul_two_pi (2 * π * x - 2 * π * y) (round (x - y))]
    congr 1
    ring
  have hsq : ‖(ρ : ℂ) * toCircle (x : UnitAddCircle) - r * toCircle (y : UnitAddCircle)‖ ^ 2 =
      ρ ^ 2 - 2 * ρ * r * Real.cos (2 * π * x - 2 * π * y) + r ^ 2 := by
    simp only [toCircle_apply_mk, Circle.coe_exp, div_one]
    rw [Complex.sq_norm, Complex.normSq_apply, Real.cos_sub]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq (2 * π * x) +
      r ^ 2 * Real.sin_sq_add_cos_sq (2 * π * y)
  rw [poissonKernel_def]
  simp only [sub_zero]
  rw [hsq, norm_mul_toCircle hρ.le, norm_mul_toCircle hr, kernelProfile, hcos]
  field_simp

/-- The Poisson integral on a smaller circle is bounded by the maximal function. -/
private lemma enorm_le_uncentered (hf : DifferentiableOn ℂ f (ball 0 1)) {r ρ : ℝ} (hr : 0 ≤ r)
    (hrρ : r < ρ) (hρ : ρ < 1) (t : UnitAddCircle) :
    ‖f (r * toCircle t)‖ₑ ≤ uncenteredMaximalFunction haarAddCircle
      (fun s : UnitAddCircle ↦ f (ρ * toCircle s)) t := by
  have hρ0 : 0 < ρ := hr.trans_lt hrρ
  have ha : r / ρ ∈ Ico (0 : ℝ) 1 := ⟨by positivity, (div_lt_one hρ0).2 hrρ⟩
  have hw : (r : ℂ) * toCircle t ∈ ball (0 : ℂ) ρ := by
    rwa [mem_ball_zero_iff, norm_mul_toCircle hr]
  set u := fun s : UnitAddCircle ↦ f (ρ * toCircle s) with hu
  set k := fun s : UnitAddCircle ↦ kernelProfile (r / ρ) (dist s t) with hk
  have hk0 (s) : 0 ≤ k s :=
    div_nonneg (by nlinarith [ha.1, ha.2]) (kernelProfile_den_pos ha _).le
  have hkc : Continuous k := by
    refine continuous_const.div (by fun_prop) fun s ↦ (kernelProfile_den_pos ha _).ne'
  have hrep {g : ℂ → ℂ} (hg : DiffContOnCl ℂ g (ball 0 ρ)) :
      ∫ s, k s • g (ρ * toCircle s) ∂haarAddCircle = g (r * toCircle t) := by
    rw [← hg.circleAverage_poissonKernel_smul hw, circleAverage_eq_integral]
    exact integral_congr_ae <| .of_forall fun s ↦ by
      simp [hk, poissonKernel_eq_kernelProfile hr hrρ]
  have hf' : DiffContOnCl ℂ f (ball 0 ρ) :=
    DifferentiableOn.diffContOnCl_ball hf (closedBall_subset_ball hρ)
  have hone : ∫⁻ s, ENNReal.ofReal (k s) ∂haarAddCircle = 1 := by
    have h : ∫ s, k s ∂haarAddCircle = 1 := by
      have := hrep (g := fun _ ↦ 1) diffContOnCl_const
      simp only [Complex.real_smul, mul_one] at this
      exact_mod_cast this
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hkc.integrable_of_hasCompactSupport (.of_compactSpace _)) (.of_forall hk0), h,
      ENNReal.ofReal_one]
  have huc : Continuous u := continuous_circle hf ⟨hρ0.le, hρ⟩
  calc ‖f (r * toCircle t)‖ₑ = ‖∫ s, k s • u s ∂haarAddCircle‖ₑ := by rw [hu, hrep hf']
    _ ≤ ∫⁻ s, ENNReal.ofReal (k s) * ‖u s‖ₑ ∂haarAddCircle := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun s ↦ ?_)
      rw [eNorm_smul, Real.eNorm_of_nonneg (hk0 s)]
    _ ≤ 1 * maximalFunction haarAddCircle u t := by
      rw [← hone]
      exact lintegral_mul_le_lintegral_mul_maximalFunction (antitoneOn_kernelProfile ha)
        huc.aemeasurable.eNorm t
    _ ≤ _ := by
      rw [one_mul]
      exact maximalFunction_le_uncenteredMaximalFunction _ _ _

/-- **The maximal theorem of Hardy and Littlewood** for the radial maximal function on `H²`. -/
theorem exists_lintegral_radial_max_le : ∃ C : ℝ≥0, ∀ f : ℂ → ℂ, MemHardy 2 f →
    ∫⁻ t : UnitAddCircle, (⨆ r ∈ Ico (0 : ℝ) 1, ‖f (r * toCircle t)‖ₑ) ^ 2 ∂haarAddCircle ≤
      C * hardyNorm 2 f ^ 2 := by
  obtain ⟨C, hC⟩ := exists_lintegral_uncentered_le
  refine ⟨C, fun f hf ↦ ?_⟩
  have hd := hf.differentiableOn
  let ρ (n : ℕ) : ℝ := 1 - 1 / (n + 2)
  have hρ (n : ℕ) : ρ n ∈ Ico (0 : ℝ) 1 := by
    have h2 : (0 : ℝ) < n + 2 := by positivity
    refine ⟨sub_nonneg.2 ?_, sub_lt_self _ (by positivity)⟩
    rw [div_le_one h2]
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hρm : Monotone ρ := fun m n h ↦ by
    dsimp only [ρ]
    gcongr
  have hsub (n : ℕ) : Ico 0 (ρ n) ⊆ Ico (0 : ℝ) 1 := Ico_subset_Ico_right (hρ n).2.le
  let g (n : ℕ) (t : UnitAddCircle) : ℝ≥0∞ := ⨆ r ∈ Ico 0 (ρ n), ‖f (r * toCircle t)‖ₑ
  have hg (t : UnitAddCircle) :
      ⨆ r ∈ Ico (0 : ℝ) 1, ‖f (r * toCircle t)‖ₑ = ⨆ n, g n t := by
    refine le_antisymm (iSup₂_le fun r hr ↦ ?_) (iSup_le fun n ↦ biSup_mono (hsub n))
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hr.2)
    have h : r < ρ n := by
      have : 1 / ((n : ℝ) + 2) ≤ 1 / (n + 1) := by gcongr; norm_num
      dsimp only [ρ]
      linarith
    exact le_iSup_of_le n <| le_biSup (fun r : ℝ ↦ ‖f (r * toCircle t)‖ₑ) ⟨hr.1, h⟩
  have hbound (n : ℕ) : ∫⁻ t, g n t ^ 2 ∂haarAddCircle ≤ C * hardyNorm 2 f ^ 2 := by
    have huc : Continuous fun s : UnitAddCircle ↦ f (ρ n * toCircle s) :=
      continuous_circle hd (hρ n)
    have hle (t) : g n t ≤ uncenteredMaximalFunction haarAddCircle
        (fun s : UnitAddCircle ↦ f (ρ n * toCircle s)) t :=
      iSup₂_le fun r hr ↦ enorm_le_uncentered hd hr.1 hr.2 (hρ n).2 t
    refine (lintegral_mono fun t ↦ pow_le_pow_left (hle t) 2).trans <|
      (hC _ huc.aemeasurable).trans (mul_le_mul_right ?_ _)
    have h2 := eLpNorm_nnreal_pow_eq_lintegral (μ := haarAddCircle) (p := 2) two_ne_zero
      huc.aestronglyMeasurable
    simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] at h2
    rw [← h2]
    gcongr
    have h0 : 0 < ρ n := by
      have : 1 / ((n : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
      exact sub_pos.2 this
    exact le_iSup₂ (f := fun r (_ : r ∈ Ioo (0 : ℝ) 1) ↦
      eLpNorm (fun t : UnitAddCircle ↦ f (r * toCircle t)) 2 haarAddCircle)
      (ρ n) ⟨h0, (hρ n).2⟩
  simp only [hg, ENNReal.iSup_pow]
  rw [lintegral_iSup (fun n ↦ (measurable_iSup_circle hd (hsub n)).pow_const 2)
    fun m n h t ↦ pow_le_pow_left (biSup_mono (Ico_subset_Ico_right (hρm h))) 2]
  exact iSup_le hbound

/-- The maximal theorem on `H^p`, `0 < p < ∞`. -/
theorem lintegral_radial_max_lt_top (hp : 0 < p) (hf : MemHardy (ENNReal.ofReal p) f) :
    ∫⁻ t : UnitAddCircle, (⨆ r ∈ Ico (0 : ℝ) 1, ‖f (r * toCircle t)‖ₑ) ^ p ∂haarAddCircle < ∞ := by
  have hpow (a : ℝ → ℝ≥0∞) : (⨆ r ∈ Ico (0 : ℝ) 1, a r) ^ p =
      ⨆ r ∈ Ico (0 : ℝ) 1, a r ^ p := by
    simp only [← ENNReal.orderIsoRpow_apply p hp, OrderIso.map_iSup]
  by_cases hf0 : EqOn f 0 (ball 0 1)
  · have h (t : UnitAddCircle) : (⨆ r ∈ Ico (0 : ℝ) 1, ‖f (r * toCircle t)‖ₑ) ^ p = 0 := by
      rw [hpow]
      simp only [ENNReal.iSup_eq_zero]
      intro r hr
      rw [hf0 (mul_toCircle_mem_ball hr t)]
      simp [hp]
    rw [lintegral_congr h, lintegral_zero]
    exact ENNReal.zero_lt_top
  obtain ⟨B, G, -, hB, hG, -, ⟨g, -, hfg, hg⟩, -⟩ := exists_riesz_factorization hp hf hf0
  obtain ⟨C, hC⟩ := exists_lintegral_radial_max_le
  refine lt_of_le_of_lt (lintegral_mono fun t ↦ ?_) <| (hC G hG).trans_lt <|
    ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.pow_lt_top hG.hardyNorm_lt_top)
  rw [hpow]
  refine iSup₂_le fun r hr ↦ ?_
  have hz := mul_toCircle_mem_ball hr t
  have h : ‖f (r * toCircle t)‖ ≤ ‖G (r * toCircle t)‖ ^ (2 / p) := by
    rw [hfg _ hz, norm_mul, ← hg _ hz]
    exact mul_le_of_le_one_left (norm_nonneg _) (hB _ hz)
  calc ‖f (r * toCircle t)‖ₑ ^ p ≤ ‖G (r * toCircle t)‖ₑ ^ 2 := by
        rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,
          ← ENNReal.ofReal_pow (norm_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow (norm_nonneg _) h hp.le).trans_eq ?_)
        rw [← Real.rpow_mul (norm_nonneg _), div_mul_cancel₀ _ hp.ne', Real.rpow_two]
    _ ≤ _ := pow_le_pow_left (le_biSup (fun r : ℝ ↦ ‖G (r * toCircle t)‖ₑ) hr) 2

/-- `‖f - q_N‖_{H²} → 0` for the Taylor polynomials `q_N` of `f ∈ H²`. -/
private lemma tendsto_hardyNorm_sub_taylor (hf : MemHardy 2 f) :
    Tendsto (fun N ↦ hardyNorm 2
      (fun z ↦ f z - ∑ n ∈ Finset.range N, taylorCoeff f n * z ^ n)) atTop (𝓝 0) := by
  have hnorm {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1)) :
      hardyNorm 2 g = (∑' n, ‖taylorCoeff g n‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [← coeffNorm_one_eq_hardyNorm hg, coeffNorm]
    congr 1
    refine tsum_congr fun n ↦ ?_
    rw [binomCoeff_one, div_one, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
  have hd (N : ℕ) : DifferentiableOn ℂ
      (fun z ↦ f z - ∑ n ∈ Finset.range N, taylorCoeff f n * z ^ n) (ball 0 1) :=
    hf.differentiableOn.sub (by fun_prop)
  have hc (N n : ℕ) : taylorCoeff
      (fun z ↦ f z - ∑ n ∈ Finset.range N, taylorCoeff f n * z ^ n) n =
        if n < N then 0 else taylorCoeff f n := by
    refine taylorCoeff_eq_of_hasSum (a := fun n ↦ if n < N then 0 else taylorCoeff f n)
      (fun z hz ↦ ?_) n
    have h1 : HasSum (fun n ↦ if n < N then taylorCoeff f n * z ^ n else 0)
        (∑ n ∈ Finset.range N, taylorCoeff f n * z ^ n) := by
      have h : ∑ n ∈ Finset.range N, (if n < N then taylorCoeff f n * z ^ n else 0) =
          ∑ n ∈ Finset.range N, taylorCoeff f n * z ^ n :=
        Finset.sum_congr rfl fun n hn ↦ ite_eq_left (Finset.mem_range.1 hn)
      exact h ▸ hasSum_sum_of_ne_finset_zero fun n hn ↦ ite_eq_right (by simpa using hn)
    refine ((hasSum_taylorCoeff hf.differentiableOn hz).sub h1).congr_fun fun n ↦ ?_
    split_ifs <;> simp
  have htop : ∑' n, ‖taylorCoeff f n‖ₑ ^ (2 : ℝ) ≠ ∞ := fun h ↦ by
    have := hf.hardyNorm_lt_top
    rw [hnorm hf.differentiableOn, h, ENNReal.top_rpow_of_pos (by norm_num)] at this
    exact lt_irrefl _ this
  have htail (N : ℕ) : hardyNorm 2
      (fun z ↦ f z - ∑ n ∈ Finset.range N, taylorCoeff f n * z ^ n) =
        (∑' n, ‖taylorCoeff f (n + N)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [hnorm (hd N)]
    congr 1
    have hsplit := Summable.sum_add_tsum_nat_add' (f := fun n ↦ ‖taylorCoeff
      (fun z ↦ f z - ∑ n ∈ Finset.range N, taylorCoeff f n * z ^ n) n‖ₑ ^ (2 : ℝ)) (k := N)
      CompleteLattice.summable
    rw [← hsplit, Finset.sum_eq_zero, zero_add]
    · exact tsum_congr fun n ↦ by rw [hc, ite_eq_right (by lia)]
    · intro n hn
      rw [hc, ite_eq_left (Finset.mem_range.1 hn), eNorm_zero,
        ENNReal.zero_rpow_of_pos two_pos]
  simp only [htail]
  have := (ENNReal.tendsto_sum_nat_add _ htop).ennrpow_const (1 / 2 : ℝ)
  rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at this

/-- Fatou's theorem on `H²`. -/
private lemma ae_exists_tendsto_of_memHardy_two (hf : MemHardy 2 f) :
    ∀ᵐ t : UnitAddCircle ∂haarAddCircle,
      ∃ l, Tendsto (fun r : ℝ ↦ f (r * toCircle t)) (𝓝[<] 1) (𝓝 l) := by
  obtain ⟨C, hC⟩ := exists_lintegral_radial_max_le
  let q (N : ℕ) (z : ℂ) : ℂ := ∑ n ∈ Finset.range N, taylorCoeff f n * z ^ n
  let M (N : ℕ) (t : UnitAddCircle) : ℝ≥0∞ :=
    ⨆ r ∈ Ico (0 : ℝ) 1, ‖f (r * toCircle t) - q N (r * toCircle t)‖ₑ
  have hd (N : ℕ) : DifferentiableOn ℂ (fun z ↦ f z - q N z) (ball 0 1) :=
    hf.differentiableOn.sub (by fun_prop)
  have hMm (N : ℕ) : Measurable fun t ↦ M N t ^ 2 :=
    (measurable_iSup_circle (hd N) Subset.rfl).pow_const 2
  have hlim : Tendsto (fun N ↦ ∫⁻ t, M N t ^ 2 ∂haarAddCircle) atTop (𝓝 0) := by
    have h0 := tendsto_hardyNorm_sub_taylor hf
    have h1 : Tendsto (fun N ↦ (C : ℝ≥0∞) * hardyNorm 2 (fun z ↦ f z - q N z) ^ 2)
        atTop (𝓝 0) := by
      simpa [q] using ENNReal.Tendsto.const_mul (ENNReal.Tendsto.pow (n := 2) h0)
        (.inr (ENNReal.coe_ne_top (r := C)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [h0.eventually_lt_const ENNReal.zero_lt_top] with N hN
    exact hC _ ⟨hd N, hN⟩
  have hliminf : ∀ᵐ t ∂haarAddCircle, liminf (fun N ↦ M N t ^ 2) atTop = 0 := by
    have h : ∫⁻ t, liminf (fun N ↦ M N t ^ 2) atTop ∂haarAddCircle = 0 :=
      le_antisymm ((lintegral_liminf_le hMm).trans_eq hlim.liminf_eq) zero_le
    exact (lintegral_eq_zero_iff (.liminf hMm)).1 h
  filter_upwards [hliminf] with t ht
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε ↦ ?_⟩)
  have hε3 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 3) ^ 2 :=
    ENNReal.pow_pos (ENNReal.ofReal_pos.2 (by positivity)) 2
  obtain ⟨N, hN⟩ := (frequently_lt_of_liminf_lt (h := ht.trans_lt hε3)).exists
  have hM : M N t < ENNReal.ofReal (ε / 3) := lt_of_pow_lt_pow_left 2 hN
  have hclose {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
      dist (f (r * toCircle t)) (q N (r * toCircle t)) < ε / 3 := by
    rw [dist_eq_norm, ← ENNReal.ofReal_lt_ofReal_iff (by positivity), ofReal_norm]
    exact (le_biSup (fun r : ℝ ↦ ‖f (r * toCircle t) - q N (r * toCircle t)‖ₑ) hr).trans_lt hM
  have hq : Tendsto (fun r : ℝ ↦ q N (r * toCircle t)) (𝓝[<] 1) (𝓝 (q N (toCircle t))) := by
    have hc : Continuous fun r : ℝ ↦ q N (r * toCircle t) := by fun_prop
    simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Ico (0 : ℝ) 1 ∧
      dist (q N (r * toCircle t)) (q N (toCircle t)) < ε / 6 :=
    Filter.Eventually.and (Ico_mem_nhdsLT one_pos) (Metric.tendsto_nhds.1 hq _ (by positivity))
  refine ⟨_, image_mem_map hev, ?_⟩
  rintro _ ⟨r, ⟨hr, hr'⟩, rfl⟩ _ ⟨s, ⟨hs, hs'⟩, rfl⟩
  have h1 := dist_triangle4 (f (r * toCircle t)) (q N (r * toCircle t))
    (q N (s * toCircle t)) (f (s * toCircle t))
  have h2 := dist_triangle_right (q N (r * toCircle t)) (q N (s * toCircle t)) (q N (toCircle t))
  have h3 := hclose hr
  have h4 := hclose hs
  rw [dist_comm] at h4
  linarith

/-- The `H²` functions without zeros and their roots: `g = c H^m` with `H ∈ H²`. -/
private lemma exists_root_memHardy_two {g G : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    (hG : MemHardy 2 G) (hG0 : ∀ z ∈ ball (0 : ℂ) 1, G z ≠ 0) (hp : 0 < p)
    (hgG : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ = ‖G z‖ ^ (2 / p)) :
    ∃ H : ℂ → ℂ, ∃ m : ℕ, ∃ c : ℂ, MemHardy 2 H ∧ ∀ z ∈ ball (0 : ℂ) 1, g z = c * H z ^ m := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / p)
  have hm0 : (0 : ℝ) < m := (div_pos two_pos hp).trans hm
  have hg0 : ∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0 := fun z hz ↦ by
    rw [← norm_pos_iff, hgG z hz]
    exact Real.rpow_pos_of_pos (norm_pos_iff.2 (hG0 z hz)) _
  obtain ⟨H, hHd, hH⟩ := exists_norm_eq_rpow hg hg0 (m : ℝ)⁻¹
  have hH0 : ∀ z ∈ ball (0 : ℂ) 1, H z ^ m ≠ 0 := fun z hz ↦ pow_ne_zero _ (hH z hz).1
  set u := fun z ↦ g z / H z ^ m with hu
  have hud : DifferentiableOn ℂ u (ball 0 1) := hg.div (hHd.pow m) hH0
  have hun : ∀ z ∈ ball (0 : ℂ) 1, ‖u z‖ = 1 := fun z hz ↦ by
    rw [hu, norm_div, norm_pow, (hH z hz).2, Real.rpow_inv_natCast_pow (norm_nonneg _)
      (by exact_mod_cast hm0.ne'), div_self (norm_ne_zero_iff.2 (hg0 z hz))]
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have huc : EqOn u (Function.const ℂ (u 0)) (ball 0 1) :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball _ _).isPreconnected isOpen_ball
      hud h0 fun z hz ↦ by simp [hun z hz, hun 0 h0]
  refine ⟨H, m, u 0, ⟨hHd, ?_⟩, fun z hz ↦ ?_⟩
  swap
  · have : g z / H z ^ m = u 0 := huc hz
    exact (div_eq_iff (hH0 z hz)).1 this
  have hle : ∀ z ∈ ball (0 : ℂ) 1, ‖H z‖ ≤ ‖1 + ‖G z‖‖ := fun z hz ↦ by
    have he : 2 / p * (m : ℝ)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hm0]
      exact hm.le
    have he0 : 0 ≤ 2 / p * (m : ℝ)⁻¹ := by positivity
    rw [(hH z hz).2, hgG z hz, ← Real.rpow_mul (norm_nonneg _),
      Real.norm_of_nonneg (by positivity)]
    refine (Real.rpow_le_rpow (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) he0).trans ?_
    exact Real.rpow_le_self_of_one_le (le_add_of_nonneg_right (norm_nonneg _)) he
  refine lt_of_le_of_lt (iSup₂_le fun r hr ↦ ?_) (b := 1 + hardyNorm 2 G)
    (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hG.hardyNorm_lt_top⟩)
  have hr' : r ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self hr
  have hGm := (continuous_circle hG.differentiableOn hr').aestronglyMeasurable
    (μ := haarAddCircle)
  refine (eLpNorm_mono
    (continuous_circle hHd hr').aestronglyMeasurable
    fun t ↦ hle _ (mul_toCircle_mem_ball hr' t)).trans ?_
  refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)
  · simp [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero haarAddCircle)]
  · rw [eLpNorm_norm _ hGm]
    exact le_iSup₂ (f := fun r (_ : r ∈ Ioo (0 : ℝ) 1) ↦
      eLpNorm (fun t : UnitAddCircle ↦ G (r * toCircle t)) 2 haarAddCircle) r hr

/-- **Fatou's theorem**: the functions of `H^p`, `0 < p < ∞`, have radial limits almost everywhere.
-/
theorem ae_tendsto_radialLimit (hp : 0 < p) (hf : MemHardy (ENNReal.ofReal p) f) :
    ∀ᵐ t : UnitAddCircle ∂haarAddCircle,
      Tendsto (fun r : ℝ ↦ f (r * toCircle t)) (𝓝[<] 1) (𝓝 (radialLimit f t)) := by
  suffices h : ∀ᵐ t : UnitAddCircle ∂haarAddCircle,
      ∃ l, Tendsto (fun r : ℝ ↦ f (r * toCircle t)) (𝓝[<] 1) (𝓝 l) from
    h.mono fun t ht ↦ tendsto_nhds_limUnder ht
  have hmem (t : UnitAddCircle) : ∀ᶠ r : ℝ in 𝓝[<] 1, (r : ℂ) * toCircle t ∈ ball (0 : ℂ) 1 :=
    Filter.Eventually.mono (Ico_mem_nhdsLT one_pos) fun r hr ↦ mul_toCircle_mem_ball hr t
  by_cases hf0 : EqOn f 0 (ball 0 1)
  · exact .of_forall fun t ↦ ⟨0, tendsto_const_nhds.congr' <|
      (hmem t).mono fun r hr ↦ (hf0 hr).symm⟩
  obtain ⟨B, G, hBd, hB, hG, hG0, ⟨g, hgd, hfg, hg⟩, -⟩ := exists_riesz_factorization hp hf hf0
  have hBm : MemHardy 2 B := by
    refine ⟨hBd, (iSup₂_le fun r hr ↦ ?_).trans_lt ENNReal.one_lt_top⟩
    have hr' : r ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self hr
    refine (eLpNorm_le_of_ae_bound (C := 1) (continuous_circle hBd hr').aestronglyMeasurable
      (.of_forall fun t ↦ hB _ (mul_toCircle_mem_ball hr' t))).trans ?_
    simp
  obtain ⟨H, m, c, hH, hgH⟩ := exists_root_memHardy_two hgd hG hG0 hp hg
  filter_upwards [ae_exists_tendsto_of_memHardy_two hBm,
    ae_exists_tendsto_of_memHardy_two hH] with t ⟨lB, hlB⟩ ⟨lH, hlH⟩
  refine ⟨lB * (c * lH ^ m), (hlB.mul ((hlH.pow m).const_mul c)).congr' <|
    (hmem t).mono fun r hr ↦ ?_⟩
  simp only [hfg _ hr, hgH _ hr]

/-- The radial limits are measurable. -/
theorem aestronglyMeasurable_radialLimit (hp : 0 < p) (hf : MemHardy (ENNReal.ofReal p) f) :
    AEStronglyMeasurable (radialLimit f) haarAddCircle := by
  let ρ (n : ℕ) : ℝ := 1 - 1 / (n + 1)
  have hρ (n : ℕ) : ρ n ∈ Ico (0 : ℝ) 1 := by
    refine ⟨sub_nonneg.2 ?_, sub_lt_self _ (by positivity)⟩
    rw [div_le_one (by positivity)]
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hρ1 : Tendsto ρ atTop (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n ↦ (hρ n).2⟩
    simpa [ρ] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
  exact aestronglyMeasurable_of_tendsto_ae atTop
    (fun n ↦ (continuous_circle hf.differentiableOn (hρ n)).aestronglyMeasurable)
    ((ae_tendsto_radialLimit hp hf).mono fun t ht ↦ ht.comp hρ1)

/-- The Hardy norm is the norm of the radial limits. -/
theorem eLpNorm_radialLimit (hp : 0 < p) (hf : MemHardy (ENNReal.ofReal p) f) :
    eLpNorm (radialLimit f) (ENNReal.ofReal p) haarAddCircle = hardyNorm (ENNReal.ofReal p) f := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by simpa using hp
  have hd := hf.differentiableOn
  have hev : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Ico (0 : ℝ) 1 := Ico_mem_nhdsLT one_pos
  have hlim := ae_tendsto_radialLimit hp hf
  have hm := aestronglyMeasurable_radialLimit hp hf
  have hint : Tendsto (fun r : ℝ ↦ ∫⁻ t : UnitAddCircle, ‖f (r * toCircle t)‖ₑ ^ p ∂haarAddCircle)
      (𝓝[<] 1) (𝓝 (∫⁻ t, ‖radialLimit f t‖ₑ ^ p ∂haarAddCircle)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence
      (fun t ↦ (⨆ r ∈ Ico (0 : ℝ) 1, ‖f (r * toCircle t)‖ₑ) ^ p) ?_ ?_
      (lintegral_radial_max_lt_top hp hf).ne ?_
    · exact hev.mono fun r hr ↦ (continuous_circle hd hr).eNorm.measurable.pow_const p
    · refine hev.mono fun r hr ↦ .of_forall fun t ↦ ENNReal.rpow_le_rpow ?_ hp.le
      exact le_biSup (fun r : ℝ ↦ ‖f (r * toCircle t)‖ₑ) hr
    · exact hlim.mono fun t ht ↦ ht.eNorm.ennrpow_const p
  refine tendsto_nhds_unique ?_ (tendsto_eLpNorm_circle hd hp0)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hm,
    ENNReal.toReal_ofReal hp.le]
  refine (hint.ennrpow_const (1 / p)).congr' (hev.mono fun r hr ↦ ?_)
  refine ((eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
    (continuous_circle hd hr).aestronglyMeasurable).trans ?_).symm
  rw [ENNReal.toReal_ofReal hp.le]

end ContractiveHardy
