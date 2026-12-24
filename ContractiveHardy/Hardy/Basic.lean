/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ContractiveHardy.Circle
public import ContractiveHardy.Coefficients
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.MeasureTheory.Integral.ContinuousMap
import AnalysisToolkit.CirclePolynomials.Hardy

/-!
# Hardy norms

Circle means and monotonicity of the `H^p` norms, the norm of a function analytic in a neighbourhood
of the closed disc, Parseval's identity for `H²`, the point evaluations (Section 1) and the
approximation in `H²` by the Taylor polynomials.

## Implementation notes

The inequality `‖f‖_{L^p(𝕋)} ≤ ‖f‖_{H^p}` for `f` continuous on the closed disc is obtained from
Fatou's lemma along radii tending to `1`, not from uniform convergence; this covers all `p` at once.
-/

open MeasureTheory Metric Set Filter Topology AddCircle
open scoped ENNReal NNReal Real

public section

namespace ContractiveHardy

variable {f : ℂ → ℂ} {p : ℝ≥0∞}

/-- A function continuous on a sphere is continuous along the circle of that radius. -/
private lemma continuous_comp_circle {r : ℝ} (hf : ContinuousOn f (sphere 0 |r|)) :
    Continuous fun t : UnitAddCircle ↦ f (r * toCircle t) :=
  hf.comp_continuous (continuous_mul_toCircle r) fun t ↦ by simp

/-- The sphere of radius `r < R` lies in the ball of radius `R`. -/
private lemma sphere_abs_subset_ball {r R : ℝ} (hr : r ∈ Ico 0 R) :
    sphere (0 : ℂ) |r| ⊆ ball 0 R := by
  rw [abs_of_nonneg hr.1]
  exact sphere_subset_closedBall.trans (closedBall_subset_ball hr.2)

/-- Every point of the circle of radius `r > 0` is `r e(t)`. -/
private lemma exists_mul_toCircle_eq {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) r) :
    ∃ t : UnitAddCircle, (r : ℂ) * toCircle t = z := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hw : z / r ∈ Submonoid.unitSphere ℂ := by
    rw [mem_sphere_zero_iff_norm] at hz
    simp [Submonoid.unitSphere, hz, abs_of_pos hr, hr.ne']
  obtain ⟨t, ht⟩ := (AddCircle.homeomorphCircle (one_ne_zero' ℝ)).surjective ⟨z / r, hw⟩
  rw [AddCircle.homeomorphCircle_apply] at ht
  refine ⟨t, ?_⟩
  rw [ht]
  exact mul_div_cancel₀ z hr'

/-- The `L^p` norm on a circle in terms of circle averages. -/
theorem eLpNorm_circle_eq {p : ℝ} (hp : 0 < p) {r : ℝ} (hf : ContinuousOn f (sphere 0 |r|)) :
    eLpNorm (fun t : UnitAddCircle ↦ f (r * toCircle t)) (ENNReal.ofReal p) haarAddCircle =
      ENNReal.ofReal (Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r) ^ (1 / p) := by
  have hg := continuous_comp_circle hf
  have hgp : Continuous fun t : UnitAddCircle ↦ ‖f (r * toCircle t)‖ ^ p :=
    hg.norm.rpow_const fun _ ↦ Or.inr hp.le
  rw [one_div, ← ENNReal.rpow_rpow_inv hp.ne' (eLpNorm _ _ _),
    eLpNorm_ofReal_rpow_eq_lintegral hg.aestronglyMeasurable hp,
    circleAverage_eq_integral_toCircle,
    ofReal_integral_eq_lintegral_ofReal hgp.integrable_of_compactSpace
      (ae_of_all _ fun _ ↦ by positivity)]
  congr 1
  refine lintegral_congr fun t ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

/-- The norm of the paper: `‖f‖_{H^p} = sup_{0<r<1} (∫₀^{2π} |f(re^{iθ})|^p dθ / 2π)^{1/p}`. -/
theorem hardyNorm_ofReal_eq_iSup (hf : DifferentiableOn ℂ f (ball 0 1)) {p : ℝ} (hp : 0 < p) :
    hardyNorm (ENNReal.ofReal p) f = ⨆ r ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (((∫ θ in (0 : ℝ)..2 * π, ‖f (r * Complex.exp (θ * Complex.I))‖ ^ p) / (2 * π))
        ^ (1 / p)) := by
  refine iSup_congr fun r ↦ iSup_congr fun hr ↦ ?_
  have h1 : Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r =
      (∫ θ in (0 : ℝ)..2 * π, ‖f (r * Complex.exp (θ * Complex.I))‖ ^ p) / (2 * π) := by
    rw [Real.circleAverage_def, smul_eq_mul, inv_mul_eq_div]
    simp only [circleMap, zero_add]
  have hsph : sphere (0 : ℂ) |r| ⊆ ball 0 1 := sphere_abs_subset_ball ⟨hr.1.le, hr.2⟩
  rw [eLpNorm_circle_eq hp (hf.continuousOn.mono hsph), h1,
    ENNReal.ofReal_rpow_of_nonneg _ (by positivity)]
  exact div_nonneg (intervalIntegral.integral_nonneg Real.two_pi_pos.le
    fun _ _ ↦ by positivity) Real.two_pi_pos.le

/-- The case `p = ∞` of the monotonicity: the maximum principle. -/
private lemma eLpNorm_top_circle_mono (hf : DifferentiableOn ℂ f (ball 0 1)) {r r' : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) (hr' : r' ∈ Ico (0 : ℝ) 1) (h : r < r') :
    eLpNorm (fun t : UnitAddCircle ↦ f (r * toCircle t)) ∞ haarAddCircle ≤
      eLpNorm (fun t : UnitAddCircle ↦ f (r' * toCircle t)) ∞ haarAddCircle := by
  have h0 : 0 < r' := hr.1.trans_lt h
  have hg := continuous_comp_mul_toCircle hf.continuousOn hr
  have hg' := continuous_comp_mul_toCircle hf.continuousOn hr'
  rw [eLpNorm_exponent_top hg.aestronglyMeasurable,
    eLpNorm_exponent_top hg'.aestronglyMeasurable]
  obtain ⟨t₀, ht₀⟩ := hg'.norm.exists_forall_ge_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hess : ‖f (r' * toCircle t₀)‖ₑ ≤
      eLpNormEssSup (fun t : UnitAddCircle ↦ f (r' * toCircle t)) haarAddCircle := by
    by_contra! hlt
    have hopen : IsOpen {t : UnitAddCircle | eLpNormEssSup
        (fun t : UnitAddCircle ↦ f (r' * toCircle t)) haarAddCircle < ‖f (r' * toCircle t)‖ₑ} :=
      isOpen_lt continuous_const hg'.eNorm
    refine hopen.measure_ne_zero haarAddCircle ⟨t₀, hlt⟩ ?_
    refine measure_mono_null (fun t ht ↦ ?_) (ae_iff.1 (eNorm_ae_le_eLpNormEssSup
      (fun t : UnitAddCircle ↦ f (r' * toCircle t)) haarAddCircle))
    exact not_le.2 ht
  refine eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun t ↦ le_trans ?_ hess)
  rw [← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcl : closure (ball (0 : ℂ) r') ⊆ ball 0 1 := by
    rw [closure_ball _ h0.ne']
    exact closedBall_subset_ball hr'.2
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) r') isBounded_ball
    (hf.mono hcl).diffContOnCl (fun z hz ↦ ?_) (subset_closure ?_)
  · rw [frontier_ball _ h0.ne'] at hz
    obtain ⟨s, rfl⟩ := exists_mul_toCircle_eq h0 hz
    exact ht₀ s
  · simpa [abs_of_nonneg hr.1] using h

/-- The `L^p` norms on the circles increase with the radius. -/
theorem monotoneOn_eLpNorm_circle (hf : DifferentiableOn ℂ f (ball 0 1)) (hp : p ≠ 0) :
    MonotoneOn (fun r : ℝ ↦ eLpNorm (fun t : UnitAddCircle ↦ f (r * toCircle t)) p haarAddCircle)
      (Ico 0 1) := by
  intro r hr r' hr' h
  obtain rfl | hlt := h.eq_or_lt
  · exact le_rfl
  obtain rfl | htop := eq_or_ne p ∞
  · exact eLpNorm_top_circle_mono hf hr hr' hlt
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp htop
  have h1 : ∀ s ∈ Ico (0 : ℝ) 1,
      eLpNorm (fun t : UnitAddCircle ↦ f (s * toCircle t)) p haarAddCircle =
        ENNReal.ofReal (Real.circleAverage (fun z ↦ ‖f z‖ ^ p.toReal) 0 s) ^ (1 / p.toReal) := by
    intro s hs
    rw [← eLpNorm_circle_eq hp' (hf.continuousOn.mono (sphere_abs_subset_ball hs)),
      ENNReal.ofReal_toReal htop]
  simp only [h1 r hr, h1 r' hr']
  gcongr
  exact AnalysisToolkit.monotoneOn_circleAverage_norm_rpow hp' hf hr hr' h

/-- The supremum in the Hardy norm is a limit. -/
theorem tendsto_eLpNorm_circle (hf : DifferentiableOn ℂ f (ball 0 1)) (hp : p ≠ 0) :
    Tendsto (fun r : ℝ ↦ eLpNorm (fun t : UnitAddCircle ↦ f (r * toCircle t)) p haarAddCircle)
      (𝓝[<] 1) (𝓝 (hardyNorm p f)) := by
  have h := MonotoneOn.tendsto_nhdsWithin_Ioo_left (x := (1 : ℝ)) (y := 0)
    (nonempty_Ioo.2 one_pos) ((monotoneOn_eLpNorm_circle hf hp).mono Ioo_subset_Ico_self)
    (OrderTop.bddAbove _)
  rwa [sSup_image] at h

/-- The norm on a circle of radius `r < 1` is at most the Hardy norm. -/
theorem eLpNorm_circle_le_hardyNorm (p : ℝ≥0∞) (f : ℂ → ℂ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    eLpNorm (fun t : UnitAddCircle ↦ f (r * toCircle t)) p haarAddCircle ≤ hardyNorm p f :=
  le_iSup₂ (f := fun s (_ : s ∈ Ioo (0 : ℝ) 1) ↦
    eLpNorm (fun t : UnitAddCircle ↦ f (s * toCircle t)) p haarAddCircle) r hr

/-- The Hardy norm depends only on the values in the disc. -/
theorem hardyNorm_congr {g h : ℂ → ℂ} (e : EqOn g h (ball 0 1)) (p : ℝ≥0∞) :
    hardyNorm p g = hardyNorm p h := by
  refine iSup_congr fun r ↦ iSup_congr fun hr ↦ congrArg (eLpNorm · p haarAddCircle) ?_
  exact funext fun t ↦ e (mul_toCircle_mem_ball (Ioo_subset_Ico_self hr) t)

/-- The Hardy norms are homogeneous. -/
theorem hardyNorm_const_mul (c : ℂ) (f : ℂ → ℂ) (p : ℝ≥0∞) :
    hardyNorm p (fun z ↦ c * f z) = ‖c‖ₑ * hardyNorm p f := by
  rw [hardyNorm, hardyNorm, ENNReal.mul_iSup]
  refine iSup_congr fun r ↦ ?_
  rw [ENNReal.mul_iSup]
  exact iSup_congr fun _ ↦
    eLpNorm_const_smul c (fun t : UnitAddCircle ↦ f (r * toCircle t)) p haarAddCircle

/-- The Hardy spaces are closed under multiplication by constants. -/
theorem memHardy_const_mul (c : ℂ) (hf : MemHardy p f) : MemHardy p (fun z ↦ c * f z) :=
  ⟨hf.differentiableOn.const_mul c, by
    rw [hardyNorm_const_mul]
    exact ENNReal.mul_lt_top eNorm_lt_top hf.hardyNorm_lt_top⟩

/-- A function of `H^p` with a nonzero norm, divided by its norm. -/
theorem exists_normalized (hf : MemHardy p f) (h0 : hardyNorm p f ≠ 0) :
    ∃ g : ℂ → ℂ, MemHardy p g ∧ hardyNorm p g = 1 ∧
      ∀ z, f z = ((hardyNorm p f).toReal : ℂ) * g z := by
  set N := (hardyNorm p f).toReal with hN
  have hN0 : 0 < N := ENNReal.toReal_pos h0 hf.hardyNorm_lt_top.ne
  refine ⟨fun z ↦ (N : ℂ)⁻¹ * f z, memHardy_const_mul _ hf, ?_, fun z ↦ ?_⟩
  · have h : ‖(N : ℂ)⁻¹‖ₑ = (hardyNorm p f)⁻¹ := by
      rw [← ofReal_norm, norm_inv, Complex.norm_real, Real.norm_of_nonneg hN0.le,
        ENNReal.ofReal_inv_of_pos hN0, hN, ENNReal.ofReal_toReal hf.hardyNorm_lt_top.ne]
    rw [hardyNorm_const_mul, h, ENNReal.inv_mul_cancel h0 hf.hardyNorm_lt_top.ne]
  · rw [mul_inv_cancel_left₀]
    exact_mod_cast hN0.ne'

/-- A bound for the function is a bound for all its Hardy norms. -/
theorem hardyNorm_le_of_norm_le (hf : ContinuousOn f (ball 0 1)) {M : ℝ}
    (hM : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ M) (p : ℝ≥0∞) : hardyNorm p f ≤ ENNReal.ofReal M := by
  refine iSup₂_le fun r hr ↦ ?_
  have hr' := Ioo_subset_Ico_self hr
  refine (eLpNorm_le_of_ae_bound (continuous_comp_mul_toCircle hf hr').aestronglyMeasurable
    (.of_forall fun t ↦ hM _ (mul_toCircle_mem_ball hr' t))).trans_eq ?_
  rw [measure_univ, ENNReal.one_rpow, one_mul]

/-- A function analytic in a neighbourhood of the closed disc belongs to all Hardy spaces. -/
theorem memHardy_of_analyticOnNhd (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) (p : ℝ≥0∞) :
    MemHardy p f := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hf.continuousOn
  have hd := hf.differentiableOn.mono ball_subset_closedBall
  exact ⟨hd, (hardyNorm_le_of_norm_le hd.continuousOn
    (fun z hz ↦ hM z (ball_subset_closedBall hz)) p).trans_lt ENNReal.ofReal_lt_top⟩

/-- The norm on the unit circle is at most the Hardy norm (Fatou). -/
private lemma eLpNorm_unitCircle_le_hardyNorm (hf : ContinuousOn f (closedBall 0 1)) :
    eLpNorm (fun t : UnitAddCircle ↦ f (toCircle t)) p haarAddCircle ≤ hardyNorm p f := by
  obtain ⟨r, -, hr, hr1⟩ := exists_seq_strictMono_tendsto' (zero_lt_one' ℝ)
  have hmem : ∀ n, ∀ t : UnitAddCircle, (r n : ℂ) * toCircle t ∈ ball (0 : ℂ) 1 := fun n ↦
    mul_toCircle_mem_ball (Ioo_subset_Ico_self (hr n))
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (f := fun n (t : UnitAddCircle) ↦ f (r n * toCircle t))
    (fun n ↦ (continuous_comp_mul_toCircle (hf.mono ball_subset_closedBall)
      (Ioo_subset_Ico_self (hr n))).aestronglyMeasurable) _
    (continuous_comp_toCircle hf).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)).trans
    (liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦
      eLpNorm_circle_le_hardyNorm p f (hr n)))
  refine (hf (toCircle t) (by simp)).tendsto.comp (tendsto_nhdsWithin_iff.2
    ⟨?_, Eventually.of_forall fun n ↦ ball_subset_closedBall (hmem n t)⟩)
  simpa using ((Complex.continuous_ofReal.tendsto 1).comp hr1).mul_const (toCircle t : ℂ)

/-- The Hardy norm of a function analytic in a larger disc is its norm on the circle. -/
theorem hardyNorm_eq_eLpNorm {R : ℝ} (hR : 1 < R) (hf : DifferentiableOn ℂ f (ball 0 R))
    (hp : p ≠ 0) :
    hardyNorm p f = eLpNorm (fun t : UnitAddCircle ↦ f (toCircle t)) p haarAddCircle := by
  refine le_antisymm ?_
    (eLpNorm_unitCircle_le_hardyNorm (hf.continuousOn.mono (closedBall_subset_ball hR)))
  obtain ⟨S, hS1, hSR⟩ := exists_between hR
  have hS0 : 0 < S := one_pos.trans hS1
  have hg : DifferentiableOn ℂ (fun z ↦ f (S * z)) (ball 0 1) := by
    refine hf.comp (differentiableOn_id.const_mul _) fun z hz ↦ ?_
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_of_nonneg hS0.le]
    exact (mul_le_of_le_one_right hS0.le hz.le).trans_lt hSR
  refine iSup₂_le fun r hr ↦ ?_
  have hrS : r / S ∈ Ico (0 : ℝ) 1 :=
    ⟨div_nonneg hr.1.le hS0.le, (div_lt_one hS0).2 (hr.2.trans hS1)⟩
  have h1S : 1 / S ∈ Ico (0 : ℝ) 1 := ⟨by positivity, (div_lt_one hS0).2 hS1⟩
  have hS' : (S : ℂ) ≠ 0 := by exact_mod_cast hS0.ne'
  have key := monotoneOn_eLpNorm_circle hg hp hrS h1S
    (div_le_div_of_nonneg_right hr.2.le hS0.le)
  have e : ∀ (x : ℝ) (t : UnitAddCircle), (S : ℂ) * (((x / S : ℝ) : ℂ) * toCircle t) =
      x * toCircle t := fun x t ↦ by
    push_cast
    field_simp
  simpa only [e, Complex.ofReal_one, one_mul] using key

/-- The same for a function analytic in a neighbourhood of the closed disc. -/
theorem hardyNorm_eq_eLpNorm_of_analyticOnNhd (hf : AnalyticOnNhd ℂ f (closedBall 0 1))
    (hp : p ≠ 0) :
    hardyNorm p f = eLpNorm (fun t : UnitAddCircle ↦ f (toCircle t)) p haarAddCircle := by
  obtain ⟨δ, hδ, h⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open
    (isOpen_analyticAt ℂ f) hf
  rw [thickening_closedBall hδ zero_le_one] at h
  exact hardyNorm_eq_eLpNorm (R := δ + 1) (by linarith)
    (fun z hz ↦ (h hz).differentiableAt.differentiableWithinAt) hp

/-- The Hardy norm of a dilation. -/
theorem hardyNorm_dilate (hf : DifferentiableOn ℂ f (ball 0 1)) (hp : p ≠ 0) {ρ : ℝ}
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) : hardyNorm p (fun z ↦ f (ρ * z)) =
      eLpNorm (fun t : UnitAddCircle ↦ f (ρ * toCircle t)) p haarAddCircle := by
  have hρ0 : 0 < ρ := hρ.1
  have hg : DifferentiableOn ℂ (fun z ↦ f (ρ * z)) (ball 0 ρ⁻¹) := by
    refine hf.comp (differentiableOn_id.const_mul _) fun z hz ↦ ?_
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_of_nonneg hρ0.le]
    calc ρ * ‖z‖ < ρ * ρ⁻¹ := mul_lt_mul_of_pos_left hz hρ0
      _ = 1 := mul_inv_cancel₀ hρ0.ne'
  exact hardyNorm_eq_eLpNorm ((one_lt_inv₀ hρ0).2 hρ.2) hg hp

/-- The Hardy norms increase with the exponent. -/
theorem hardyNorm_mono_exponent {q : ℝ≥0∞} (hpq : p ≤ q) (f : ℂ → ℂ) :
    hardyNorm p f ≤ hardyNorm q f :=
  iSup₂_mono fun _ _ ↦ eLpNorm_le_eLpNorm_of_exponent_le hpq

/-- The Hardy norm vanishes only for the zero function. -/
theorem hardyNorm_eq_zero_iff (hf : DifferentiableOn ℂ f (ball 0 1)) (hp : p ≠ 0) :
    hardyNorm p f = 0 ↔ EqOn f 0 (ball 0 1) := by
  have h2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  constructor
  · intro h
    have h0 : eLpNorm (fun t : UnitAddCircle ↦ f ((1 / 2 : ℝ) * toCircle t)) p haarAddCircle
        = 0 := by
      simp only [hardyNorm, ENNReal.iSup_eq_zero] at h
      exact h _ h2
    have hg := continuous_comp_mul_toCircle hf.continuousOn (Ioo_subset_Ico_self h2)
    rw [eLpNorm_eq_zero_iff hp] at h0
    replace h0 := (hg.ae_eq_iff_eq haarAddCircle continuous_const).1 h0
    have hhalf : (0 : ℝ) < 1 / 2 := h2.1
    have hcl : closure (ball (0 : ℂ) (1 / 2)) ⊆ ball 0 1 := by
      rw [closure_ball _ hhalf.ne']
      exact closedBall_subset_ball h2.2
    have hz : ∀ z ∈ ball (0 : ℂ) (1 / 2), f z = 0 := fun z hz ↦ by
      refine norm_le_zero_iff.1 (Complex.norm_le_of_forall_mem_frontier_norm_le
        (U := ball (0 : ℂ) (1 / 2)) isBounded_ball (hf.mono hcl).diffContOnCl
        (fun w hw ↦ ?_) (subset_closure hz))
      rw [frontier_ball _ hhalf.ne'] at hw
      obtain ⟨s, rfl⟩ := exists_mul_toCircle_eq hhalf hw
      exact norm_le_zero_iff.2 (congrFun h0 s)
    exact (hf.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball 0 1).isPreconnected (mem_ball_self one_pos)
      (eventually_of_mem (ball_mem_nhds 0 hhalf) hz)
  · intro h
    refine le_antisymm (iSup₂_le fun r hr ↦ ?_) zero_le
    have : (fun t : UnitAddCircle ↦ f (r * toCircle t)) = 0 := by
      funext t
      exact h (mul_toCircle_mem_ball ⟨hr.1.le, hr.2⟩ t)
    rw [this, eLpNorm_zero]

/-- Parseval's identity for an absolutely convergent Fourier series with frequencies in `ℕ`. -/
private lemma eLpNorm_two_sq_of_hasSum_fourier {c : ℕ → ℂ} (hc : Summable fun n ↦ ‖c n‖)
    {g : C(UnitAddCircle, ℂ)} (hg : ∀ t, HasSum (fun n : ℕ ↦ c n * AddCircle.fourier n t) (g t)) :
    eLpNorm g 2 haarAddCircle ^ (2 : ℝ) = ∑' n, ENNReal.ofReal (‖c n‖ ^ 2) := by
  have hs : Summable fun n : ℕ ↦ c n • (AddCircle.fourier n : C(UnitAddCircle, ℂ)) :=
    Summable.of_norm (by simpa only [norm_smul, AddCircle.fourier_norm, mul_one] using hc)
  have hsum : HasSum (fun n : ℕ ↦ c n • (AddCircle.fourier n : C(UnitAddCircle, ℂ))) g := by
    convert hs.hasSum
    ext t
    have h := hs.hasSum.map (ContinuousMap.evalCLM ℂ t) (ContinuousMap.evalCLM ℂ t).continuous
    exact (hg t).unique (by simpa [Function.comp_def] using h)
  set T := ContinuousMap.toLp (E := ℂ) 2 (haarAddCircle (T := (1 : ℝ))) ℂ
  set e : ℕ → Lp ℂ 2 (haarAddCircle (T := (1 : ℝ))) := fun n ↦ AddCircle.fourierLp 2 n
  have hon : Orthonormal ℂ e := (AddCircle.orthonormal_fourier (T := 1)).comp _ Nat.cast_injective
  have hL : HasSum (fun n ↦ c n • e n) (T g) := by
    simpa only [Function.comp_def, map_smul] using hsum.map T T.continuous
  have hsq : HasSum (fun n ↦ ‖c n‖ ^ 2) (‖T g‖ ^ 2) := by
    simpa only [norm_smul, hon.1, mul_one] using
      TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero (𝕜 := ℂ)
        (fun m n hmn ↦ by simp [inner_smul_left, inner_smul_right, hon.2 hmn]) hL
  have hnorm : eLpNorm g 2 haarAddCircle = ENNReal.ofReal ‖T g‖ := by
    rw [ofReal_norm, Lp.eNorm_def]
    exact (eLpNorm_congr_ae (ContinuousMap.coeFn_toLp haarAddCircle g)).symm
  rw [hnorm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two,
    ← hsq.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n ↦ sq_nonneg _) hsq.summable]

/-- `M_2(r, f)² = ∑ |a_n|² r^{2n}`. -/
theorem eLpNorm_two_circle_sq (hf : DifferentiableOn ℂ f (ball 0 1)) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    eLpNorm (fun t : UnitAddCircle ↦ f (r * toCircle t)) 2 haarAddCircle ^ (2 : ℝ) =
      ∑' n, ENNReal.ofReal (‖taylorCoeff f n‖ ^ 2 * (r ^ n) ^ 2) := by
  have hr' := Ioo_subset_Ico_self hr
  have hnorm : ∀ n, ‖taylorCoeff f n * (r : ℂ) ^ n‖ = ‖taylorCoeff f n‖ * r ^ n := fun n ↦ by
    rw [norm_mul, norm_pow, Complex.norm_of_nonneg hr.1.le]
  have hc : Summable fun n ↦ ‖taylorCoeff f n * (r : ℂ) ^ n‖ :=
    (hasSum_taylorCoeff hf (by simpa using mul_toCircle_mem_ball hr' 0)).summable.norm
  have h := eLpNorm_two_sq_of_hasSum_fourier hc
    (g := ⟨_, continuous_comp_mul_toCircle hf.continuousOn hr'⟩) fun t ↦ by
      refine (hasSum_taylorCoeff hf (mul_toCircle_mem_ball hr' t)).congr_fun fun n ↦ ?_
      rw [AddCircle.fourier_apply, natCast_zsmul, toCircle_nsmul, Circle.coe_pow, mul_pow,
        mul_assoc]
  simpa only [ContinuousMap.coe_mk, hnorm, mul_pow] using h

/-- Monotone convergence in the radius for a series with nonnegative terms. -/
private lemma iSup_tsum_mul_pow (a : ℕ → ℝ) :
    ⨆ r ∈ Ioo (0 : ℝ) 1, ∑' n, ENNReal.ofReal (a n * (r ^ n) ^ 2) =
      ∑' n, ENNReal.ofReal (a n) := by
  refine le_antisymm (iSup₂_le fun r hr ↦ tsum_le_tsum fun n ↦ ?_) ?_
  · have h1 : (r ^ n) ^ 2 ≤ 1 := pow_le_one₀ (pow_nonneg hr.1.le _) (pow_le_one₀ hr.1.le hr.2.le)
    obtain ha | ha := le_total 0 (a n)
    · exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right ha h1)
    · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg ha (sq_nonneg _))]
      exact zero_le
  · rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    have h : Tendsto (fun r : ℝ ↦ ∑ n ∈ s, ENNReal.ofReal (a n * (r ^ n) ^ 2)) (𝓝[<] 1)
        (𝓝 (∑ n ∈ s, ENNReal.ofReal (a n))) := by
      refine tendsto_finsetSum _ fun n _ ↦ ENNReal.tendsto_ofReal ?_
      have hcont : Continuous fun r : ℝ ↦ a n * (r ^ n) ^ 2 := by fun_prop
      simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto h ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
    exact (sum_le_tsum s).trans (le_iSup₂ (f := fun r (_ : r ∈ Ioo (0 : ℝ) 1) ↦
      ∑' n, ENNReal.ofReal (a n * (r ^ n) ^ 2)) r hr)

/-- `‖f‖_{H²}² = ∑ |a_n|²`. -/
theorem hardyNorm_two_sq_eq_tsum (hf : DifferentiableOn ℂ f (ball 0 1)) :
    hardyNorm 2 f ^ (2 : ℝ) = ∑' n, ENNReal.ofReal (‖taylorCoeff f n‖ ^ 2) := by
  have h : hardyNorm 2 f ^ (2 : ℝ) = ⨆ r ∈ Ioo (0 : ℝ) 1,
      eLpNorm (fun t : UnitAddCircle ↦ f (r * toCircle t)) 2 haarAddCircle ^ (2 : ℝ) := by
    simp only [hardyNorm, ← ENNReal.orderIsoRpow_apply 2 two_pos, OrderIso.map_iSup]
  rw [h, ← iSup_tsum_mul_pow]
  exact iSup_congr fun r ↦ iSup_congr fun hr ↦ eLpNorm_two_circle_sq hf hr

/-- `‖f‖_{H²} = (∑ |a_n|²)^{1/2}`. -/
theorem hardyNorm_two_eq_tsum (hf : DifferentiableOn ℂ f (ball 0 1)) :
    hardyNorm 2 f = (∑' n, ENNReal.ofReal (‖taylorCoeff f n‖ ^ 2)) ^ (1 / 2 : ℝ) := by
  rw [← hardyNorm_two_sq_eq_tsum hf, ← ENNReal.rpow_mul]
  norm_num

/-- `‖f‖_{H²}² = ∑ |a_n|²`; this is the case `p = 2` of (3), where `c_1(n) = 1`. -/
theorem coeffNorm_one_eq_hardyNorm (hf : DifferentiableOn ℂ f (ball 0 1)) :
    coeffNorm 1 f = hardyNorm 2 f := by
  simp only [hardyNorm_two_eq_tsum hf, coeffNorm, binomCoeff_one, div_one]

/-- The point evaluations of `H²`: `|f(z)|² (1 - |z|²) ≤ ‖f‖²`. -/
theorem norm_sq_mul_le (hf : MemHardy 2 f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ^ 2 * (1 - ‖z‖ ^ 2) ≤ (hardyNorm 2 f).toReal ^ 2 := by
  have hsq := hardyNorm_two_sq_eq_tsum hf.differentiableOn
  have hfin : ∑' n, ENNReal.ofReal (‖taylorCoeff f n‖ ^ 2) ≠ ∞ :=
    hsq ▸ ENNReal.rpow_ne_top_of_nonneg zero_le_two hf.hardyNorm_lt_top.ne
  have hsa : Summable fun n ↦ ‖taylorCoeff f n‖ ^ 2 :=
    (ENNReal.summable_toReal hfin).congr fun n ↦ ENNReal.toReal_ofReal (sq_nonneg _)
  have hA : (hardyNorm 2 f).toReal ^ 2 = ∑' n, ‖taylorCoeff f n‖ ^ 2 := by
    rw [← Real.rpow_two, ENNReal.toReal_rpow, hsq,
      ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ sq_nonneg _) hsa,
      ENNReal.toReal_ofReal (tsum_nonneg fun n ↦ sq_nonneg _)]
  have hz1 : ‖z‖ ^ 2 < 1 := by
    have : ‖z‖ < 1 := by simpa using hz
    exact pow_lt_one₀ (norm_nonneg _) this two_ne_zero
  have hgeo : HasSum (fun n ↦ (‖z‖ ^ n) ^ 2) (1 - ‖z‖ ^ 2)⁻¹ := by
    refine (hasSum_geometric_of_lt_one (sq_nonneg _) hz1).congr_fun fun n ↦ ?_
    rw [← pow_mul, ← pow_mul, mul_comm]
  have hrp : Real.HolderConjugate 2 2 := Real.HolderConjugate.two_two
  obtain ⟨hsm, hle⟩ := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg hrp
    (f := fun n ↦ ‖taylorCoeff f n‖) (g := fun n ↦ ‖z‖ ^ n) (fun _ ↦ norm_nonneg _)
    (fun _ ↦ by positivity) (by simpa only [Real.rpow_two] using hsa)
    (by simpa only [Real.rpow_two] using hgeo.summable)
  simp only [Real.rpow_two, hgeo.tsum_eq, ← Real.sqrt_eq_rpow, ← hA] at hle
  have hfz : ‖f z‖ ≤ ∑' n, ‖taylorCoeff f n‖ * ‖z‖ ^ n := by
    have h := hasSum_taylorCoeff hf.differentiableOn hz
    have e : (fun n ↦ ‖taylorCoeff f n * z ^ n‖) = fun n ↦ ‖taylorCoeff f n‖ * ‖z‖ ^ n := by
      funext n
      rw [norm_mul, norm_pow]
    rw [← h.tsum_eq, ← e]
    exact norm_tsum_le_tsum_norm (e ▸ hsm)
  have h1 : 0 < 1 - ‖z‖ ^ 2 := by linarith
  rw [Real.sqrt_sq ENNReal.toReal_nonneg] at hle
  have h4 := pow_le_pow_left₀ (norm_nonneg _) (hfz.trans hle) 2
  rw [mul_pow, Real.sq_sqrt (inv_nonneg.2 h1.le), ← div_eq_mul_inv, le_div_iff₀ h1] at h4
  exact h4

/-- The Taylor polynomial of `f` with the terms of degree `< N`. -/
noncomputable def taylorPoly (f : ℂ → ℂ) (N : ℕ) : Polynomial ℂ :=
  ∑ n ∈ Finset.range N, Polynomial.C (taylorCoeff f n) * Polynomial.X ^ n

/-- The coefficients of the Taylor polynomial. -/
private lemma coeff_taylorPoly (f : ℂ → ℂ) (N n : ℕ) :
    (taylorPoly f N).coeff n = if n < N then taylorCoeff f n else 0 := by
  simp [taylorPoly]

/-- The Taylor polynomials do not increase the `H²` norm. -/
theorem hardyNorm_taylorPoly_le (hf : DifferentiableOn ℂ f (ball 0 1)) (N : ℕ) :
    hardyNorm 2 (fun z ↦ (taylorPoly f N).eval z) ≤ hardyNorm 2 f := by
  rw [hardyNorm_two_eq_tsum hf, hardyNorm_two_eq_tsum (taylorPoly f N).differentiableOn]
  refine ENNReal.rpow_le_rpow (_root_.tsum_le_tsum fun n ↦ ?_) (by norm_num)
  rw [taylorCoeff_eval, coeff_taylorPoly]
  split_ifs <;> simp

/-- The norm of the difference of `f` and its Taylor polynomial is a tail of the series. -/
private lemma hardyNorm_sub_taylorPoly (hf : DifferentiableOn ℂ f (ball 0 1)) (N : ℕ) :
    hardyNorm 2 (fun z ↦ f z - (taylorPoly f N).eval z) =
      (∑' k, ENNReal.ofReal (‖taylorCoeff f (k + N)‖ ^ 2)) ^ (1 / 2 : ℝ) := by
  have hc : ∀ n, taylorCoeff (fun z ↦ f z - (taylorPoly f N).eval z) n =
      if n < N then 0 else taylorCoeff f n := by
    refine taylorCoeff_eq_of_hasSum fun z hz ↦
      ((hasSum_taylorCoeff hf hz).sub (hasSum_coeff_mul_pow _ z)).congr_fun fun m ↦ ?_
    rw [coeff_taylorPoly]
    split_ifs <;> ring
  have hd : DifferentiableOn ℂ (fun z ↦ f z - (taylorPoly f N).eval z) (ball 0 1) :=
    hf.sub (taylorPoly f N).differentiableOn
  rw [hardyNorm_two_eq_tsum hd,
    ← Summable.sum_add_tsum_nat_add' (k := N) CompleteLattice.summable, Finset.sum_eq_zero,
    zero_add]
  · simp only [hc, ite_eq_right (not_lt.2 (Nat.le_add_left N _))]
  · intro n hn
    simp [hc, Finset.mem_range.1 hn]

/-- The difference of `f ∈ H²` and its Taylor polynomial is in `H²`. -/
theorem memHardy_sub_taylorPoly (hf : MemHardy 2 f) (N : ℕ) :
    MemHardy 2 (fun z ↦ f z - (taylorPoly f N).eval z) := by
  refine ⟨hf.differentiableOn.sub (taylorPoly f N).differentiableOn,
    lt_of_le_of_lt ?_ hf.hardyNorm_lt_top⟩
  rw [hardyNorm_sub_taylorPoly hf.differentiableOn, hardyNorm_two_eq_tsum hf.differentiableOn]
  exact ENNReal.rpow_le_rpow (tsum_comp_le_tsum_of_injective (add_left_injective N)
    fun n ↦ ENNReal.ofReal (‖taylorCoeff f n‖ ^ 2)) (by norm_num)

/-- The Taylor polynomials of `f ∈ H²` converge to `f` in `H²`. -/
theorem tendsto_hardyNorm_sub_taylorPoly (hf : MemHardy 2 f) :
    Tendsto (fun N ↦ hardyNorm 2 (fun z ↦ f z - (taylorPoly f N).eval z)) atTop (𝓝 0) := by
  have hfin : ∑' n, ENNReal.ofReal (‖taylorCoeff f n‖ ^ 2) ≠ ∞ :=
    hardyNorm_two_sq_eq_tsum hf.differentiableOn ▸
      ENNReal.rpow_ne_top_of_nonneg zero_le_two hf.hardyNorm_lt_top.ne
  simp only [hardyNorm_sub_taylorPoly hf.differentiableOn]
  have h := (ENNReal.tendsto_sum_nat_add _ hfin).ennrpow_const (1 / 2 : ℝ)
  rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at h

end ContractiveHardy
