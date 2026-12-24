/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ContractiveHardy.WeakType.Maximal
public import ContractiveHardy.Interpolation
import ContractiveHardy.Moebius

/-!
# Theorem 6 and Conjecture 2

The formula (12) for `U_f`, the estimate (14) of the measure of the superlevel sets
`{|f(z)|² (1 - |z|²) > l}`, the weak type inequality of Theorem 6 and its consequences: the
inequalities of Hardy and Littlewood with a constant, and the implications between the conjectures.

## Implementation notes

* In (14) the paper assumes, without loss of generality, that `|f(z)|² (1 - |z|²)` is largest at the
  origin. The argument on each ray does not use it.
* For (15) the Möbius invariance (`exists_max_at_zero`) is used: if the maximum is at the origin,
  then the superlevel set is empty when `l` is not smaller than `|f(0)|²`.
-/

open MeasureTheory Metric Set Filter Topology AddCircle
open scoped ENNReal NNReal Real
open TauCeti (one_sub_sq_norm_pos_of_norm_lt_one)

public section

namespace ContractiveHardy

variable {f : ℂ → ℂ} {α : ℝ}

/-- `|f(z)|² (1 - |z|²)` tends to `0` at the boundary for `f ∈ H²`. -/
theorem exists_radius_norm_sq_mul_lt (hf : MemHardy 2 f) {ε : ℝ} (hε : 0 < ε) :
    ∃ r ∈ Ioo (0 : ℝ) 1, ∀ z ∈ ball (0 : ℂ) 1, r ≤ ‖z‖ → ‖f z‖ ^ 2 * (1 - ‖z‖ ^ 2) < ε := by
  have hδ : (0 : ℝ≥0∞) < ENNReal.ofReal (√(ε / 4)) :=
    ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 (by positivity))
  obtain ⟨N, hN⟩ := ((tendsto_hardyNorm_sub_taylorPoly hf).eventually_lt_const hδ).exists
  have hg := memHardy_sub_taylorPoly hf N
  have hsmall : (hardyNorm 2 (fun z ↦ f z - (taylorPoly f N).eval z)).toReal ^ 2 ≤ ε / 4 := by
    have h := ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg _) hN.le
    calc _ ≤ √(ε / 4) ^ 2 := pow_le_pow_left₀ ENNReal.toReal_nonneg h 2
      _ = ε / 4 := Real.sq_sqrt (by positivity)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (taylorPoly f N).continuous.continuousOn
  have : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  set δ : ℝ := min (1 / 2) (ε / (16 * (M ^ 2 + 1)))
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  refine ⟨1 - δ, ⟨by linarith, by linarith⟩, fun z hz hrz ↦ ?_⟩
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have hw : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h1 := (norm_sq_mul_le hg hz).trans hsmall
  have h2 : ‖(taylorPoly f N).eval z‖ ^ 2 * (1 - ‖z‖ ^ 2) ≤ ε / 8 := by
    have hq : ‖(taylorPoly f N).eval z‖ ≤ M := hM z (ball_subset_closedBall hz)
    have hw' : 1 - ‖z‖ ^ 2 ≤ 2 * δ := by nlinarith [norm_nonneg z]
    have hδ2 : δ * (16 * (M ^ 2 + 1)) ≤ ε :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    calc _ ≤ M ^ 2 * (2 * δ) := by gcongr
      _ ≤ ε / 8 := by nlinarith
  have htri : ‖f z‖ ≤ ‖f z - (taylorPoly f N).eval z‖ + ‖(taylorPoly f N).eval z‖ := by
    simpa using norm_add_le (f z - (taylorPoly f N).eval z) ((taylorPoly f N).eval z)
  have h3 : ‖f z‖ ^ 2 ≤ 2 * ‖f z - (taylorPoly f N).eval z‖ ^ 2 +
      2 * ‖(taylorPoly f N).eval z‖ ^ 2 := by
    nlinarith [norm_nonneg (f z), sq_nonneg (‖f z - (taylorPoly f N).eval z‖ -
      ‖(taylorPoly f N).eval z‖)]
  have h4 := mul_le_mul_of_nonneg_right h3 hw
  linarith

/-- The superlevel sets are open. -/
theorem isOpen_superlevel (hf : DifferentiableOn ℂ f (ball 0 1)) (l : ℝ) :
    IsOpen (superlevel f l) := by
  have h : ContinuousOn (fun z ↦ ‖f z‖ ^ 2 * (1 - ‖z‖ ^ 2)) (ball 0 1) :=
    (hf.continuousOn.norm.pow 2).mul (by fun_prop)
  exact h.isOpen_inter_preimage isOpen_ball isOpen_Ioi

/-- The superlevel sets are empty above `‖f‖² = 1`. -/
private lemma superlevel_eq_empty (hf : MemHardy 2 f) (hf1 : hardyNorm 2 f = 1) {l : ℝ}
    (hl : 1 ≤ l) : superlevel f l = ∅ := by
  refine eq_empty_of_forall_notMem fun z hz ↦ ?_
  have h := norm_sq_mul_le hf hz.1
  rw [hf1] at h
  simp only [ENNReal.toReal_one, one_pow] at h
  exact absurd (hz.2.trans_le h) (not_lt.2 hl)

/-- `|f(z)|² (1 - |z|²) ≥ 0` in the disc. -/
theorem norm_sq_mul_nonneg (f : ℂ → ℂ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 ≤ ‖f z‖ ^ 2 * (1 - ‖z‖ ^ 2) :=
  mul_nonneg (sq_nonneg _) (one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.1 hz)).le

/-- `|f(z)|² (1 - |z|²) > 0` in the disc where `f` does not vanish. -/
theorem norm_sq_mul_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (h : f z ≠ 0) :
    0 < ‖f z‖ ^ 2 * (1 - ‖z‖ ^ 2) :=
  mul_pos (pow_pos (norm_pos_iff.2 h) 2)
    (one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.1 hz))

/-- An upper bound of `|f(z)|² (1 - |z|²)` is positive, unless `f` is zero. -/
theorem pos_of_forall_norm_sq_mul_le (hf0 : ¬ EqOn f 0 (ball 0 1)) {M : ℝ}
    (h : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ^ 2 * (1 - ‖z‖ ^ 2) ≤ M) : 0 < M := by
  by_contra! hM
  exact hf0 fun z hz ↦ by_contra fun h0 ↦ (norm_sq_mul_pos hz h0).not_ge ((h z hz).trans hM)

/-- The integrand of (11) is a power of `|f(z)|² (1 - |z|²)`. -/
theorem rpow_mul_rpow_eq (f : ℂ → ℂ) (α : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ^ (2 * α) * (1 - ‖z‖ ^ 2) ^ α = (‖f z‖ ^ 2 * (1 - ‖z‖ ^ 2)) ^ α := by
  rw [Real.mul_rpow (sq_nonneg _)
      (one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.1 hz)).le,
    ← Real.rpow_natCast ‖f z‖ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat]

/-- `|f(z)|² (1 - |z|²)` is measurable for the Möbius invariant measure. -/
theorem aemeasurable_norm_sq_mul (hf : DifferentiableOn ℂ f (ball 0 1)) :
    AEMeasurable (fun z ↦ ‖f z‖ ^ 2 * (1 - ‖z‖ ^ 2)) mobiusMeasure := by
  have h : ContinuousOn (fun z ↦ ‖f z‖ ^ 2 * (1 - ‖z‖ ^ 2)) (ball 0 1) :=
    (hf.continuousOn.norm.pow 2).mul (by fun_prop)
  exact restrict_ball_mobiusMeasure ▸ h.aemeasurable (μ := mobiusMeasure) measurableSet_ball

/-- The integral (11), with values in `[0, ∞]`. -/
theorem bergmanNorm_rpow_eq_lintegral (hα : 1 < α) (hf : DifferentiableOn ℂ f (ball 0 1)) :
    bergmanNorm (ENNReal.ofReal (2 * α)) α f ^ (2 * α) = ENNReal.ofReal (α - 1) *
      ∫⁻ z, ENNReal.ofReal ((‖f z‖ ^ 2 * (1 - ‖z‖ ^ 2)) ^ α) ∂mobiusMeasure := by
  have hp : 0 < 2 * α := by linarith
  rw [bergmanNorm_eq_lintegral hα hp (aestronglyMeasurable_bergmanMeasure α hf),
    ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one, restrict_ball_mobiusMeasure,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae (ae_mem_ball_mobiusMeasure.mono fun z hz ↦ ?_)
  simp only [← rpow_mul_rpow_eq f α hz, ← ENNReal.ofReal_mul (sub_nonneg.2 hα.le),
    mul_left_comm (α - 1)]

/-- The formula (12): `U_f` in distributional form. -/
theorem bergmanNorm_rpow_eq_superlevel (hα : 1 < α) (hf : MemHardy 2 f) (hf1 : hardyNorm 2 f = 1) :
    bergmanNorm (ENNReal.ofReal (2 * α)) α f ^ (2 * α) =
      ENNReal.ofReal (α * (α - 1)) *
        ∫⁻ l in Ioo (0 : ℝ) 1, ENNReal.ofReal (l ^ (α - 1)) * mobiusMeasure (superlevel f l) := by
  have hset : ∀ l : ℝ, mobiusMeasure {z | l < ‖f z‖ ^ 2 * (1 - ‖z‖ ^ 2)} =
      mobiusMeasure (superlevel f l) := fun l ↦ measure_congr <| by
    filter_upwards [ae_mem_ball_mobiusMeasure] with z hz
    exact ⟨fun h ↦ ⟨hz, h⟩, fun h ↦ h.2⟩
  have h0 : ∫⁻ l in Ici (1 : ℝ), mobiusMeasure (superlevel f l) * ENNReal.ofReal (l ^ (α - 1))
      = 0 :=
    setLIntegral_eq_zero measurableSet_Ici fun l (hl : 1 ≤ l) ↦ by
      simp [superlevel_eq_empty hf hf1 hl]
  rw [bergmanNorm_rpow_eq_lintegral hα hf.differentiableOn,
    lintegral_rpow_eq_lintegral_meas_lt_mul mobiusMeasure
      (ae_mem_ball_mobiusMeasure.mono fun z hz ↦ norm_sq_mul_nonneg f hz)
      (aemeasurable_norm_sq_mul hf.differentiableOn) (by linarith)]
  simp only [hset]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by linarith), mul_comm α,
    ← Ioo_union_Ici_eq_Ioi zero_lt_one, lintegral_union measurableSet_Ici
      ((Iio_disjoint_Ici le_rfl).mono_left Ioo_subset_Iio_self), h0, add_zero]
  simp only [mul_comm]

/-- If `f ∈ H²` is not zero, then `|f(z)|² (1 - |z|²)` has a maximum in the disc. -/
theorem exists_isMax_norm_sq_mul (hf : MemHardy 2 f) (hf0 : ¬ EqOn f 0 (ball 0 1)) :
    ∃ a ∈ ball (0 : ℂ) 1, ∀ z ∈ ball (0 : ℂ) 1,
      ‖f z‖ ^ 2 * (1 - ‖z‖ ^ 2) ≤ ‖f a‖ ^ 2 * (1 - ‖a‖ ^ 2) := by
  obtain ⟨z₁, hz₁, hfz₁⟩ : ∃ z ∈ ball (0 : ℂ) 1, f z ≠ 0 := by
    by_contra! h
    exact hf0 h
  have hz₁' := mem_ball_zero_iff.1 hz₁
  obtain ⟨r, hr, h⟩ := exists_radius_norm_sq_mul_lt hf (norm_sq_mul_pos hz₁ hfz₁)
  have hsub : closedBall (0 : ℂ) (max r ‖z₁‖) ⊆ ball 0 1 :=
    closedBall_subset_ball (max_lt hr.2 hz₁')
  have hz₁mem : z₁ ∈ closedBall (0 : ℂ) (max r ‖z₁‖) :=
    mem_closedBall_zero_iff.2 (le_max_right _ _)
  obtain ⟨a, ha, hmax⟩ := (isCompact_closedBall (0 : ℂ) (max r ‖z₁‖)).exists_isMaxOn
    ⟨z₁, hz₁mem⟩ (((hf.differentiableOn.continuousOn.mono hsub).norm.pow 2).mul
      (by fun_prop : Continuous fun z : ℂ ↦ 1 - ‖z‖ ^ 2).continuousOn)
  refine ⟨a, hsub ha, fun z hz ↦ ?_⟩
  by_cases hzr : ‖z‖ ≤ max r ‖z₁‖
  · exact hmax (mem_closedBall_zero_iff.2 hzr)
  · exact (h z hz ((le_max_left _ _).trans (not_le.1 hzr).le)).le.trans (hmax hz₁mem)

/-- **Möbius invariance**: the maximum of `|f(z)|² (1 - |z|²)` can be moved to the origin. -/
theorem exists_max_at_zero (hf : MemHardy 2 f) :
    ∃ g : ℂ → ℂ, MemHardy 2 g ∧ hardyNorm 2 g = hardyNorm 2 f ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ^ 2 * (1 - ‖z‖ ^ 2) ≤ ‖g 0‖ ^ 2) ∧
      ∀ l : ℝ, 0 < l → mobiusMeasure (superlevel g l) = mobiusMeasure (superlevel f l) := by
  by_cases hf0 : EqOn f 0 (ball 0 1)
  · refine ⟨f, hf, rfl, fun z hz ↦ ?_, fun _ _ ↦ rfl⟩
    simp [hf0 hz]
  obtain ⟨a, ha, hmax⟩ := exists_isMax_norm_sq_mul hf hf0
  have ha' := mem_ball_zero_iff.1 ha
  obtain ⟨hm, hn⟩ := hardyNorm_moebiusOp ha' hf
  refine ⟨moebiusOp a f, hm, hn, fun z hz ↦ ?_, fun l _ ↦ ?_⟩
  · have h0 := norm_sq_mul_moebiusOp ha' (mem_ball_self one_pos) f
    rw [norm_zero, zero_pow two_ne_zero, sub_zero, mul_one,
      AnalysisToolkit.discInvolution_zero_right] at h0
    rw [norm_sq_mul_moebiusOp ha' hz, h0]
    exact hmax _ (AnalysisToolkit.mapsTo_discInvolution ha' hz)
  · have h : superlevel (moebiusOp a f) l =
        ball 0 1 ∩ AnalysisToolkit.discInvolution a ⁻¹' superlevel f l := by
      ext z
      refine and_congr_right fun hz ↦ ?_
      rw [norm_sq_mul_moebiusOp ha' hz]
      exact (and_iff_right (AnalysisToolkit.mapsTo_discInvolution ha' hz)).symm
    rw [h, mobiusMeasure_preimage_discInvolution ha'
      (isOpen_superlevel hf.differentiableOn l).measurableSet]

/-- The last point of the ray of angle `t` where `|f|² (1 - r²) ≥ l`; it gives `rayMax`. -/
private lemma exists_rayRadius (hf : MemHardy 2 f) {l : ℝ} (hl : 0 < l) (t : UnitAddCircle)
    (h : ∃ r ∈ Ico (0 : ℝ) 1, l ≤ ‖f (r * toCircle t)‖ ^ 2 * (1 - r ^ 2)) :
    ∃ s ∈ Ico (0 : ℝ) 1, ‖f (s * toCircle t)‖ ^ 2 * (1 - s ^ 2) = l ∧
      (∀ r ∈ Ico (0 : ℝ) 1, l ≤ ‖f (r * toCircle t)‖ ^ 2 * (1 - r ^ 2) → r ≤ s) ∧
      rayMax f l t = ‖f (s * toCircle t)‖ ^ 2 := by
  set F : ℝ → ℝ := fun r ↦ ‖f (r * toCircle t)‖ ^ 2 * (1 - r ^ 2)
  obtain ⟨r₁, hr₁, hsmall⟩ := exists_radius_norm_sq_mul_lt hf hl
  have hlt : ∀ r ∈ Ico (0 : ℝ) 1, r₁ ≤ r → F r < l := fun r hr h1 ↦ by
    have h2 := hsmall _ (mul_toCircle_mem_ball hr t)
    rw [norm_mul_toCircle hr.1] at h2
    exact h2 h1
  have hsub : Icc (0 : ℝ) r₁ ⊆ Ico 0 1 := Icc_subset_Ico_right hr₁.2
  have hcont : ContinuousOn F (Icc 0 r₁) := by
    refine ContinuousOn.mul (ContinuousOn.pow (ContinuousOn.norm ?_) 2) (by fun_prop)
    exact hf.differentiableOn.continuousOn.comp (by fun_prop)
      fun r hr ↦ mul_toCircle_mem_ball (hsub hr) t
  have hK : IsCompact (Icc 0 r₁ ∩ F ⁻¹' Ici l) :=
    isCompact_Icc.of_isClosed_subset (hcont.preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Ici) inter_subset_left
  have hmemK : ∀ r ∈ Ico (0 : ℝ) 1, l ≤ F r → r ∈ Icc 0 r₁ ∩ F ⁻¹' Ici l := fun r hr hlr ↦
    ⟨⟨hr.1, le_of_not_gt fun h1 ↦ (hlt r hr h1.le).not_ge hlr⟩, hlr⟩
  obtain ⟨r₀, hr₀, hlr₀⟩ := h
  obtain ⟨s, hsK, hs⟩ := hK.exists_isGreatest ⟨r₀, hmemK r₀ hr₀ hlr₀⟩
  have hs01 := hsub hsK.1
  have hFs : F s = l := by
    refine le_antisymm (le_of_not_gt fun hgt ↦ ?_) hsK.2
    obtain ⟨u, hu, hFu⟩ := intermediate_value_Icc' hsK.1.2
      (hcont.mono (Icc_subset_Icc_left hsK.1.1))
      ⟨(hlt r₁ ⟨hr₁.1.le, hr₁.2⟩ le_rfl).le, hgt.le⟩
    have h1 : u ≤ s := hs ⟨⟨hsK.1.1.trans hu.1, hu.2⟩, hFu.ge⟩
    rw [le_antisymm h1 hu.1] at hFu
    exact hgt.ne' hFu
  have hmax : ∀ r ∈ Ico (0 : ℝ) 1, l ≤ F r → r ≤ s := fun r hr hlr ↦ hs (hmemK r hr hlr)
  refine ⟨s, hs01, hFs, hmax, IsGreatest.csSup_eq ⟨⟨s, hs01, hFs, rfl⟩, ?_⟩⟩
  rintro x ⟨r, hr, hFr, rfl⟩
  have hrs := hmax r hr hFr.ge
  have hpos : ∀ u ∈ Ico (0 : ℝ) 1, 0 < 1 - u ^ 2 := fun u hu ↦ by nlinarith [hu.1, hu.2]
  have hx : ∀ u, 0 < 1 - u ^ 2 → F u = l → ‖f (u * toCircle t)‖ ^ 2 = l / (1 - u ^ 2) :=
    fun u hu h ↦ by rw [eq_div_iff hu.ne']; exact h
  rw [hx r (hpos r hr) hFr, hx s (hpos s hs01) hFs]
  have := hpos s hs01
  gcongr
  exact hr.1

/-- If `|f|² (1 - r²) < l` on the whole ray, then `rayMax` is the supremum of the empty set. -/
private lemma rayMax_eq_zero {l : ℝ} {t : UnitAddCircle}
    (h : ¬ ∃ r ∈ Ico (0 : ℝ) 1, l ≤ ‖f (r * toCircle t)‖ ^ 2 * (1 - r ^ 2)) :
    rayMax f l t = 0 := by
  have h0 : {x : ℝ | ∃ r ∈ Ico (0 : ℝ) 1, ‖f (r * toCircle t)‖ ^ 2 * (1 - r ^ 2) = l ∧
      x = ‖f (r * toCircle t)‖ ^ 2} = ∅ :=
    eq_empty_of_forall_notMem fun _ ⟨r, hr, he, _⟩ ↦ h ⟨r, hr, he.ge⟩
  rw [rayMax, h0, Real.sSup_empty]

/-- `∫₀^s 2r (1 - r²)⁻² dr = 1 / (1 - s²) - 1`. -/
theorem lintegral_Ioc_radial {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    ∫⁻ r in Ioc 0 s, ENNReal.ofReal (2 * r / (1 - r ^ 2) ^ 2) =
      ENNReal.ofReal (1 / (1 - s ^ 2) - 1) := by
  have hpos : ∀ r ∈ uIcc 0 s, 0 < 1 - r ^ 2 := fun r hr ↦ by
    rw [uIcc_of_le hs.1] at hr
    nlinarith [hr.1, hr.2.trans_lt hs.2]
  have hcont : ContinuousOn (fun r : ℝ ↦ 2 * r / (1 - r ^ 2) ^ 2) (uIcc 0 s) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr ↦ pow_ne_zero 2 (hpos r hr).ne'
  have hderiv : ∀ r ∈ uIcc 0 s,
      HasDerivAt (fun r : ℝ ↦ (1 - r ^ 2)⁻¹) (2 * r / (1 - r ^ 2) ^ 2) r := fun r hr ↦ by
    have h := (((hasDerivAt_pow 2 r).const_sub 1).inv (hpos r hr).ne')
    refine h.congr_deriv ?_
    simp
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [intervalIntegral.integral_of_le hs.1] at h
  rw [← ofReal_integral_eq_lintegral_ofReal, h]
  · simp
  · have := (hcont.intervalIntegrable (μ := volume)).1
    exact this
  · exact ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦
      div_nonneg (by linarith [hr.1]) (sq_nonneg _)

/-- The inequality (14), with `-1` on the other side. The paper assumes, without loss of generality,
that `|f(z)|² (1 - |z|²)` is largest at `0`; this is not needed here. -/
theorem measure_superlevel_add_one_le (hf : MemHardy 2 f) {l : ℝ} (hl : 0 < l)
    (hl0 : l < ‖f 0‖ ^ 2) :
    mobiusMeasure (superlevel f l) + 1 ≤
      ENNReal.ofReal (1 / l) * ∫⁻ t, ENNReal.ofReal (rayMax f l t) ∂haarAddCircle := by
  set E := superlevel f l
  have hEm : MeasurableSet E := (isOpen_superlevel hf.differentiableOn l).measurableSet
  set w : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (2 * r / (1 - r ^ 2) ^ 2)
  have hray : ∀ t : UnitAddCircle,
      (∫⁻ r in Ioo (0 : ℝ) 1, w r * E.indicator 1 ((r : ℂ) * toCircle t)) + 1 ≤
        ENNReal.ofReal (1 / l) * ENNReal.ofReal (rayMax f l t) := fun t ↦ by
    have h0 : ∃ r ∈ Ico (0 : ℝ) 1, l ≤ ‖f (r * toCircle t)‖ ^ 2 * (1 - r ^ 2) :=
      ⟨0, ⟨le_rfl, one_pos⟩, by simpa using hl0.le⟩
    obtain ⟨s, hs, hFs, hmax, hrm⟩ := exists_rayRadius hf hl t h0
    have hs2 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have hle : ∫⁻ r in Ioo (0 : ℝ) 1, w r * E.indicator 1 ((r : ℂ) * toCircle t) ≤
        ∫⁻ r in Ioc 0 s, w r := by
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioc]
      refine lintegral_mono fun r ↦ ?_
      by_cases hr : r ∈ Ioo (0 : ℝ) 1
      swap
      · simp [indicator_of_notMem hr]
      by_cases hrE : (r : ℂ) * toCircle t ∈ E
      swap
      · rw [indicator_of_mem hr]
        simp only [indicator_of_notMem hrE, mul_zero]
        exact zero_le
      have h1 := hrE.2
      rw [norm_mul_toCircle hr.1.le] at h1
      have h2 : r ∈ Ioc 0 s := ⟨hr.1, hmax r ⟨hr.1.le, hr.2⟩ h1.le⟩
      rw [indicator_of_mem hr, indicator_of_mem h2]
      simp [indicator_of_mem hrE]
    have hval : 1 / (1 - s ^ 2) = 1 / l * rayMax f l t := by
      rw [hrm]
      field_simp
      linear_combination -hFs
    have h1 : 1 ≤ 1 / (1 - s ^ 2) := by
      rw [le_div_iff₀ hs2]
      nlinarith [hs.1]
    refine (add_le_add_left (hle.trans_eq (lintegral_Ioc_radial hs)) 1).trans_eq ?_
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by linarith) zero_le_one,
      ← ENNReal.ofReal_mul (by positivity), ← hval]
    simp
  calc mobiusMeasure E + 1
      = ∫⁻ t : UnitAddCircle, ((∫⁻ r in Ioo (0 : ℝ) 1,
          w r * E.indicator 1 ((r : ℂ) * toCircle t)) + 1) ∂haarAddCircle := by
        rw [mobiusMeasure_eq_lintegral_ray hEm, lintegral_add_right _ measurable_const]
        simp [w]
    _ ≤ ∫⁻ t, ENNReal.ofReal (1 / l) * ENNReal.ofReal (rayMax f l t) ∂haarAddCircle :=
        lintegral_mono hray
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- `rayMax` is bounded by the radial maximal function. -/
private lemma ofReal_rayMax_le (hf : MemHardy 2 f) {l : ℝ} (hl : 0 < l) (t : UnitAddCircle) :
    ENNReal.ofReal (rayMax f l t) ≤ (⨆ r ∈ Ico (0 : ℝ) 1, ‖f (r * toCircle t)‖ₑ) ^ 2 := by
  by_cases h : ∃ r ∈ Ico (0 : ℝ) 1, l ≤ ‖f (r * toCircle t)‖ ^ 2 * (1 - r ^ 2)
  swap
  · simp [rayMax_eq_zero h]
  obtain ⟨s, hs, -, -, hrm⟩ := exists_rayRadius hf hl t h
  rw [hrm, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  gcongr
  exact le_iSup₂ (f := fun r (_ : r ∈ Ico (0 : ℝ) 1) ↦ ‖f (r * toCircle t)‖ₑ) s hs

/-- The superlevel set is empty above `|f(0)|²`, if the maximum is at `0`. -/
private lemma superlevel_eq_empty_of_max {g : ℂ → ℂ}
    (hmax : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ^ 2 * (1 - ‖z‖ ^ 2) ≤ ‖g 0‖ ^ 2) {l : ℝ}
    (hl : ‖g 0‖ ^ 2 ≤ l) : superlevel g l = ∅ :=
  eq_empty_of_forall_notMem fun z hz ↦ (hz.2.trans_le (hmax z hz.1)).not_ge hl

/-- The estimate (15). -/
private lemma exists_measure_superlevel_add_one_le :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ g : ℂ → ℂ, MemHardy 2 g → hardyNorm 2 g = 1 →
      (∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ^ 2 * (1 - ‖z‖ ^ 2) ≤ ‖g 0‖ ^ 2) →
      ∀ l : ℝ, 0 < l → mobiusMeasure (superlevel g l) ≤ ENNReal.ofReal (C / l - 1) := by
  obtain ⟨C₀, hC₀⟩ := exists_lintegral_radial_max_le
  refine ⟨max C₀ 1, le_max_right _ _, fun g hg hg1 hmax l hl ↦ ?_⟩
  obtain h0 | h0 := le_or_gt (‖g 0‖ ^ 2) l
  · simp [superlevel_eq_empty_of_max hmax h0]
  have h1 : ∫⁻ t, ENNReal.ofReal (rayMax g l t) ∂haarAddCircle ≤
      ENNReal.ofReal (max C₀ 1) := by
    refine (lintegral_mono (ofReal_rayMax_le hg hl)).trans ((hC₀ g hg).trans ?_)
    rw [hg1, one_pow, mul_one, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have h2 := (measure_superlevel_add_one_le hg hl h0).trans (mul_le_mul_right h1 _)
  rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_eq_div] at h2
  rw [ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_one]
  exact ENNReal.le_sub_of_add_le_right ENNReal.one_ne_top h2

/-- Lemma 4 and Chebyshev's inequality in (12): the estimate of the superlevel sets by `U_g(k)`. -/
private lemma mul_measure_superlevel_le {g : ℂ → ℂ} (hg : MemHardy 2 g) (hg1 : hardyNorm 2 g = 1)
    {k l : ℝ} (hk : 2 ≤ k) (hl : l ∈ Ioo (0 : ℝ) 1) :
    ENNReal.ofReal ((k - 1) * l ^ k) * mobiusMeasure (superlevel g l) ≤
      ENNReal.ofReal (2 / (Real.exp 1 * Real.log 2)) := by
  have hk1 : 1 < k := by linarith
  have hk0 : 0 < k := by linarith
  have hic := (interpConst_pos hk).le
  have hI : ENNReal.ofReal (k * (k - 1)) * ∫⁻ s in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (s ^ (k - 1)) * mobiusMeasure (superlevel g s) ≤
        ENNReal.ofReal (2 / (Real.exp 1 * Real.log 2)) := by
    rw [← bergmanNorm_rpow_eq_superlevel hk1 hg hg1]
    have h := lemma4 hk hg
    rw [hg1, mul_one] at h
    refine (ENNReal.rpow_le_rpow h (by positivity)).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hic _) (by positivity),
      ← Real.rpow_mul hic, one_div_mul_cancel (by positivity), Real.rpow_one]
    exact ENNReal.ofReal_le_ofReal (interpConst_le hk)
  have hpow : ∫⁻ s in Ioc (0 : ℝ) l, ENNReal.ofReal (s ^ (k - 1)) =
      ENNReal.ofReal (l ^ k / k) := by
    have hint : IntervalIntegrable (fun s : ℝ ↦ s ^ (k - 1)) volume 0 l :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    rw [← ofReal_integral_eq_lintegral_ofReal hint.1 (ae_restrict_of_forall_mem
      measurableSet_Ioc fun s hs ↦ Real.rpow_nonneg hs.1.le _),
      ← intervalIntegral.integral_of_le hl.1.le, integral_rpow (Or.inl (by linarith)),
      sub_add_cancel, Real.zero_rpow hk0.ne', sub_zero]
  have hmono : ENNReal.ofReal (l ^ k / k) * mobiusMeasure (superlevel g l) ≤
      ∫⁻ s in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (s ^ (k - 1)) * mobiusMeasure (superlevel g s) := by
    rw [← hpow, ← lintegral_mul_const _ (by fun_prop)]
    refine (setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ?_).trans
      (lintegral_mono_set (Ioc_subset_Ioo_right hl.2))
    gcongr
    exact fun z hz ↦ ⟨hz.1, hs.2.trans_lt hz.2⟩
  refine le_trans (le_of_eq ?_) ((mul_le_mul_right hmono _).trans hI)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by nlinarith)]
  congr 2
  field_simp

/-- For `k = 1 + 1 / |log l|`, `1 / e ≤ l < 1`, the constant `(k - 1) l^k` of the previous
inequality is at least `1 / (e² (1 / l - 1))`. -/
private lemma one_le_mul_rpow_mul {l : ℝ} (hl : Real.exp (-1) ≤ l) (hl1 : l < 1) :
    1 ≤ 1 / (-Real.log l) * l ^ (1 + 1 / (-Real.log l)) * (Real.exp 1 ^ 2 * (1 / l - 1)) := by
  have hl0 : 0 < l := (Real.exp_pos _).trans_le hl
  have hlog : 0 < -Real.log l := neg_pos.2 (Real.log_neg hl0 hl1)
  have hlk : l ^ (1 + 1 / (-Real.log l)) = l * Real.exp (-1) := by
    rw [Real.rpow_add hl0, Real.rpow_one, Real.rpow_def_of_pos hl0 (1 / -Real.log l)]
    congr 2
    have := (neg_pos.1 hlog).ne
    field_simp
  have h5 : -Real.log l ≤ 1 / l - 1 := by
    have := Real.log_le_sub_one_of_pos (inv_pos.2 hl0)
    rwa [Real.log_inv, inv_eq_one_div] at this
  have he : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h7 : 1 ≤ l * Real.exp 1 :=
    he.symm.trans_le (mul_le_mul_of_nonneg_right hl (Real.exp_pos 1).le)
  have h8 : 1 ≤ (1 / l - 1) / (-Real.log l) := by rwa [le_div_iff₀ hlog, one_mul]
  refine (one_le_mul_of_one_le_of_one_le h7 h8).trans_eq ?_
  rw [hlk]
  linear_combination -(l * Real.exp 1 * (1 / l - 1) / (-Real.log l)) * he

/-- The estimate of Theorem 6 for `l` near `1`, from Lemma 4. -/
private lemma measure_superlevel_le_of_exp_le {g : ℂ → ℂ} (hg : MemHardy 2 g)
    (hg1 : hardyNorm 2 g = 1) {l : ℝ} (hl : Real.exp (-1) ≤ l) (hl1 : l < 1) :
    mobiusMeasure (superlevel g l) ≤
      ENNReal.ofReal (2 / (Real.exp 1 * Real.log 2) * Real.exp 1 ^ 2 * (1 / l - 1)) := by
  have hl0 : 0 < l := (Real.exp_pos _).trans_le hl
  have hlog : 0 < -Real.log l := neg_pos.2 (Real.log_neg hl0 hl1)
  have hk2 : 2 ≤ 1 + 1 / (-Real.log l) := by
    have h : 1 ≤ 1 / (-Real.log l) := by
      rw [le_div_iff₀ hlog]
      linarith [(Real.le_log_iff_exp_le hl0).2 hl]
    linarith
  have h3 := mul_measure_superlevel_le hg hg1 hk2 ⟨hl0, hl1⟩
  rw [add_sub_cancel_left] at h3
  have hc : 0 < 1 / (-Real.log l) * l ^ (1 + 1 / (-Real.log l)) :=
    mul_pos (by positivity) (Real.rpow_pos_of_pos hl0 _)
  rw [← ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top]
  refine h3.trans ?_
  rw [← ENNReal.ofReal_mul hc.le, mul_assoc (2 / _), mul_left_comm]
  exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right
    (div_nonneg two_pos.le (mul_pos (Real.exp_pos 1) (Real.log_pos one_lt_two)).le)
    (one_le_mul_rpow_mul hl hl1))

/-- **Theorem 6.** -/
theorem theorem6 : ∃ C : ℝ, ∀ f : ℂ → ℂ, MemHardy 2 f → hardyNorm 2 f = 1 →
    ∀ l ∈ Ioo (0 : ℝ) 1, mobiusMeasure (superlevel f l) ≤ ENNReal.ofReal (C * (1 / l - 1)) := by
  obtain ⟨C, hC1, hC⟩ := exists_measure_superlevel_add_one_le
  set e := Real.exp 1
  have he1 : 1 < e := Real.one_lt_exp_iff.2 one_pos
  set M : ℝ := 2 / (e * Real.log 2) * e ^ 2
  refine ⟨max (C * e / (e - 1)) M, fun f hf hf1 l hl ↦ ?_⟩
  obtain ⟨g, hg, hgn, hmax, hμ⟩ := exists_max_at_zero hf
  rw [← hμ l hl.1]
  have hl1 : 0 ≤ 1 / l - 1 := by
    rw [sub_nonneg, le_div_iff₀ hl.1, one_mul]
    exact hl.2.le
  obtain hle | hlt := le_or_gt (Real.exp (-1)) l
  · refine (measure_superlevel_le_of_exp_le hg (hgn.trans hf1) hle hl.2).trans
      (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hl1
  · refine (hC g hg (hgn.trans hf1) hmax l hl.1).trans (ENNReal.ofReal_le_ofReal ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hl1)
    have h1 : l * e < 1 := by
      have := mul_lt_mul_of_pos_right hlt (Real.exp_pos 1)
      rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
    have h2 : e - 1 ≤ e * (1 - l) := by nlinarith
    have h3 : 0 < e - 1 := by linarith
    have h4 : C * e / (e - 1) * (1 / l - 1) = C / l * (e * (1 - l) / (e - 1)) := by
      have := hl.1.ne'
      field_simp
    have h5 : 1 ≤ e * (1 - l) / (e - 1) := by rwa [le_div_iff₀ h3, one_mul]
    have h6 : 0 ≤ C / l := div_nonneg (by linarith) hl.1.le
    rw [h4]
    have := mul_le_mul_of_nonneg_left h5 h6
    linarith

/-- `∫₀¹ l^{α - 1} (1 / l - 1) dl = 1 / (α (α - 1))`. -/
private lemma lintegral_rpow_mul_inv_sub_one {α : ℝ} (hα : 1 < α) :
    ∫⁻ l in Ioo (0 : ℝ) 1, ENNReal.ofReal (l ^ (α - 1) * (1 / l - 1)) =
      ENNReal.ofReal (1 / (α * (α - 1))) := by
  have h1 : IntervalIntegrable (fun l : ℝ ↦ l ^ (α - 2)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h2 : IntervalIntegrable (fun l : ℝ ↦ l ^ (α - 1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have heq : ∀ l ∈ Ioo (0 : ℝ) 1, l ^ (α - 1) * (1 / l - 1) = l ^ (α - 2) - l ^ (α - 1) :=
    fun l hl ↦ by
      have h : l ^ (α - 1) = l ^ (α - 2) * l := by
        rw [show α - 1 = α - 2 + 1 by ring, Real.rpow_add_one hl.1.ne']
      rw [h]
      have := hl.1.ne'
      field_simp
  rw [setLIntegral_congr_fun measurableSet_Ioo fun l hl ↦ by rw [heq l hl],
    setLIntegral_congr Ioo_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal (f := fun l ↦ l ^ (α - 2) - l ^ (α - 1)) (h1.sub h2).1,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_sub h1 h2,
    integral_rpow (Or.inl (by linarith)), integral_rpow (Or.inl (by linarith))]
  · have e1 : α - 2 + 1 = α - 1 := by ring
    have e2 : α - 1 + 1 = α := by ring
    rw [e1, e2, Real.one_rpow, Real.one_rpow, Real.zero_rpow (by linarith),
      Real.zero_rpow (by linarith)]
    have : α - 1 ≠ 0 := by linarith
    have : α ≠ 0 := by linarith
    congr 1
    field_simp
    ring
  · rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun l hl ↦ ?_
    rw [Pi.zero_apply, sub_nonneg]
    exact Real.rpow_le_rpow_of_exponent_ge hl.1 hl.2.le (by linarith)

/-- A weak type estimate with the constant `K` gives (6) with `C_α = K^{1/(2α)}`, for `p = 2`. -/
private lemma hardyBergman_two_of_superlevel {K : ℝ≥0} (hK : 1 ≤ K)
    (h : ∀ g : ℂ → ℂ, MemHardy 2 g → hardyNorm 2 g = 1 → ∀ l ∈ Ioo (0 : ℝ) 1,
      mobiusMeasure (superlevel g l) ≤ ENNReal.ofReal (K * (1 / l - 1)))
    {α : ℝ} (hα : 1 ≤ α) : HardyBergman 2 α (K ^ (1 / (2 * α))) := by
  intro f hf
  have h2 : ENNReal.ofReal 2 = 2 := ENNReal.ofReal_ofNat 2
  have hC1 : (1 : ℝ≥0) ≤ K ^ (1 / (2 * α)) := NNReal.one_le_rpow hK (by positivity)
  rw [h2] at hf ⊢
  rw [div_self two_ne_zero, ENNReal.rpow_one]
  obtain rfl | hα1 := hα.eq_or_lt
  · rw [bergmanNorm_one, mul_one, h2]
    exact le_mul_of_one_le_left zero_le (by exact_mod_cast hC1)
  by_cases h0 : hardyNorm 2 f = 0
  · have hz := (hardyNorm_eq_zero_iff hf.differentiableOn two_ne_zero).1 h0
    rw [bergmanNorm_eq_zero _ _ hz]
    exact zero_le
  obtain ⟨g, hg, hg1, hfg⟩ := exists_normalized hf h0
  set N := (hardyNorm 2 f).toReal
  have : 0 < 2 * α := by linarith
  have hgb : bergmanNorm (ENNReal.ofReal (2 * α)) α g ≤ (K ^ (1 / (2 * α)) : ℝ≥0) := by
    have hpow : bergmanNorm (ENNReal.ofReal (2 * α)) α g ^ (2 * α) ≤ (K : ℝ≥0∞) := by
      rw [bergmanNorm_rpow_eq_superlevel hα1 hg hg1]
      have hI : ∫⁻ l in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (l ^ (α - 1)) * mobiusMeasure (superlevel g l) ≤
          ENNReal.ofReal K * ENNReal.ofReal (1 / (α * (α - 1))) := by
        rw [← lintegral_rpow_mul_inv_sub_one hα1,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono' measurableSet_Ioo fun l hl ↦ ?_
        refine (mul_le_mul_right (h g hg hg1 l hl) _).trans_eq ?_
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hl.1.le _),
          ← ENNReal.ofReal_mul K.coe_nonneg, mul_left_comm]
      have hαα : 0 < α * (α - 1) := by nlinarith
      refine (mul_le_mul_right hI _).trans_eq ?_
      rw [mul_left_comm, ← ENNReal.ofReal_mul hαα.le, mul_one_div_cancel hαα.ne',
        ENNReal.ofReal_one, mul_one, ENNReal.ofReal_coe_nnreal]
    rwa [ENNReal.coe_rpow_of_nonneg _ (by positivity), one_div,
      ENNReal.le_rpow_inv_iff (by positivity)]
  have hfg' : f = fun z ↦ (N : ℂ) * g z := funext hfg
  have hn : hardyNorm 2 f = ‖(N : ℂ)‖ₑ := by
    conv_lhs => rw [hfg']
    rw [hardyNorm_const_mul, hg1, mul_one]
  rw [hn, hfg', bergmanNorm_const_mul, mul_comm (_ : ℝ≥0∞) ‖(N : ℂ)‖ₑ]
  exact mul_le_mul_right hgb _

/-- Theorem 6 with a constant `≥ 1`, as an element of `ℝ≥0`. -/
private lemma exists_superlevel_bound : ∃ K : ℝ≥0, 1 ≤ K ∧ ∀ g : ℂ → ℂ, MemHardy 2 g →
    hardyNorm 2 g = 1 → ∀ l ∈ Ioo (0 : ℝ) 1,
      mobiusMeasure (superlevel g l) ≤ ENNReal.ofReal (K * (1 / l - 1)) := by
  obtain ⟨C, hC⟩ := theorem6
  refine ⟨max C.toNNReal 1, le_max_right _ _, fun g hg hg1 l hl ↦ ?_⟩
  refine (hC g hg hg1 l hl).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right ?_ ?_))
  · exact (Real.le_coe_toNNReal C).trans (NNReal.coe_le_coe.2 (le_max_left _ _))
  · rw [sub_nonneg, le_div_iff₀ hl.1, one_mul]
    exact hl.2.le

/-- The consequence `U_f(α) ≤ C` of Theorem 6: **the inequality (6) of Hardy and Littlewood** holds
for all `α ≥ 1` and `p > 0` with the same constant `C_α = C`. -/
theorem exists_hardyBergman : ∃ C : ℝ≥0, ∀ α p : ℝ, 1 ≤ α → 0 < p → HardyBergman p α C := by
  obtain ⟨K, hK, h⟩ := exists_superlevel_bound
  refine ⟨K, fun α p hα hp ↦ (hardyBergman_iff hα two_pos hp K).1 fun f hf ↦ ?_⟩
  have hle : K ^ (1 / (2 * α)) ≤ K := by
    refine (NNReal.rpow_le_rpow_of_exponent_le hK ?_).trans_eq (NNReal.rpow_one K)
    rw [div_le_one (by positivity)]
    linarith
  refine (hardyBergman_two_of_superlevel hK h hα f hf).trans ?_
  gcongr

/-- **Hardy and Littlewood**: the inequality (3) holds for `0 < p ≤ 2` with a constant. -/
theorem exists_coeffNorm_le : ∃ C : ℝ≥0, ∀ p : ℝ, 0 < p → p ≤ 2 → ∀ f : ℂ → ℂ,
    DifferentiableOn ℂ f (ball 0 1) →
      coeffNorm (2 / p) f ≤ C * hardyNorm (ENNReal.ofReal p) f := by
  obtain ⟨K, hK, h⟩ := exists_superlevel_bound
  refine ⟨K ^ (1 / 2 : ℝ), fun p hp hp2 f hf ↦ ?_⟩
  have hα : 1 ≤ 2 / p := by rwa [one_le_div hp]
  have hpp : 2 / (2 / p) = p := by field_simp
  have hC0 : K ^ (1 / 2 : ℝ) ≠ 0 :=
    (zero_lt_one.trans_le (NNReal.one_le_rpow hK (by norm_num))).ne'
  by_cases hfin : hardyNorm (ENNReal.ofReal p) f < ∞
  swap
  · rw [not_lt_top_iff.1 hfin, ENNReal.mul_top (by exact_mod_cast hC0)]
    exact le_top
  have hB := (hardyBergman_iff hα two_pos hp _).1 (hardyBergman_two_of_superlevel hK h hα)
  have h1 := (forall_coeffNorm_le_iff hα hp _).2 hB f (by rw [hpp]; exact ⟨hf, hfin⟩)
  rw [hpp] at h1
  have h2 : ((K ^ (1 / (2 * (2 / p))) : ℝ≥0) : ℝ≥0∞) ^ (2 / p) =
      ((K ^ (1 / 2 : ℝ) : ℝ≥0) : ℝ≥0∞) := by
    have h3 : 1 / (2 * (2 / p)) * (2 / p) = 1 / 2 := by field_simp
    rw [← ENNReal.coe_rpow_of_nonneg _ (by positivity), ← NNReal.rpow_mul, h3]
  rwa [h2] at h1

/-- **Conjecture 2 implies Conjecture 1.** -/
theorem conjecture1_of_conjecture2 (h : Conjecture2) : Conjecture1 := by
  intro p hp hp2
  have hα : 1 ≤ 2 / p := by rwa [one_le_div hp]
  have hpp : 2 / (2 / p) = p := by field_simp
  have hsup : ∀ g : ℂ → ℂ, MemHardy 2 g → hardyNorm 2 g = 1 → ∀ l ∈ Ioo (0 : ℝ) 1,
      mobiusMeasure (superlevel g l) ≤ ENNReal.ofReal ((1 : ℝ≥0) * (1 / l - 1)) :=
    fun g hg hg1 l hl ↦ by simpa [hg1] using h g hg l hl.1 hl.2
  have hB := hardyBergman_two_of_superlevel le_rfl hsup hα
  rw [NNReal.one_rpow] at hB
  have h1 := (conjecture1At_iff hα hp).2 ((hardyBergman_iff hα two_pos hp _).1 hB)
  rwa [hpp] at h1

/-- **An affirmative answer to Question 2 implies Conjecture 2.** -/
theorem conjecture2_of_question2 (h : Question2) : Conjecture2 := by
  intro f hf l hl _
  by_cases h0 : hardyNorm 2 f = 0
  · have hz := (hardyNorm_eq_zero_iff hf.differentiableOn two_ne_zero).1 h0
    have he : superlevel f (l * (hardyNorm 2 f).toReal ^ 2) = ∅ :=
      eq_empty_of_forall_notMem fun z hz' ↦ by
        have h := hz'.2
        simp [h0, hz hz'.1] at h
    simp [he]
  obtain ⟨g, hg, hg1, hfg⟩ := exists_normalized hf h0
  set N := (hardyNorm 2 f).toReal
  have hN0 : 0 < N := ENNReal.toReal_pos h0 hf.hardyNorm_lt_top.ne
  have he : superlevel f (l * N ^ 2) = superlevel g l := by
    ext z
    refine and_congr_right fun _ ↦ ?_
    rw [hfg z, norm_mul, Complex.norm_real, Real.norm_of_nonneg hN0.le, mul_pow, mul_assoc,
      mul_comm l]
    exact mul_lt_mul_iff_right₀ (pow_pos hN0 2)
  obtain ⟨u, hu, hun, hmax, hμ⟩ := exists_max_at_zero hg
  rw [he, ← hμ l hl]
  obtain hle | hlt := le_or_gt (‖u 0‖ ^ 2) l
  · simp [superlevel_eq_empty_of_max hmax hle]
  have h1 := h u hu hmax l hl hlt
  rw [hun, hg1, one_pow] at h1
  have h2 := (measure_superlevel_add_one_le hu hl hlt).trans (mul_le_mul_right h1 _)
  rw [mul_one] at h2
  rw [ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_one]
  exact ENNReal.le_sub_of_add_le_right ENNReal.one_ne_top h2

/-- `rayMax f l` is upper semicontinuous, hence measurable. -/
private lemma measurable_rayMax (hf : MemHardy 2 f) {l : ℝ} (hl : 0 < l) :
    Measurable (rayMax f l) := by
  refine measurable_of_Ici fun c ↦ ?_
  have hnn : ∀ t, 0 ≤ rayMax f l t := fun t ↦
    Real.sSup_nonneg fun x ⟨_, _, _, hx⟩ ↦ hx ▸ sq_nonneg _
  obtain hc | hc := le_or_gt c 0
  · have h : rayMax f l ⁻¹' Ici c = univ := eq_univ_of_forall fun t ↦ hc.trans (hnn t)
    exact h ▸ MeasurableSet.univ
  obtain ⟨r₁, hr₁, hsmall⟩ := exists_radius_norm_sq_mul_lt hf hl
  have hsub : Icc (0 : ℝ) r₁ ⊆ Ico 0 1 := Icc_subset_Ico_right hr₁.2
  set K : Set (Icc (0 : ℝ) r₁ × UnitAddCircle) :=
    {q | l ≤ ‖f ((q.1 : ℝ) * toCircle q.2)‖ ^ 2 * (1 - (q.1 : ℝ) ^ 2) ∧
      c * (1 - (q.1 : ℝ) ^ 2) ≤ l}
  have hKc : IsClosed K := by
    have hz : Continuous fun q : Icc (0 : ℝ) r₁ × UnitAddCircle ↦
        ((q.1 : ℝ) : ℂ) * (toCircle q.2 : ℂ) :=
      (Complex.continuous_ofReal.comp (continuous_subtypeVal.comp continuous_fst)).mul
        (continuous_subtypeVal.comp (continuous_toCircle.comp continuous_snd))
    have h : Continuous fun q : Icc (0 : ℝ) r₁ × UnitAddCircle ↦
        f ((q.1 : ℝ) * toCircle q.2) :=
      hf.differentiableOn.continuousOn.comp_continuous hz
        fun q ↦ mul_toCircle_mem_ball (hsub q.1.property) q.2
    have hr : Continuous fun q : Icc (0 : ℝ) r₁ × UnitAddCircle ↦ 1 - (q.1 : ℝ) ^ 2 :=
      continuous_const.sub ((continuous_subtypeVal.comp continuous_fst).pow 2)
    exact (isClosed_le continuous_const ((h.norm.pow 2).mul hr)).inter
      (isClosed_le (continuous_const.mul hr) continuous_const)
  have heq : rayMax f l ⁻¹' Ici c = Prod.snd '' K := by
    ext t
    have hval : ∀ s ∈ Ico (0 : ℝ) 1, ‖f (s * toCircle t)‖ ^ 2 * (1 - s ^ 2) = l →
        rayMax f l t = ‖f (s * toCircle t)‖ ^ 2 →
          (c ≤ rayMax f l t ↔ c * (1 - s ^ 2) ≤ l) := fun s hs hFs hrm ↦ by
      rw [hrm, ← hFs, mul_le_mul_iff_left₀ (by nlinarith [hs.1, hs.2])]
    constructor
    · intro (ht : c ≤ rayMax f l t)
      have hex : ∃ r ∈ Ico (0 : ℝ) 1, l ≤ ‖f (r * toCircle t)‖ ^ 2 * (1 - r ^ 2) := by
        by_contra h
        rw [rayMax_eq_zero h] at ht
        exact ht.not_gt hc
      obtain ⟨s, hs, hFs, -, hrm⟩ := exists_rayRadius hf hl t hex
      have hsr : s ≤ r₁ := le_of_not_gt fun h ↦ by
        have h2 := hsmall _ (mul_toCircle_mem_ball hs t)
        rw [norm_mul_toCircle hs.1] at h2
        exact (h2 h.le).ne hFs
      exact ⟨(⟨s, hs.1, hsr⟩, t), ⟨hFs.ge, (hval s hs hFs hrm).1 ht⟩, rfl⟩
    · rintro ⟨⟨⟨r, hr⟩, t'⟩, ⟨h1, h2⟩, rfl⟩
      obtain ⟨s, hs, hFs, hmax, hrm⟩ := exists_rayRadius hf hl t' ⟨r, hsub hr, h1⟩
      have hrs := hmax r (hsub hr) h1
      refine (hval s hs hFs hrm).2 ?_
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) h2
      have := hr.1
      gcongr
  rw [heq]
  exact (isClosedMap_snd_of_compactSpace K hKc).measurableSet

/-- There are points with `f ≠ 0` arbitrarily close to the end of each ray. -/
private lemma exists_ne_zero_on_ray (hf : DifferentiableOn ℂ f (ball 0 1))
    (hf0 : ¬ EqOn f 0 (ball 0 1)) (t : UnitAddCircle) {a : ℝ} (ha : a < 1) :
    ∃ r ∈ Ico (0 : ℝ) 1, a < r ∧ f (r * toCircle t) ≠ 0 := by
  by_contra! h
  set b : ℝ := (max a 0 + 1) / 2 with hb
  have hb0 : max a 0 < b := by
    have := max_lt ha one_pos
    rw [hb]
    linarith
  have hb1 : b < 1 := by
    have := max_lt ha one_pos
    rw [hb]
    linarith
  have hbI : b ∈ Ico (0 : ℝ) 1 := ⟨(le_max_right _ _).trans hb0.le, hb1⟩
  refine hf0 ((hf.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball 0 1).isPreconnected (mul_toCircle_mem_ball hbI t) ?_)
  have htend : Tendsto (fun r : ℝ ↦ (r : ℂ) * toCircle t) (𝓝[≠] b)
      (𝓝[≠] ((b : ℂ) * toCircle t)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact ((Complex.continuous_ofReal.mul continuous_const).tendsto b).mono_left
        nhdsWithin_le_nhds
    · refine eventually_nhdsWithin_of_forall fun r hr h ↦ hr ?_
      exact Complex.ofReal_injective (mul_right_cancel₀ (Circle.coe_ne_zero _) h)
  refine htend.frequently (Eventually.frequently ?_)
  refine eventually_nhdsWithin_of_eventually_nhds ?_
  filter_upwards [Ioo_mem_nhds hb0 hb1] with r hr
  exact h r ⟨(le_max_right _ _).trans hr.1.le, hr.2⟩ ((le_max_left _ _).trans_lt hr.1)

/-- The integrand of (14) tends to `|f*|²`. -/
private lemma tendsto_rayMax (hf : MemHardy 2 f) (hf0 : ¬ EqOn f 0 (ball 0 1)) {t : UnitAddCircle}
    {L : ℂ} (hL : Tendsto (fun r : ℝ ↦ f (r * toCircle t)) (𝓝[<] 1) (𝓝 L)) :
    Tendsto (fun l ↦ rayMax f l t) (𝓝[>] 0) (𝓝 (‖L‖ ^ 2)) := by
  intro V hV
  have h := (hL.norm.pow 2) hV
  rw [Filter.mem_map] at h
  obtain ⟨a, ha, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (by norm_num : (0 : ℝ) < 1)).1 h
  obtain ⟨r, hr, har, hfr⟩ := exists_ne_zero_on_ray hf.differentiableOn hf0 t ha
  have hpos : 0 < ‖f (r * toCircle t)‖ ^ 2 * (1 - r ^ 2) := by
    have h := norm_sq_mul_pos (mul_toCircle_mem_ball hr t) hfr
    rwa [norm_mul_toCircle hr.1] at h
  rw [Filter.mem_map]
  filter_upwards [Ioo_mem_nhdsGT hpos] with l hl
  obtain ⟨s, hs, -, hmax, hrm⟩ := exists_rayRadius hf hl.1 t ⟨r, hr, hl.2.le⟩
  rw [mem_preimage, hrm]
  exact hsub ⟨har.trans_le (hmax r hr hl.2.le), hs.2⟩

/-- The integral in (14) tends to `‖f‖²` as `l → 0`. -/
theorem tendsto_lintegral_rayMax (hf : MemHardy 2 f) :
    Tendsto (fun l : ℝ ↦ ∫⁻ t, ENNReal.ofReal (rayMax f l t) ∂haarAddCircle) (𝓝[>] 0)
      (𝓝 (hardyNorm 2 f ^ 2)) := by
  by_cases hf0 : EqOn f 0 (ball 0 1)
  · have h0 : hardyNorm 2 f = 0 := (hardyNorm_eq_zero_iff hf.differentiableOn two_ne_zero).2 hf0
    have h : ∀ l ∈ Ioi (0 : ℝ), ∫⁻ t, ENNReal.ofReal (rayMax f l t) ∂haarAddCircle = 0 := by
      intro l (hl : 0 < l)
      have hr : ∀ t, rayMax f l t = 0 := fun t ↦ by
        refine rayMax_eq_zero fun ⟨r, hr, h⟩ ↦ ?_
        rw [hf0 (mul_toCircle_mem_ball hr t)] at h
        simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, zero_mul] at h
        exact hl.not_ge h
      simp [hr]
    rw [h0, zero_pow two_ne_zero]
    exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun l hl ↦ (h l hl).symm)
  have h2 : ENNReal.ofReal 2 = 2 := ENNReal.ofReal_ofNat 2
  have hf2 : MemHardy (ENNReal.ofReal 2) f := by rwa [h2]
  rw [← lintegral_radialLimit_sq hf]
  refine tendsto_lintegral_filter_of_dominated_convergence
    (fun t ↦ (⨆ r ∈ Ico (0 : ℝ) 1, ‖f (r * toCircle t)‖ₑ) ^ 2) ?_ ?_ ?_ ?_
  · exact eventually_nhdsWithin_of_forall fun l hl ↦
      (measurable_rayMax hf hl).ennreal_ofReal
  · exact eventually_nhdsWithin_of_forall fun l hl ↦ .of_forall (ofReal_rayMax_le hf hl)
  · have h := lintegral_radial_max_lt_top two_pos hf2
    simp only [ENNReal.rpow_two] at h
    exact h.ne
  · filter_upwards [ae_tendsto_radialLimit two_pos hf2] with t ht
    have h := ENNReal.tendsto_ofReal (tendsto_rayMax hf hf0 ht)
    rwa [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] at h

/-- The remark after Question 2: if the integral in (14) increases with `1 / l`, then (16) holds. -/
theorem lintegral_rayMax_le_of_antitoneOn (hf : MemHardy 2 f) {b : ℝ}
    (h : AntitoneOn (fun l : ℝ ↦ ∫⁻ t, ENNReal.ofReal (rayMax f l t) ∂haarAddCircle) (Ioo 0 b))
    {l : ℝ} (hl : l ∈ Ioo 0 b) :
    ∫⁻ t, ENNReal.ofReal (rayMax f l t) ∂haarAddCircle ≤ hardyNorm 2 f ^ 2 := by
  refine ge_of_tendsto (tendsto_lintegral_rayMax hf) ?_
  filter_upwards [Ioo_mem_nhdsGT hl.1] with u hu
  exact h ⟨hu.1, hu.2.trans hl.2⟩ hl hu.2.le

end ContractiveHardy
