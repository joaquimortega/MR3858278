/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ContractiveHardy.Riesz.Basic
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.Circle.Haar
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# Contractive Riesz projections

The theorem of Marzo and Seip (`P : L^∞ → H⁴`), Lemma 8 and its consequences, interpolation, and
Theorem 9 of the paper (the exponent `4 (1 - 1 / r)` cannot be improved).

## Implementation notes

* In `marzoSeip` no normalization `‖f‖_∞ = 1` is needed.
* The contraction `L² → H²` used for interpolation follows from the same orthogonality as
  `marzoSeip`.
* In `theorem9` only the first two coefficients of `(1 - δ z)^{q/2}` are used, through
  `‖·‖_{H²}`.
-/

open MeasureTheory Metric Set Filter Topology AddCircle
open scoped ENNReal NNReal Real

public section

namespace ContractiveHardy

/-- On a circle of radius `ρ < 1` the Poisson means of `f` are `g + conj k`, where `g` is `P f`,
the functions `g` and `k` are continuous, and `g k`, `(g k)²` have mean zero. -/
private theorem exists_split {f : UnitAddCircle → ℂ} {r : ℝ≥0∞} (hr : 1 ≤ r)
    (hf : MemLp f r haarAddCircle) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    ∃ g k : UnitAddCircle → ℂ, (g = fun t ↦ rieszProj f (ρ * toCircle t)) ∧ Continuous g ∧
      Continuous k ∧ ∫ t, g t * k t ∂haarAddCircle = 0 ∧
      ∫ t, (g t * k t) ^ 2 ∂haarAddCircle = 0 ∧
      eLpNorm (fun t ↦ g t + starRingEnd ℂ (k t)) r haarAddCircle ≤ eLpNorm f r haarAddCircle := by
  obtain ⟨k, hk, hk0, hle⟩ := exists_poisson_split hr hf
  have hg := differentiableOn_rieszProj (hf.integrable hr)
  have hρ' := Ioo_subset_Ico_self hρ
  refine ⟨_, fun t ↦ k (ρ * toCircle t), rfl, continuous_comp_mul_toCircle hg.continuousOn hρ',
    continuous_comp_mul_toCircle hk.continuousOn hρ', ?_, ?_, hle ρ hρ⟩
  · simpa [hk0] using integral_comp_mul_toCircle (hg.mul hk) hρ'
  · simpa [hk0] using integral_comp_mul_toCircle ((hg.mul hk).pow 2) hρ'

/-- Orthogonality of the analytic and the antianalytic parts. -/
private theorem integral_normSq_split {g k : UnitAddCircle → ℂ} (hg : Continuous g)
    (hk : Continuous k) (h0 : ∫ t, g t * k t ∂haarAddCircle = 0) :
    ∫ t, ‖g t + starRingEnd ℂ (k t)‖ ^ 2 ∂haarAddCircle =
        ∫ t, (‖g t‖ ^ 2 + ‖k t‖ ^ 2) ∂haarAddCircle ∧
      ∫ t, ‖g t - starRingEnd ℂ (k t)‖ ^ 2 ∂haarAddCircle =
        ∫ t, (‖g t‖ ^ 2 + ‖k t‖ ^ 2) ∂haarAddCircle := by
  have hgk : Integrable (fun t ↦ g t * k t) haarAddCircle :=
    (hg.mul hk).integrable_of_compactSpace
  have hre : ∫ t, 2 * (g t * k t).re ∂haarAddCircle = 0 := by
    rw [integral_const_mul]
    have := integral_re hgk
    simp only [RCLike.re_to_complex] at this
    rw [this, h0, Complex.zero_re, mul_zero]
  have hi : Integrable (fun t ↦ ‖g t‖ ^ 2 + ‖k t‖ ^ 2) haarAddCircle :=
    ((hg.norm.pow 2).add (hk.norm.pow 2)).integrable_of_compactSpace
  have hi' : Integrable (fun t ↦ 2 * (g t * k t).re) haarAddCircle :=
    (continuous_const.mul (Complex.continuous_re.comp (hg.mul hk))).integrable_of_compactSpace
  have e1 (t : UnitAddCircle) : ‖g t + starRingEnd ℂ (k t)‖ ^ 2 =
      (‖g t‖ ^ 2 + ‖k t‖ ^ 2) + 2 * (g t * k t).re := by
    simp only [Complex.sq_norm, Complex.normSq_add, Complex.normSq_conj, Complex.conj_conj]
  have e2 (t : UnitAddCircle) : ‖g t - starRingEnd ℂ (k t)‖ ^ 2 =
      (‖g t‖ ^ 2 + ‖k t‖ ^ 2) - 2 * (g t * k t).re := by
    simp only [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_conj, Complex.conj_conj]
  simp_rw [e1, e2]
  rw [integral_add hi hi', integral_sub hi hi', hre, add_zero, sub_zero]
  exact ⟨rfl, rfl⟩

/-- The inequality of Marzo and Seip for one function with `|g + conj k| ≤ M`. -/
private theorem integral_norm_pow_four_le {g k : UnitAddCircle → ℂ} (hg : Continuous g)
    (hk : Continuous k) (h0 : ∫ t, g t * k t ∂haarAddCircle = 0)
    (h2 : ∫ t, (g t * k t) ^ 2 ∂haarAddCircle = 0) {M : ℝ}
    (hM : ∀ t, ‖g t + starRingEnd ℂ (k t)‖ ≤ M) :
    ∫ t, ‖g t‖ ^ 4 ∂haarAddCircle ≤ M ^ 4 := by
  obtain ⟨hp, hm⟩ := integral_normSq_split hg hk h0
  have hF : Continuous fun t ↦ g t + starRingEnd ℂ (k t) :=
    hg.add (Complex.continuous_conj.comp hk)
  have hsum : ∫ t, ‖g t + starRingEnd ℂ (k t)‖ ^ 2 ∂haarAddCircle ≤ M ^ 2 := by
    refine (integral_mono (hF.norm.pow 2).integrable_of_compactSpace (integrable_const (M ^ 2))
      fun t ↦ pow_le_pow_left₀ (norm_nonneg _) (hM t) 2).trans_eq ?_
    simp
  have hi4 : Integrable (fun t ↦ ‖g t‖ ^ 4 + ‖k t‖ ^ 4) haarAddCircle :=
    ((hg.norm.pow 4).add (hk.norm.pow 4)).integrable_of_compactSpace
  have hi2 : Integrable (fun t ↦ (g t * k t) ^ 2) haarAddCircle :=
    ((hg.mul hk).pow 2).integrable_of_compactSpace
  have hre : ∫ t, 2 * ((g t * k t) ^ 2).re ∂haarAddCircle = 0 := by
    rw [integral_const_mul]
    have := integral_re hi2
    simp only [RCLike.re_to_complex] at this
    rw [this, h2, Complex.zero_re, mul_zero]
  have e (t : UnitAddCircle) : ‖g t + starRingEnd ℂ (k t)‖ ^ 2 *
      ‖g t - starRingEnd ℂ (k t)‖ ^ 2 =
      (‖g t‖ ^ 4 + ‖k t‖ ^ 4) - 2 * ((g t * k t) ^ 2).re := by
    have h4 (z : ℂ) : ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 := by ring
    rw [h4, h4]
    simp only [Complex.sq_norm, Complex.normSq_apply, pow_two (g t * k t), Complex.add_re,
      Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    ring
  calc ∫ t, ‖g t‖ ^ 4 ∂haarAddCircle
      ≤ ∫ t, (‖g t‖ ^ 4 + ‖k t‖ ^ 4) ∂haarAddCircle :=
        integral_mono (hg.norm.pow 4).integrable_of_compactSpace hi4
          fun t ↦ le_add_of_nonneg_right (by positivity)
    _ = ∫ t, ‖g t + starRingEnd ℂ (k t)‖ ^ 2 * ‖g t - starRingEnd ℂ (k t)‖ ^ 2
          ∂haarAddCircle := by
        simp_rw [e]
        have hi' : Integrable (fun t ↦ 2 * ((g t * k t) ^ 2).re) haarAddCircle :=
          (continuous_const.mul
            (Complex.continuous_re.comp ((hg.mul hk).pow 2))).integrable_of_compactSpace
        rw [integral_sub hi4 hi', hre, sub_zero]
    _ ≤ ∫ t, M ^ 2 * ‖g t - starRingEnd ℂ (k t)‖ ^ 2 ∂haarAddCircle := by
        have hF' : Continuous fun t ↦ g t - starRingEnd ℂ (k t) :=
          hg.sub (Complex.continuous_conj.comp hk)
        refine integral_mono ((hF.norm.pow 2).mul (hF'.norm.pow 2)).integrable_of_compactSpace
          (continuous_const.mul (hF'.norm.pow 2)).integrable_of_compactSpace fun t ↦ ?_
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hM t) 2)
          (sq_nonneg _)
    _ = M ^ 2 * ∫ t, ‖g t + starRingEnd ℂ (k t)‖ ^ 2 ∂haarAddCircle := by
        rw [integral_const_mul, hm, hp]
    _ ≤ M ^ 2 * M ^ 2 := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = M ^ 4 := by ring

/-- `P : L² → H²` is contractive. -/
private theorem rieszContractive_two : RieszContractive 2 2 := by
  intro f hf
  refine iSup₂_le fun ρ hρ ↦ ?_
  obtain ⟨g, k, rfl, hg, hk, h0, -, hle⟩ := exists_split one_le_two hf hρ
  refine le_trans ?_ hle
  have hF := hg.add (Complex.continuous_conj.comp hk)
  have h2 {F : UnitAddCircle → ℂ} (hF : Continuous F) : eLpNorm F 2 haarAddCircle =
      ENNReal.ofReal ((∫ t, ‖F t‖ ^ 2 ∂haarAddCircle) ^ (2 : ℝ)⁻¹) := by
    have hm : MemLp F 2 haarAddCircle :=
      hF.memLp_of_hasCompactSupport (.of_compactSpace _)
    simpa using hm.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
  rw [h2 hg, h2 (F := fun t ↦ rieszProj f (ρ * toCircle t) + starRingEnd ℂ (k t)) hF,
    (integral_normSq_split hg hk h0).1]
  refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) ?_
    (by norm_num))
  exact integral_mono (hg.norm.pow 2).integrable_of_compactSpace
    ((hg.norm.pow 2).add (hk.norm.pow 2)).integrable_of_compactSpace
    fun t ↦ le_add_of_nonneg_right (sq_nonneg _)

/-- **The theorem of Marzo and Seip**: `P : L^∞(𝕋) → H⁴` is contractive. -/
theorem marzoSeip : RieszContractive ∞ 4 := by
  intro f hf
  refine iSup₂_le fun ρ hρ ↦ ?_
  obtain ⟨g, k, rfl, hg, hk, h0, h2, hle⟩ := exists_split le_top hf hρ
  set M := (eLpNorm f ∞ haarAddCircle).toReal with hM
  have hfin : eLpNorm f ∞ haarAddCircle ≠ ∞ := hf.eLpNorm_ne_top
  have hF := hg.add (Complex.continuous_conj.comp hk)
  have hall (t : UnitAddCircle) :
      ‖rieszProj f (ρ * toCircle t) + starRingEnd ℂ (k t)‖ ≤ M := by
    have hcl : IsClosed {t | ‖rieszProj f (ρ * toCircle t) + starRingEnd ℂ (k t)‖ ≤ M} :=
      isClosed_le hF.norm continuous_const
    refine hcl.closure_eq.subset (haarAddCircle.dense_of_ae
      (p := fun t ↦ ‖rieszProj f (ρ * toCircle t) + starRingEnd ℂ (k t)‖ ≤ M) ?_ t)
    filter_upwards [ae_le_eLpNormEssSup (μ := haarAddCircle) (f := fun t : UnitAddCircle ↦
      rieszProj f (ρ * toCircle t) + starRingEnd ℂ (k t))] with t ht
    simpa using ENNReal.toReal_mono hfin
      (ht.trans (eLpNormEssSup_le_eLpNorm_top.trans hle))
  have h4 := integral_norm_pow_four_le hg hk h0 h2 hall
  have hm : MemLp (fun t : UnitAddCircle ↦ rieszProj f (ρ * toCircle t)) 4 haarAddCircle :=
    hg.memLp_of_hasCompactSupport (.of_compactSpace _)
  rw [hm.eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.ofNat_ne_top,
    ← ENNReal.ofReal_toReal hfin, ← hM]
  refine ENNReal.ofReal_le_ofReal ?_
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  refine (Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity)
    (show _ ≤ M ^ (4 : ℝ) by
      rw [ENNReal.toReal_ofNat]
      exact_mod_cast h4) (by norm_num)).trans_eq ?_
  rw [ENNReal.toReal_ofNat, Real.rpow_rpow_inv hM0 (by norm_num)]

/-- `P : L^{4/3}(𝕋) → H¹` is contractive, (22). -/
theorem rieszContractive_four_thirds : RieszContractive (4 / 3) 1 := by
  have h : (4 : ℝ≥0∞).HolderConjugate (4 / 3) := by
    refine (ENNReal.isConjExponent_iff_eq_conjExponent (by norm_num)).2 ?_
    have e : (4 : ℝ≥0∞) - 1 = 3 := by
      rw [show (4 : ℝ≥0∞) = 3 + 1 by norm_num, ENNReal.add_sub_cancel_right ENNReal.one_ne_top]
    rw [e, show (4 : ℝ≥0∞) = 3 + 1 by norm_num, ENNReal.add_div,
      ENNReal.div_self (by norm_num) ENNReal.ofNat_ne_top, one_div]
  exact (rieszContractive_iff_conj (r := ∞) (r' := 1) (q := 4) (q' := 4 / 3)).1 marzoSeip

/-- **Lemma 8.** If Conjecture 4 holds for `r` and `q = 4 (1 - 1 / r) ≥ 1`, then it holds for `q*`.
The instance contains the condition `q ≥ 1`. -/
theorem lemma8 {r q' : ℝ≥0∞}
    [(4 * (1 - r⁻¹)).HolderConjugate q'] (h : Conjecture4At r) : Conjecture4At q' := by
  have : q'.HolderConjugate (4 * (1 - r⁻¹)) := ENNReal.HolderConjugate.symm
  have hr : 1 ≤ r := by
    by_contra hr
    have h0 : 1 - r⁻¹ = 0 := tsub_eq_zero_of_le (ENNReal.one_le_inv.2 (not_le.1 hr).le)
    exact ENNReal.HolderConjugate.ne_zero (4 * (1 - r⁻¹)) q' (by rw [h0, mul_zero])
  have hrc := ENNReal.HolderConjugate.conjExponent hr
  have h' := (rieszContractive_iff_conj (r' := ENNReal.conjExponent r) (q' := q')).1 h
  have e : 4 * (1 - q'⁻¹) = ENNReal.conjExponent r := by
    rw [ENNReal.HolderConjugate.one_sub_inv q' (4 * (1 - r⁻¹)),
      ENNReal.HolderConjugate.one_sub_inv r (ENNReal.conjExponent r),
      ENNReal.mul_inv (Or.inl four_ne_zero) (Or.inl ENNReal.ofNat_ne_top), inv_inv, ← mul_assoc,
      ENNReal.mul_inv_cancel four_ne_zero ENNReal.ofNat_ne_top, one_mul]
  rw [Conjecture4At, e]
  exact h'

/-- `1 / (4 / 3) = 1 - 1 / 4`. -/
private theorem inv_four_thirds : (4 / 3 : ℝ≥0∞)⁻¹ = 1 - 4⁻¹ := by
  rw [ENNReal.inv_div (Or.inl ENNReal.ofNat_ne_top) (Or.inl three_ne_zero),
    ENNReal.div_eq_inv_mul, mul_comm]
  refine (ENNReal.eq_sub_of_add_eq (by simp) ?_)
  rw [← add_one_mul, show (3 : ℝ≥0∞) + 1 = 4 by norm_num,
    ENNReal.mul_inv_cancel four_ne_zero ENNReal.ofNat_ne_top]

/-- Every `r ∈ [4/3, 2]` is the conjugate exponent of `4 (1 - 1 / s)` for some `s ≥ 2`. -/
private theorem exists_two_le_holderConjugate {r : ℝ≥0∞} (hr : 4 / 3 ≤ r) (hr2 : r ≤ 2) :
    ∃ s : ℝ≥0∞, 2 ≤ s ∧ (4 * (1 - s⁻¹)).HolderConjugate r := by
  have h4 : (4 : ℝ≥0∞) * 4⁻¹ = 1 :=
    ENNReal.mul_inv_cancel four_ne_zero ENNReal.ofNat_ne_top
  have h24 : (2 : ℝ≥0∞) * 4⁻¹ = 2⁻¹ := by
    refine ENNReal.eq_inv_of_mul_eq_one_left ?_
    rw [mul_right_comm, show (2 : ℝ≥0∞) * 2 = 4 by norm_num, h4]
  have hr1 : 1 ≤ r := le_trans (by
    rw [ENNReal.le_div_iff_mul_le (Or.inl three_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
    norm_num) hr
  set r' := ENNReal.conjExponent r
  have hrc : r.HolderConjugate r' := ENNReal.HolderConjugate.conjExponent hr1
  have e' : r'⁻¹ = 1 - r⁻¹ := (ENNReal.HolderConjugate.one_sub_inv r r').symm
  have hlo : 2 ≤ r' := by
    rw [← ENNReal.inv_le_inv, e', ← ENNReal.one_sub_inv_two]
    exact tsub_le_tsub_left (ENNReal.inv_le_inv.2 hr2) 1
  have hhi : r' ≤ 4 := by
    rw [← ENNReal.inv_le_inv, e']
    refine ENNReal.le_sub_of_add_le_left
      (ne_top_of_le_ne_top ENNReal.one_ne_top (ENNReal.inv_le_one.2 hr1)) ?_
    refine (add_le_add_left (ENNReal.inv_le_inv.2 hr) _).trans_eq ?_
    rw [inv_four_thirds, tsub_add_cancel_of_le (ENNReal.inv_le_one.2 (by norm_num))]
  refine ⟨(1 - r' * 4⁻¹)⁻¹, ?_, ?_⟩
  · rw [ENNReal.le_inv_iff_le_inv, ← ENNReal.one_sub_inv_two, ← h24]
    exact tsub_le_tsub_left (mul_le_mul_left hlo _) 1
  · rw [inv_inv, ENNReal.sub_sub_cancel ENNReal.one_ne_top (h4 ▸ mul_le_mul_left hhi _),
      mul_left_comm, h4, mul_one]
    exact hrc.symm

/-- Every `s ≥ 2` is the conjugate exponent of `4 (1 - 1 / r)` for some `r ∈ [4/3, 2]`. -/
private theorem exists_le_two_holderConjugate {s : ℝ≥0∞} (hs : 2 ≤ s) :
    ∃ r : ℝ≥0∞, 4 / 3 ≤ r ∧ r ≤ 2 ∧ (4 * (1 - r⁻¹)).HolderConjugate s := by
  have h2 : (4 : ℝ≥0∞) * 2⁻¹ = 2 := by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
  set s' := ENNReal.conjExponent s
  have hsc : s.HolderConjugate s' :=
    ENNReal.HolderConjugate.conjExponent (one_le_two.trans hs)
  set q := 4 * (1 - s⁻¹) with hq
  have hlo : 2 ≤ q := by
    refine h2.symm.le.trans (mul_le_mul_right ?_ 4)
    rw [← ENNReal.one_sub_inv_two]
    exact tsub_le_tsub_left (ENNReal.inv_le_inv.2 hs) 1
  have hhi : q ≤ 4 := mul_le_of_le_one_right' tsub_le_self
  set r := ENNReal.conjExponent q
  have hqc : q.HolderConjugate r := ENNReal.HolderConjugate.conjExponent (one_le_two.trans hlo)
  have e' : r⁻¹ = 1 - q⁻¹ := (ENNReal.HolderConjugate.one_sub_inv q r).symm
  refine ⟨r, ?_, ?_, ?_⟩
  · rw [← ENNReal.inv_le_inv, e', inv_four_thirds]
    exact tsub_le_tsub_left (ENNReal.inv_le_inv.2 hhi) 1
  · rw [← ENNReal.inv_le_inv, e', ← ENNReal.one_sub_inv_two]
    exact tsub_le_tsub_left (ENNReal.inv_le_inv.2 hlo) 1
  · have : r.HolderConjugate q := hqc.symm
    have er : 4 * (1 - r⁻¹) = s' := by
      rw [ENNReal.HolderConjugate.one_sub_inv r q, hq, ENNReal.HolderConjugate.one_sub_inv s s',
        ENNReal.mul_inv (Or.inl four_ne_zero) (Or.inl ENNReal.ofNat_ne_top), inv_inv, ← mul_assoc,
        ENNReal.mul_inv_cancel four_ne_zero ENNReal.ofNat_ne_top, one_mul]
    exact er ▸ hsc.symm

/-- **Lemma 8**, second part. -/
theorem lemma8_interval :
    (∀ r : ℝ≥0∞, 2 ≤ r → Conjecture4At r) ↔
      ∀ r : ℝ≥0∞, 4 / 3 ≤ r → r ≤ 2 → Conjecture4At r := by
  constructor
  · intro h r hr hr2
    obtain ⟨s, hs, _⟩ := exists_two_le_holderConjugate hr hr2
    exact lemma8 (h s hs)
  · intro h s hs
    obtain ⟨r, hr, hr2, _⟩ := exists_le_two_holderConjugate hs
    exact lemma8 (h r hr hr2)

/-- The values of the Riesz projection are bounded by the norm in `L¹(𝕋)`. -/
private theorem norm_rieszProj_le {f : UnitAddCircle → ℂ} (hf : Integrable f haarAddCircle)
    {z : ℂ} (hz : ‖z‖ < 1) :
    ‖rieszProj f z‖ ≤ (∫ t, ‖f t‖ ∂haarAddCircle) * (1 - ‖z‖)⁻¹ := by
  refine (hasSum_rieszProj hf hz).norm_le_of_bounded
    ((hasSum_geometric_of_lt_one (norm_nonneg z) hz).mul_left _) fun n ↦ ?_
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (norm_fourierCoeff_le hf n) (by positivity)

/-- The Riesz projections of a sequence that converges in `L¹(𝕋)` converge pointwise in the disc. -/
private theorem tendsto_rieszProj {f : UnitAddCircle → ℂ} {φ : ℕ → UnitAddCircle → ℂ}
    (hf : Integrable f haarAddCircle) (hφ : ∀ n, Integrable (φ n) haarAddCircle)
    (h : Tendsto (fun n ↦ eLpNorm (f - φ n) 1 haarAddCircle) atTop (𝓝 0)) {z : ℂ}
    (hz : ‖z‖ < 1) : Tendsto (fun n ↦ rieszProj (φ n) z) atTop (𝓝 (rieszProj f z)) := by
  have h1 : Tendsto (fun n ↦ ∫ t, ‖(f - φ n) t‖ ∂haarAddCircle) atTop (𝓝 0) := by
    refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).congr fun n ↦ ?_
    rw [Function.comp_apply, (hf.sub (hφ n)).eLpNorm_one_eq_ofReal_integral_norm,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  have h2 := h1.mul_const (1 - ‖z‖)⁻¹
  rw [zero_mul] at h2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h2
  have hd : Integrable (f - φ n) haarAddCircle := hf.sub (hφ n)
  have e := rieszProj_add hd (hφ n) hz
  rw [sub_add_cancel] at e
  rw [norm_sub_rev, e, add_sub_cancel_right]
  exact norm_rieszProj_le hd hz

/-- The exponents of the interpolation between `L² → H²` and `L^∞ → H⁴`. -/
private theorem exists_interpolation_exponents {r : ℝ} (hr : 2 < r) :
    ∃ θ ∈ Ioo (0 : ℝ) 1, (ENNReal.ofReal r)⁻¹ =
        ENNReal.ofReal (1 - θ) * (2 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * ∞⁻¹ ∧
      (ENNReal.ofReal (4 * r / (r + 2)))⁻¹ =
        ENNReal.ofReal (1 - θ) * (2 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (4 : ℝ≥0∞)⁻¹ := by
  have hr0 : 0 < r := by linarith
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = 1 - 2 / r := ⟨_, rfl⟩
  have hθm : θ ∈ Ioo (0 : ℝ) 1 := by
    have h1 : 2 / r < 1 := (div_lt_one hr0).2 hr
    have h2 : 0 < 2 / r := by positivity
    exact ⟨by linarith, by linarith⟩
  have h1θ : 0 ≤ 1 - θ := by linarith [hθm.2]
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
  refine ⟨θ, hθm, ?_, ?_⟩
  · rw [ENNReal.inv_top, mul_zero, add_zero, h2, ← ENNReal.ofReal_inv_of_pos two_pos,
      ← ENNReal.ofReal_mul h1θ, ← ENNReal.ofReal_inv_of_pos hr0]
    congr 1
    rw [hθ]
    field_simp
    ring
  · have hq0 : 0 < 4 * r / (r + 2) := by positivity
    rw [h2, h4, ← ENNReal.ofReal_inv_of_pos two_pos, ← ENNReal.ofReal_inv_of_pos four_pos,
      ← ENNReal.ofReal_mul h1θ, ← ENNReal.ofReal_mul hθm.1.le,
      ← ENNReal.ofReal_add (mul_nonneg h1θ (by norm_num)) (mul_nonneg hθm.1.le (by norm_num)),
      ← ENNReal.ofReal_inv_of_pos hq0]
    congr 1
    rw [hθ]
    field_simp
    ring

/-- Interpolation between `L² → H²` and `L^∞ → H⁴` on the circle of radius `ρ`, for simple
functions. -/
private theorem eLpNorm_rieszProj_simpleFunc_le {r : ℝ} (hr : 2 < r) {ρ : ℝ}
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) (φ : SimpleFunc UnitAddCircle ℂ) :
    eLpNorm (fun t : UnitAddCircle ↦ rieszProj φ (ρ * toCircle t))
      (ENNReal.ofReal (4 * r / (r + 2))) haarAddCircle ≤
      eLpNorm φ (ENNReal.ofReal r) haarAddCircle := by
  have hi (φ : SimpleFunc UnitAddCircle ℂ) : Integrable φ haarAddCircle :=
    φ.integrable_of_isFiniteMeasure
  have hc (φ : SimpleFunc UnitAddCircle ℂ) :
      Continuous fun t : UnitAddCircle ↦ rieszProj φ (ρ * toCircle t) :=
    continuous_comp_mul_toCircle (differentiableOn_rieszProj (hi φ)).continuousOn
      (Ioo_subset_Ico_self hρ)
  let T : SimpleFunc UnitAddCircle ℂ →ₗ[ℂ] (UnitAddCircle →ₘ[haarAddCircle] ℂ) :=
    { toFun := fun φ ↦ AEEqFun.mk _ (hc φ).aestronglyMeasurable
      map_add' := fun φ ψ ↦ by
        rw [AEEqFun.mk_add_mk, AEEqFun.mk_eq_mk]
        refine Eventually.of_forall fun t ↦ ?_
        simp only [FunLike.coe_add, Pi.add_apply]
        exact rieszProj_add (hi φ) (hi ψ) (mem_ball_zero_iff.1
          (mul_toCircle_mem_ball (Ioo_subset_Ico_self hρ) t))
      map_smul' := fun c φ ↦ by
        rw [RingHom.id_apply, AEEqFun.smul_mk, AEEqFun.mk_eq_mk]
        refine Eventually.of_forall fun t ↦ ?_
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        exact rieszProj_smul c φ _ }
  have hT (φ : SimpleFunc UnitAddCircle ℂ) (p : ℝ≥0∞) : eLpNorm (T φ) p haarAddCircle =
      eLpNorm (fun t : UnitAddCircle ↦ rieszProj φ (ρ * toCircle t)) p haarAddCircle :=
    eLpNorm_congr_ae (AEEqFun.coeFn_mk _ _)
  have hb {p q : ℝ≥0∞} (h : RieszContractive p q) (φ : SimpleFunc UnitAddCircle ℂ) :
      eLpNorm (T φ) q haarAddCircle ≤ (1 : ℝ≥0) * eLpNorm φ p haarAddCircle := by
    rw [hT, ENNReal.coe_one, one_mul]
    exact (eLpNorm_circle_le_hardyNorm q _ hρ).trans
      (h φ (φ.memLp_of_isFiniteMeasure p haarAddCircle))
  obtain ⟨θ, hθ, hp, hq⟩ := exists_interpolation_exponents hr
  have := TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_ne_top (T := T) (p₀ := 2) (p₁ := ∞)
    (q₀ := 2) (q₁ := 4) one_le_two (by norm_num) hθ hp hq ENNReal.ofReal_ne_top
    (M₀ := 1) (M₁ := 1) (hb rieszContractive_two) (hb marzoSeip) φ
  rw [hT] at this
  simpa using this

/-- From simple functions to `L^r`, `r < ∞`, on the circle of radius `ρ`. -/
private theorem eLpNorm_rieszProj_le_of_simpleFunc {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (h : ∀ φ : SimpleFunc UnitAddCircle ℂ,
      eLpNorm (fun t : UnitAddCircle ↦ rieszProj φ (ρ * toCircle t)) q haarAddCircle ≤
        eLpNorm φ p haarAddCircle)
    {f : UnitAddCircle → ℂ} (hf : MemLp f p haarAddCircle) :
    eLpNorm (fun t : UnitAddCircle ↦ rieszProj f (ρ * toCircle t)) q haarAddCircle ≤
      eLpNorm f p haarAddCircle := by
  have hfi := hf.integrable hp
  have key (n : ℕ) : ∃ φ : SimpleFunc UnitAddCircle ℂ,
      eLpNorm (f - ⇑φ) p haarAddCircle < (n : ℝ≥0∞)⁻¹ :=
    (hf.exists_simpleFunc_eLpNorm_sub_lt hpt (ENNReal.inv_ne_zero.2
      (ENNReal.natCast_ne_top n))).imp fun _ h ↦ h.1
  choose φ hφ using key
  have hφi (n : ℕ) : Integrable (φ n) haarAddCircle := (φ n).integrable_of_isFiniteMeasure
  have h0 : Tendsto (fun n ↦ eLpNorm (f - ⇑(φ n)) 1 haarAddCircle) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero (fun _ ↦ bot_le) fun n ↦
        (eLpNorm_le_eLpNorm_of_exponent_le hp).trans (hφ n).le
  have hc {g : UnitAddCircle → ℂ} (hg : Integrable g haarAddCircle) :
      AEStronglyMeasurable (fun t : UnitAddCircle ↦ rieszProj g (ρ * toCircle t)) haarAddCircle :=
    (continuous_comp_mul_toCircle (differentiableOn_rieszProj hg).continuousOn
      (Ioo_subset_Ico_self hρ)).aestronglyMeasurable
  have hbound (n : ℕ) : eLpNorm (fun t : UnitAddCircle ↦ rieszProj (φ n) (ρ * toCircle t)) q
      haarAddCircle ≤ eLpNorm f p haarAddCircle + (n : ℝ≥0∞)⁻¹ := by
    refine (h (φ n)).trans ?_
    have e : ⇑(φ n) = f - (f - ⇑(φ n)) := (sub_sub_cancel _ _).symm
    rw [e]
    refine (eLpNorm_sub_le hp).trans ?_
    exact add_le_add_right (hφ n).le _
  have ht : Tendsto (fun n : ℕ ↦ eLpNorm f p haarAddCircle + (n : ℝ≥0∞)⁻¹) atTop
      (𝓝 (eLpNorm f p haarAddCircle)) := by
    simpa using tendsto_const_nhds.add ENNReal.tendsto_inv_nat_nhds_zero
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n ↦ hc (hφi n)) _ (hc hfi)
    (ae_of_all _ fun t ↦ tendsto_rieszProj hfi hφi h0
      (mem_ball_zero_iff.1 (mul_toCircle_mem_ball (Ioo_subset_Ico_self hρ) t)))).trans ?_
  exact (liminf_le_liminf (Eventually.of_forall hbound)).trans_eq ht.liminf_eq

/-- **Interpolation** (Marzo and Seip): `P : L^r(𝕋) → H^{4r/(r+2)}` is contractive for
`2 ≤ r < ∞`. For `r = ∞` see `marzoSeip`. -/
theorem rieszContractive_interpolation {r : ℝ} (hr : 2 ≤ r) :
    RieszContractive (ENNReal.ofReal r) (ENNReal.ofReal (4 * r / (r + 2))) := by
  rcases hr.eq_or_lt with rfl | hr
  · norm_num [rieszContractive_two]
  intro f hf
  refine iSup₂_le fun ρ hρ ↦ ?_
  exact eLpNorm_rieszProj_le_of_simpleFunc (ENNReal.one_le_ofReal.2 (by linarith))
    ENNReal.ofReal_ne_top hρ (eLpNorm_rieszProj_simpleFunc_le hr hρ) hf

/-- `P : L^r(𝕋) → H^{2r/(4-r)}` is contractive for `4/3 ≤ r ≤ 2`. -/
theorem rieszContractive_interpolation_dual {r : ℝ} (hr : 4 / 3 ≤ r) (hr2 : r ≤ 2) :
    RieszContractive (ENNReal.ofReal r) (ENNReal.ofReal (2 * r / (4 - r))) := by
  rcases hr.eq_or_lt with rfl | hr
  · have e1 : ENNReal.ofReal (4 / 3) = 4 / 3 := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    have e2 : (2 * (4 / 3) / (4 - 4 / 3) : ℝ) = 1 := by norm_num
    rw [e1, e2, ENNReal.ofReal_one]
    exact rieszContractive_four_thirds
  have h3 : 0 < 3 * r - 4 := by linarith
  set s : ℝ := 2 * r / (3 * r - 4) with hs
  have hs2 : 2 ≤ s := by
    rw [hs, le_div_iff₀ h3]
    linarith
  have ht : 4 * s / (s + 2) = r / (r - 1) := by
    have : 0 < r - 1 := by linarith
    have e : s + 2 = 8 * (r - 1) / (3 * r - 4) := by
      rw [hs, div_add' _ _ _ h3.ne']
      ring
    rw [e, hs, mul_div_assoc', div_div_div_cancel_right₀ h3.ne',
      div_eq_div_iff (mul_ne_zero (by norm_num) this.ne') this.ne']
    ring
  have hsc : s.HolderConjugate (2 * r / (4 - r)) := by
    refine Real.holderConjugate_iff.2 ⟨by linarith, ?_⟩
    have : 0 < 4 - r := by linarith
    rw [hs]
    field_simp
    ring
  have hrc : (r / (r - 1)).HolderConjugate r :=
    (Real.HolderConjugate.conjExponent (by linarith : 1 < r)).symm
  have := hsc.ennrealOfReal
  have := hrc.ennrealOfReal
  have h := rieszContractive_interpolation hs2
  rw [ht] at h
  exact (rieszContractive_iff_conj (r := ENNReal.ofReal s)
    (r' := ENNReal.ofReal (2 * r / (4 - r))) (q := ENNReal.ofReal (r / (r - 1)))
    (q' := ENNReal.ofReal r)).1 h

/-- The exponents given by interpolation are smaller than those of Conjecture 4. -/
theorem interpolation_exponent_lt {r : ℝ} :
    (2 < r → 4 * r / (r + 2) < 4 * (1 - 1 / r)) ∧
      (4 / 3 < r → r < 2 → 2 * r / (4 - r) < 4 * (1 - 1 / r)) := by
  constructor
  · intro hr
    have e : 4 * (1 - 1 / r) = 4 * (r - 1) / r := by field_simp
    rw [e, div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · intro hr hr2
    have e : 4 * (1 - 1 / r) = 4 * (r - 1) / r := by
      have : r ≠ 0 := by linarith
      field_simp
    rw [e, div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_pos (sub_pos.2 hr) (sub_pos.2 hr2)]

/-! ### The test function of Theorem 9 -/

/-- The function `(1 - ε z) / (1 - ε z̄)^ϱ` on the circle. -/
private noncomputable def testFun (ϱ ε : ℝ) (t : UnitAddCircle) : ℂ :=
  (1 - ε * toCircle t) * starRingEnd ℂ (1 / (1 - ε * toCircle t) ^ (ϱ : ℂ))

/-- The power `(1 - z)^a` is analytic in the disc: `1 - z` avoids the negative axis. -/
private theorem one_sub_mem_slitPlane {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
  rw [Complex.sub_re, Complex.one_re, sub_pos]
  exact (Complex.re_le_norm z).trans_lt hz

/-- The function `1 / (1 - z)^ϱ` is analytic in the disc. -/
private theorem differentiableOn_one_div_cpow (ϱ : ℝ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ 1 / (1 - z) ^ (ϱ : ℂ)) (ball 0 1) :=
  differentiableOn_of_hasSum fun _ hz ↦ hasSum_binomCoeff ϱ (mem_ball_zero_iff.1 hz)

/-- The test function is continuous. -/
private theorem continuous_testFun (ϱ : ℝ) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    Continuous (testFun ϱ ε) :=
  (continuous_const.sub (continuous_mul_toCircle ε)).mul (Complex.continuous_conj.comp
    (continuous_comp_mul_toCircle (differentiableOn_one_div_cpow ϱ).continuousOn
      (Ioo_subset_Ico_self hε)))

/-- The modulus of the test function is a power of `|1 - ε z|`. -/
private theorem norm_testFun (ϱ : ℝ) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (t : UnitAddCircle) :
    ‖testFun ϱ ε t‖ = ‖1 - (ε : ℂ) * toCircle t‖ ^ (1 - ϱ) := by
  have h0 : 0 < ‖1 - (ε : ℂ) * toCircle t‖ :=
    norm_pos_iff.2 (Complex.slitPlane_ne_zero (one_sub_mem_slitPlane
      (mem_ball_zero_iff.1 (mul_toCircle_mem_ball (Ioo_subset_Ico_self hε) t))))
  rw [testFun, norm_mul, RCLike.norm_conj, norm_div, norm_one, Complex.norm_cpow_real,
    Real.rpow_sub h0, Real.rpow_one, mul_one_div]

/-- The norm of `1 - ε z` in `L²(𝕋)`. -/
private theorem integral_norm_sq_one_sub (ε : ℝ) :
    ∫ t : UnitAddCircle, ‖1 - (ε : ℂ) * toCircle t‖ ^ 2 ∂haarAddCircle = 1 + ε ^ 2 := by
  have h : Integrable (fun t : UnitAddCircle ↦ (toCircle t : ℂ)) haarAddCircle :=
    continuous_toCircle_coe.integrable_of_compactSpace
  have hre : ∫ t : UnitAddCircle, (toCircle t : ℂ).re ∂haarAddCircle = 0 := by
    have h0 := AddCircle.integral_haarAddCircle_comp_toCircle_eq_apply (T := 1)
      (differentiable_id (𝕜 := ℂ) (E := ℂ)).diffContOnCl (c := 0) (R := 1)
    simp only [Complex.ofReal_one, one_mul, add_zero, id_eq] at h0
    have h1 := integral_re h
    simp only [RCLike.re_to_complex] at h1
    rw [h1, h0, Complex.zero_re]
  have e (t : UnitAddCircle) : ‖1 - (ε : ℂ) * toCircle t‖ ^ 2 =
      (1 + ε ^ 2) - 2 * ε * (toCircle t : ℂ).re := by
    have h1 : Complex.normSq (toCircle t : ℂ) = 1 := Circle.normSq_coe _
    rw [Complex.sq_norm, Complex.normSq_sub, map_one, Complex.normSq_mul, h1,
      Complex.normSq_ofReal, one_mul, Complex.conj_re, Complex.re_ofReal_mul]
    ring
  simp_rw [e]
  have hi : Integrable (fun t : UnitAddCircle ↦ 2 * ε * (toCircle t : ℂ).re) haarAddCircle :=
    h.re.const_mul _
  rw [integral_sub (integrable_const _) hi, integral_const_mul, hre]
  simp

/-- The norm of the test function in `L^r(𝕋)`, for `ϱ = 1 - 2 / r`. -/
private theorem eLpNorm_testFun_le {r : ℝ≥0∞} (hr : 1 ≤ r) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    MemLp (testFun (1 - 2 * r⁻¹.toReal) ε) r haarAddCircle ∧
      eLpNorm (testFun (1 - 2 * r⁻¹.toReal) ε) r haarAddCircle ≤
        ENNReal.ofReal ((1 + ε ^ 2) ^ r⁻¹.toReal) := by
  set a := r⁻¹.toReal with ha
  have hc := continuous_testFun (1 - 2 * a) hε
  have hm : MemLp (testFun (1 - 2 * a) ε) r haarAddCircle :=
    hc.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hn (t : UnitAddCircle) :
      ‖testFun (1 - 2 * a) ε t‖ = ‖1 - (ε : ℂ) * toCircle t‖ ^ (2 * a) := by
    rw [norm_testFun _ hε, sub_sub_cancel]
  refine ⟨hm, ?_⟩
  rcases eq_or_ne r ∞ with rfl | hrt
  · have h0 : a = 0 := by simp [ha]
    refine (eLpNorm_le_of_ae_bound (C := 1) hc.aestronglyMeasurable
      (Eventually.of_forall fun t ↦ ?_)).trans ?_
    · rw [hn, h0, mul_zero, Real.rpow_zero]
    · simp [h0]
  · have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
    have hs : 0 < r.toReal := ENNReal.toReal_pos hr0 hrt
    have has : a = (r.toReal)⁻¹ := by rw [ha, ENNReal.toReal_inv]
    have e (t : UnitAddCircle) : ‖testFun (1 - 2 * a) ε t‖ ^ r.toReal =
        ‖1 - (ε : ℂ) * toCircle t‖ ^ 2 := by
      rw [hn, ← Real.rpow_mul (norm_nonneg _), has, mul_assoc, inv_mul_cancel₀ hs.ne', mul_one,
        Real.rpow_two]
    rw [hm.eLpNorm_eq_integral_rpow_norm hr0 hrt]
    simp_rw [e]
    rw [integral_norm_sq_one_sub, has]

/-- The Fourier coefficients of the test function with nonnegative index. -/
private theorem fourierCoeff_testFun (ϱ : ℝ) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (m : ℕ) :
    AddCircle.fourierCoeff (testFun ϱ ε) m =
      (if m = 0 then (1 - ϱ * ε ^ 2 : ℂ) else 0) + if m = 1 then -(ε : ℂ) else 0 := by
  have hε' := Ioo_subset_Ico_self hε
  have hd := differentiableOn_one_div_cpow ϱ
  set u : UnitAddCircle → ℂ := fun t ↦ 1 / (1 - ε * toCircle t) ^ (ϱ : ℂ) with hu
  have hc (n : ℕ) : AddCircle.fourierCoeff u n = binomCoeff ϱ n * (ε : ℂ) ^ n := by
    rw [← taylorCoeff_eq_of_hasSum
      (fun z hz ↦ hasSum_binomCoeff ϱ (mem_ball_zero_iff.1 hz)) n]
    exact fourierCoeff_comp_mul_toCircle hd hε' n
  have hneg {n : ℤ} (hn : n < 0) : AddCircle.fourierCoeff u n = 0 :=
    fourierCoeff_comp_mul_toCircle_of_neg hd hε' hn
  have hui : Continuous u := continuous_comp_mul_toCircle hd.continuousOn hε'
  have hi (n : ℤ) : Integrable (fun t ↦ starRingEnd ℂ (AddCircle.fourier n t * u t))
      haarAddCircle :=
    (Complex.continuous_conj.comp ((AddCircle.fourier n).continuous.mul
      hui)).integrable_of_compactSpace
  have key : AddCircle.fourierCoeff (testFun ϱ ε) m =
      starRingEnd ℂ (AddCircle.fourierCoeff u (-m)) -
        ε * starRingEnd ℂ (AddCircle.fourierCoeff u (1 - m)) := by
    simp only [AddCircle.fourierCoeff, smul_eq_mul, ← integral_conj]
    rw [← integral_const_mul, ← integral_sub (hi _) ((hi _).const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    have e : (AddCircle.fourier (-(m : ℤ)) t : ℂ) * toCircle t =
        AddCircle.fourier (-(m : ℤ) + 1) t := by rw [AddCircle.fourier_add, AddCircle.fourier_one]
    simp only [testFun, hu, map_mul, ← AddCircle.fourier_neg, neg_neg, sub_eq_neg_add,
      neg_add_rev, ← e]
    ring
  rw [key]
  rcases m with _ | _ | m
  · have h0 := hc 0
    have h1 := hc 1
    norm_num at h0 h1
    norm_num [h0, h1]
    ring
  · have h0 := hc 0
    norm_num at h0
    norm_num [h0, hneg]
  · rw [hneg (by omega), hneg (by push_cast; omega)]
    simp

/-- The Riesz projection of the test function is a polynomial of degree one. -/
private theorem rieszProj_testFun (ϱ : ℝ) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (z : ℂ) :
    rieszProj (testFun ϱ ε) z = (1 - ϱ * ε ^ 2 : ℝ) - ε * z := by
  simp only [rieszProj, fourierCoeff_testFun ϱ hε]
  rw [tsum_eq_sum (s := {0, 1}) fun n hn ↦ ?_]
  · rw [Finset.sum_pair zero_ne_one]
    simp
    ring
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    rw [ite_eq_right hn.1, ite_eq_right hn.2, add_zero, zero_mul]

/-- `‖1 - δ z‖_q^q ≥ 1 + q² δ² / 4`, from the first two coefficients of `(1 - δ z)^{q/2}`. -/
private theorem one_add_le_integral_norm_rpow (q : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδ1 : δ ≤ 2 / 3) :
    1 + q ^ 2 * δ ^ 2 / 4 ≤
      ∫ t : UnitAddCircle, ‖1 - (δ : ℂ) * toCircle t‖ ^ q ∂haarAddCircle := by
  set G : ℂ → ℂ := fun z ↦ (1 - δ * z) ^ ((q / 2 : ℝ) : ℂ) with hG
  have hlt {z : ℂ} (hz : ‖z‖ < 5 / 4) : ‖(δ : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_of_nonneg hδ]
    nlinarith [norm_nonneg z]
  have hd : DifferentiableOn ℂ G (ball 0 (5 / 4)) := fun z hz ↦
    (((differentiableAt_const _).sub (differentiableAt_id.const_mul _)).cpow_const
      (one_sub_mem_slitPlane (hlt (mem_ball_zero_iff.1 hz)))).differentiableWithinAt
  have hd1 : DifferentiableOn ℂ G (ball 0 1) := hd.mono (ball_subset_ball (by norm_num))
  have hcoef (n : ℕ) : taylorCoeff G n = (binomCoeff (-(q / 2)) n : ℂ) * (δ : ℂ) ^ n := by
    refine taylorCoeff_eq_of_hasSum
      (a := fun n ↦ (binomCoeff (-(q / 2)) n : ℂ) * (δ : ℂ) ^ n) (fun z hz ↦ ?_) n
    have h := hasSum_binomCoeff (-(q / 2)) (z := (δ : ℂ) * z)
      (hlt ((mem_ball_zero_iff.1 hz).trans (by norm_num)))
    rw [Complex.ofReal_neg, Complex.cpow_neg, one_div, inv_inv] at h
    refine h.congr_fun fun n ↦ ?_
    rw [mul_pow, mul_assoc]
  have hmain : ENNReal.ofReal (1 + q ^ 2 * δ ^ 2 / 4) ^ (1 / 2 : ℝ) ≤ hardyNorm 2 G := by
    rw [← coeffNorm_one_eq_hardyNorm hd1, coeffNorm]
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    refine le_trans (le_of_eq ?_) (sum_le_tsum {0, 1})
    have h0 (n : ℕ) : 0 ≤ ‖taylorCoeff G n‖ ^ 2 / binomCoeff 1 n :=
      div_nonneg (sq_nonneg _) (by rw [binomCoeff_one]; exact zero_le_one)
    rw [Finset.sum_pair zero_ne_one, ← ENNReal.ofReal_add (h0 0) (h0 1)]
    congr 1
    simp only [hcoef, binomCoeff_zero, binomCoeff_index_one, div_one, pow_zero,
      pow_one, mul_one, Complex.ofReal_one, norm_one, one_pow, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hc : Continuous fun t : UnitAddCircle ↦ G (toCircle t) :=
    hd.continuousOn.comp_continuous continuous_toCircle_coe
      fun t ↦ by
        rw [mem_ball_zero_iff, Circle.norm_coe]
        norm_num
  have hm : MemLp (fun t : UnitAddCircle ↦ G (toCircle t)) 2 haarAddCircle :=
    hc.memLp_of_hasCompactSupport (.of_compactSpace _)
  have e (t : UnitAddCircle) : ‖G (toCircle t)‖ ^ (2 : ℝ) =
      ‖1 - (δ : ℂ) * toCircle t‖ ^ q := by
    rw [hG]
    simp only
    rw [Complex.norm_cpow_real, ← Real.rpow_mul (norm_nonneg _), div_mul_cancel₀ q two_ne_zero]
  have hI : 0 ≤ ∫ t : UnitAddCircle, ‖1 - (δ : ℂ) * toCircle t‖ ^ q ∂haarAddCircle :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [hardyNorm_eq_eLpNorm (R := 5 / 4) (by norm_num) hd two_ne_zero,
    hm.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top] at hmain
  simp only [ENNReal.toReal_ofNat, e] at hmain
  rw [← ENNReal.ofReal_rpow_of_nonneg hI (by norm_num), one_div,
    ENNReal.rpow_le_rpow_iff (by norm_num)] at hmain
  exact (ENNReal.ofReal_le_ofReal_iff hI).1 hmain

/-- A lower bound of the norm of `A - ε z` in `H^q`. -/
private theorem ofReal_rpow_le_hardyNorm_sub_mul {q : ℝ} (hq : 0 < q) {A ε : ℝ} (hA : 0 < A)
    (hε : 0 ≤ ε) (hεA : ε / A ≤ 2 / 3) :
    ENNReal.ofReal (A ^ q * (1 + q ^ 2 * ε ^ 2 / (4 * A ^ 2))) ^ q⁻¹ ≤
      hardyNorm (ENNReal.ofReal q) (fun z ↦ (A : ℂ) - ε * z) := by
  have hq' : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq).ne'
  have hc : Continuous fun t : UnitAddCircle ↦ (A : ℂ) - ε * toCircle t :=
    continuous_const.sub (continuous_mul_toCircle ε)
  have hm : MemLp (fun t : UnitAddCircle ↦ (A : ℂ) - ε * toCircle t) (ENNReal.ofReal q)
      haarAddCircle := hc.memLp_of_hasCompactSupport (.of_compactSpace _)
  have e (t : UnitAddCircle) : ‖(A : ℂ) - ε * toCircle t‖ ^ q =
      A ^ q * ‖1 - ((ε / A : ℝ) : ℂ) * toCircle t‖ ^ q := by
    have h : (A : ℂ) - ε * toCircle t = A * (1 - ((ε / A : ℝ) : ℂ) * toCircle t) := by
      have : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hA.ne'
      rw [Complex.ofReal_div]
      field_simp
    rw [h, norm_mul, Complex.norm_of_nonneg hA.le, Real.mul_rpow hA.le (norm_nonneg _)]
  rw [hardyNorm_eq_eLpNorm one_lt_two (by fun_prop) hq',
    hm.eLpNorm_eq_integral_rpow_norm hq' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq.le,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (inv_nonneg.2 hq.le)]
  refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ (inv_nonneg.2 hq.le))
  simp_rw [e]
  rw [integral_const_mul, show q ^ 2 * ε ^ 2 / (4 * A ^ 2) = q ^ 2 * (ε / A) ^ 2 / 4 by
    field_simp]
  exact mul_le_mul_of_nonneg_left (one_add_le_integral_norm_rpow q (div_nonneg hε hA.le) hεA)
    (Real.rpow_nonneg hA.le _)

/-- The inequality of Theorem 9 for the test function with `ε² = x`. -/
private theorem theorem9_ineq {r : ℝ≥0∞} (hr : 1 ≤ r) {q : ℝ} (hq : 0 < q)
    (h : RieszContractive r (ENNReal.ofReal q)) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (1 / 4)) :
    (1 - (1 - 2 * r⁻¹.toReal) * x) ^ q *
      (1 + q ^ 2 * x / (4 * (1 - (1 - 2 * r⁻¹.toReal) * x) ^ 2)) ≤
        (1 + x) ^ (r⁻¹.toReal * q) := by
  set a := r⁻¹.toReal
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  set ε := √x
  have hε2 : ε ^ 2 = x := Real.sq_sqrt hx.1.le
  have hε0 : 0 < ε := Real.sqrt_pos.2 hx.1
  have hε12 : ε < 1 / 2 := by nlinarith [hx.2]
  have hε : ε ∈ Ioo (0 : ℝ) 1 := ⟨hε0, by linarith⟩
  set A := 1 - (1 - 2 * a) * x
  have hA34 : 3 / 4 ≤ A := by nlinarith [hx.1, hx.2]
  have hA0 : 0 < A := by linarith
  have hx0 : 0 ≤ 1 + x := by linarith [hx.1]
  have hP : rieszProj (testFun (1 - 2 * a) ε) = fun z ↦ (A : ℂ) - ε * z := by
    funext z
    rw [rieszProj_testFun _ hε, hε2]
  obtain ⟨hm, hle⟩ := eLpNorm_testFun_le hr hε
  have h1 := (ofReal_rpow_le_hardyNorm_sub_mul hq hA0 hε0.le (by
    rw [div_le_iff₀ hA0]
    linarith)).trans ((congrArg _ hP).symm.trans_le ((h _ hm).trans hle))
  rw [hε2, ENNReal.rpow_inv_le_iff hq, ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le,
    ← Real.rpow_mul hx0] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1

/-- Theorem 9 for a finite exponent `q`: the inequality for the test functions gives a condition on
the derivative at `x = 0`. -/
private theorem le_of_rieszContractive {r : ℝ≥0∞} (hr : 1 ≤ r) {q : ℝ} (hq : 0 < q)
    (h : RieszContractive r (ENNReal.ofReal q)) : q ≤ 4 * (1 - r⁻¹.toReal) := by
  set a := r⁻¹.toReal
  set ϱ := 1 - 2 * a with hϱ
  set F : ℝ → ℝ := fun x ↦ (1 - ϱ * x) ^ q * (1 + q ^ 2 * x / (4 * (1 - ϱ * x) ^ 2)) -
    (1 + x) ^ (a * q) with hF
  have hlin : HasDerivAt (fun x : ℝ ↦ 1 - ϱ * x) (-ϱ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul ϱ).const_sub 1
  have h1 := hlin.rpow_const (p := q) (Or.inl (by simp))
  have h2 := (((hasDerivAt_id (0 : ℝ)).const_mul (q ^ 2)).div ((hlin.pow 2).const_mul 4)
    (by simp)).const_add 1
  have h3 := ((hasDerivAt_id (0 : ℝ)).const_add 1).rpow_const (p := a * q) (Or.inl (by simp))
  have hder : HasDerivAt F (-ϱ * q + q ^ 2 / 4 - a * q) 0 := by
    refine ((h1.mul h2).sub h3).congr_deriv ?_
    simp
    ring
  have hF0 : F 0 = 0 := by simp [hF]
  have hle : -ϱ * q + q ^ 2 / 4 - a * q ≤ 0 := by
    refine le_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hder).mono_left
      (nhdsGT_le_nhdsNE 0)) ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with x hx
    rw [slope_def_field, hF0, sub_zero, sub_zero]
    refine div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ?_) hx.1.le
    exact theorem9_ineq hr hq h hx
  have : q * (q - 4 * (1 - a)) ≤ 0 := by
    rw [hϱ] at hle
    nlinarith
  by_contra hcon
  exact this.not_gt (mul_pos hq (sub_pos.2 (not_le.1 hcon)))

/-- **Theorem 9**, for `1 ≤ r ≤ ∞`: if `P : L^r(𝕋) → H^q` is contractive, then `q ≤ 4 (1 - 1 / r)`.
For `r = 1` this says that `P` is not contractive from `L¹(𝕋)` to `H^q` for any `q > 0`, and for
`r = ∞` that the exponent `4` of Marzo and Seip is sharp. -/
theorem theorem9 {r q : ℝ≥0∞} (hr : 1 ≤ r) (h : RieszContractive r q) : q ≤ 4 * (1 - r⁻¹) := by
  have ha0 : 0 ≤ r⁻¹.toReal := ENNReal.toReal_nonneg
  have hfin : r⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (zero_lt_one.trans_le hr).ne'
  have e : 4 * (1 - r⁻¹) = ENNReal.ofReal (4 * (1 - r⁻¹.toReal)) := by
    rw [ENNReal.ofReal_mul zero_le_four, ENNReal.ofReal_sub _ ha0, ENNReal.ofReal_toReal hfin,
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [e]
  rcases eq_or_ne q 0 with rfl | hq0
  · exact bot_le
  rcases eq_or_ne q ∞ with rfl | hqt
  · have h5 := le_of_rieszContractive hr (q := 5) (by norm_num) fun f hf ↦
      (hardyNorm_mono_exponent le_top _).trans (h f hf)
    linarith
  have hpos := ENNReal.toReal_pos hq0 hqt
  rw [← ENNReal.ofReal_toReal hqt] at h ⊢
  exact ENNReal.ofReal_le_ofReal (le_of_rieszContractive hr hpos h)

end ContractiveHardy
