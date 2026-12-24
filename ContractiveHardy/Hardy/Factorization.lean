/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ContractiveHardy.Hardy.Basic
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Conformal.BlaschkeProduct
import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic

/-!
# Removing the zeros

The reduction of the inequalities of the paper to functions without zeros: finite Blaschke products
on smaller discs, real powers of zero-free functions, and F. Riesz's factorization obtained with
Montel's and Hurwitz's theorems.

## Implementation notes

The bound `‖G‖₂² ≤ ‖f‖_p^p` for the limit function is obtained from Fatou's lemma on each circle,
not from the convergence of the norms.
-/

open MeasureTheory Metric Set Filter Topology AddCircle
open scoped ENNReal NNReal Real

public section

namespace ContractiveHardy

variable {f g : ℂ → ℂ}

/-- **Removing the zeros on a smaller disc**: the dilation `f(ρ ·)` is a finite Blaschke product
times
a function `g` without zeros in the closed disc. -/
theorem exists_zeroFree_majorant (hf : DifferentiableOn ℂ f (ball 0 1)) {ρ : ℝ}
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) (h0 : ∀ z ∈ sphere (0 : ℂ) ρ, f z ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall 0 1) ∧ (∀ z ∈ closedBall (0 : ℂ) 1, g z ≠ 0) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ‖f (ρ * z)‖ ≤ ‖g z‖) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, ‖f (ρ * z)‖ = ‖g z‖ := by
  have hfa : AnalyticOnNhd ℂ f (closedBall 0 ρ) :=
    (hf.analyticOnNhd isOpen_ball).mono (closedBall_subset_ball hρ.2)
  obtain ⟨ι, _, a, n, G, ha, hG, hG0, heq⟩ := hfa.exists_blaschkeProduct_div_mul_eq h0
  have hmaps : ∀ z ∈ closedBall (0 : ℂ) 1, (ρ : ℂ) * z ∈ closedBall (0 : ℂ) ρ := fun z hz ↦ by
    rw [mem_closedBall_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_of_nonneg hρ.1.le]
    exact mul_le_of_le_one_right hρ.1.le hz
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.1.ne'
  have hfac : ∀ z ∈ closedBall (0 : ℂ) 1,
      f (ρ * z) = TauCeti.blaschkeProduct a n z * G (ρ * z) := fun z hz ↦ by
    rw [heq _ (hmaps z hz), mul_div_cancel_left₀ z hρ']
  refine ⟨fun z ↦ G (ρ * z), fun z hz ↦ ?_, fun z hz ↦ hG0 _ (hmaps z hz), fun z hz ↦ ?_,
    fun z hz ↦ ?_⟩
  · exact (hG _ (hmaps z hz)).comp (f := fun w : ℂ ↦ (ρ : ℂ) * w)
      (analyticAt_const.mul analyticAt_id)
  · rw [hfac z hz, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (TauCeti.norm_blaschkeProduct_le_one
      (fun i ↦ (ha i).le) (mem_closedBall_zero_iff.1 hz))
  · rw [hfac z (sphere_subset_closedBall hz), norm_mul, TauCeti.norm_blaschkeProduct_eq_one
      (fun i ↦ (ha i).le) (mem_sphere_zero_iff_norm.1 hz), one_mul]

/-- The zeros of a function analytic in the disc that does not vanish identically are countable. -/
private lemma countable_zeros (hf : DifferentiableOn ℂ f (ball 0 1))
    (hf0 : ¬ EqOn f 0 (ball 0 1)) : {z ∈ ball (0 : ℂ) 1 | f z = 0}.Countable := by
  have hfin : ∀ n : ℕ, ({z | f z = 0} ∩ closedBall (0 : ℂ) (1 - 1 / ((n : ℝ) + 2))).Finite := by
    intro n
    have hsub : closedBall (0 : ℂ) (1 - 1 / ((n : ℝ) + 2)) ⊆ ball 0 1 := by
      refine closedBall_subset_ball (sub_lt_self 1 ?_)
      positivity
    by_contra hinf
    obtain ⟨x, hx, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
      (isCompact_closedBall _ _) inter_subset_right
    refine hf0 ((hf.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball 0 1).isPreconnected (hsub hx) ?_)
    rw [accPt_iff_frequently_nhdsNE] at hacc
    exact hacc.mono fun z hz ↦ hz.1
  refine (countable_iUnion fun n ↦ (hfin n).countable).mono fun z hz ↦ ?_
  have hz1 : ‖z‖ < 1 := by simpa using hz.1
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hz1)
  refine mem_iUnion.2 ⟨n, hz.2, mem_closedBall_zero_iff.2 ?_⟩
  have h : 1 / ((n : ℝ) + 2) ≤ 1 / (n + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith

/-- There are radii tending to `1` such that `f` has no zeros on the circles of these radii. -/
theorem exists_seq_radius (hf : DifferentiableOn ℂ f (ball 0 1)) (hf0 : ¬ EqOn f 0 (ball 0 1)) :
    ∃ ρ : ℕ → ℝ, (∀ n, ρ n ∈ Ioo (0 : ℝ) 1) ∧ Tendsto ρ atTop (𝓝 1) ∧
      ∀ n, ∀ z ∈ sphere (0 : ℂ) (ρ n), f z ≠ 0 := by
  have hc : (norm '' {z ∈ ball (0 : ℂ) 1 | f z = 0}).Countable := (countable_zeros hf hf0).image _
  have h : ∀ n : ℕ, ∃ r ∈ (norm '' {z ∈ ball (0 : ℂ) 1 | f z = 0})ᶜ,
      r ∈ Ioo (1 - 1 / ((n : ℝ) + 2)) 1 := fun n ↦ by
    have h1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
      refine sub_lt_self 1 ?_
      positivity
    obtain ⟨r, hr, hr'⟩ := (hc.dense_compl ℝ).exists_between h1
    exact ⟨r, hr, hr'⟩
  choose ρ hρ hI using h
  have h0 : ∀ n, ρ n ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
    have h1 : 1 / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith [n.cast_nonneg (α := ℝ)]
    exact ⟨by linarith [(hI n).1], (hI n).2⟩
  refine ⟨ρ, h0, ?_, fun n z hz hfz ↦ ?_⟩
  · have h1 : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      have h' := h.const_sub 1
      rw [sub_zero] at h'
      refine h'.congr fun n ↦ ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds
      (fun n ↦ (hI n).1.le) fun n ↦ (hI n).2.le
  · have hz' : ‖z‖ = ρ n := mem_sphere_zero_iff_norm.1 hz
    exact hρ n ⟨z, ⟨mem_ball_zero_iff.2 (hz' ▸ (h0 n).2), hfz⟩, hz'⟩

/-- Real powers of a function without zeros in a disc. -/
private lemma exists_norm_eq_rpow_ball {R : ℝ} (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (ball 0 R)) (h0 : ∀ z ∈ ball (0 : ℂ) R, g z ≠ 0) (s : ℝ) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 R) ∧
      ∀ z ∈ ball (0 : ℂ) R, G z ≠ 0 ∧ ‖G z‖ = ‖g z‖ ^ s := by
  have : ContractibleSpace (ball (0 : ℂ) R) := Metric.contractibleSpace_ball hR
  have hsc : IsSimplyConnected (ball (0 : ℂ) R) :=
    SimplyConnectedSpace.ofContractible (ball (0 : ℂ) R)
  obtain ⟨L, hL, hLg⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_ball hg
    fun ⟨z, hz, hgz⟩ ↦ h0 z hz hgz
  refine ⟨fun z ↦ Complex.exp (s * L z), (hL.const_mul _).cexp, fun z hz ↦
    ⟨Complex.exp_ne_zero _, ?_⟩⟩
  have h : Complex.exp (L z) = g z := hLg hz
  rw [← h, Complex.norm_exp, Complex.norm_exp, Complex.re_ofReal_mul, mul_comm, Real.exp_mul]

/-- Real powers of a function without zeros in the closed disc. -/
theorem exists_norm_eq_rpow_closedBall (hg : AnalyticOnNhd ℂ g (closedBall 0 1))
    (h0 : ∀ z ∈ closedBall (0 : ℂ) 1, g z ≠ 0) (s : ℝ) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (closedBall 0 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, G z ≠ 0 ∧ ‖G z‖ = ‖g z‖ ^ s := by
  have hopen : IsOpen ({z | AnalyticAt ℂ g z} ∩ g ⁻¹' {0}ᶜ) :=
    ContinuousOn.isOpen_inter_preimage
      (fun z (hz : AnalyticAt ℂ g z) ↦ hz.continuousAt.continuousWithinAt)
      (isOpen_analyticAt ℂ g) isOpen_compl_singleton
  obtain ⟨δ, hδ, h⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hopen
    fun z hz ↦ ⟨hg z hz, h0 z hz⟩
  rw [thickening_closedBall hδ zero_le_one] at h
  obtain ⟨G, hG, hGn⟩ := exists_norm_eq_rpow_ball (g := g) (R := δ + 1) (by linarith)
    (fun z hz ↦ (h hz).1.differentiableAt.differentiableWithinAt) (fun z hz ↦ (h hz).2) s
  have hsub : closedBall (0 : ℂ) 1 ⊆ ball 0 (δ + 1) := closedBall_subset_ball (by linarith)
  exact ⟨G, (hG.analyticOnNhd isOpen_ball).mono hsub, fun z hz ↦ hGn z (hsub hz)⟩

/-- Real powers of a function without zeros in the open disc. -/
theorem exists_norm_eq_rpow (hg : DifferentiableOn ℂ g (ball 0 1))
    (h0 : ∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0) (s : ℝ) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, G z ≠ 0 ∧ ‖G z‖ = ‖g z‖ ^ s := by
  exact exists_norm_eq_rpow_ball one_pos hg h0 s

/-- `M_q(h)^q = ∫ |h|^q` on the circle. -/
private lemma eLpNorm_rpow_eq_lintegral {q : ℝ} (hq : 0 < q) {h : UnitAddCircle → ℂ}
    (hh : Continuous h) :
    eLpNorm h (ENNReal.ofReal q) haarAddCircle ^ q = ∫⁻ t, ‖h t‖ₑ ^ q ∂haarAddCircle := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq).ne' ENNReal.ofReal_ne_top
    hh.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le, ← ENNReal.rpow_mul,
    one_div_mul_cancel hq.ne', ENNReal.rpow_one]

/-- The data of the factorization on the disc of radius `ρ < 1`. -/
private lemma exists_factor_radius {p : ℝ} (hp : 0 < p) (hf : DifferentiableOn ℂ f (ball 0 1))
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (h0 : ∀ z ∈ sphere (0 : ℂ) ρ, f z ≠ 0) :
    ∃ B g G : ℂ → ℂ, DifferentiableOn ℂ B (ball 0 1) ∧ DifferentiableOn ℂ g (ball 0 1) ∧
      DifferentiableOn ℂ G (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, f (ρ * z) = B z * g z ∧ ‖B z‖ ≤ 1 ∧ g z ≠ 0 ∧
        ‖g z‖ = ‖G z‖ ^ (2 / p) ∧ ‖G z‖ = ‖g z‖ ^ (p / 2)) ∧
      hardyNorm 2 G ^ (2 : ℝ) ≤ hardyNorm (ENNReal.ofReal p) f ^ p := by
  obtain ⟨g, hg, hg0, hle, heq⟩ := exists_zeroFree_majorant hf hρ h0
  obtain ⟨G, hG, hGg⟩ := exists_norm_eq_rpow_closedBall hg hg0 (p / 2)
  have hgd : DifferentiableOn ℂ g (ball 0 1) :=
    hg.differentiableOn.mono ball_subset_closedBall
  have hfρ : DifferentiableOn ℂ (fun z ↦ f (ρ * z)) (ball 0 1) := by
    refine hf.comp (differentiableOn_id.const_mul _) fun z hz ↦ ?_
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_of_nonneg hρ.1.le]
    exact (mul_le_of_le_one_right hρ.1.le hz.le).trans_lt hρ.2
  refine ⟨fun z ↦ f (ρ * z) / g z, g, G,
    hfρ.div hgd fun z hz ↦ hg0 z (ball_subset_closedBall hz), hgd,
    hG.differentiableOn.mono ball_subset_closedBall, fun z hz ↦ ?_, ?_⟩
  · have hz' := ball_subset_closedBall hz
    refine ⟨(div_mul_cancel₀ _ (hg0 z hz')).symm, ?_, hg0 z hz', ?_, (hGg z hz').2⟩
    · rw [norm_div]
      exact div_le_one_of_le₀ (hle z hz') (norm_nonneg _)
    · rw [(hGg z hz').2, ← Real.rpow_mul (norm_nonneg _),
        show p / 2 * (2 / p) = 1 by field_simp, Real.rpow_one]
  have hmem : ∀ t : UnitAddCircle, (toCircle t : ℂ) ∈ sphere (0 : ℂ) 1 := fun t ↦ by simp
  have hcG : Continuous fun t : UnitAddCircle ↦ G (toCircle t) :=
    hG.continuousOn.comp_continuous (continuous_subtypeVal.comp continuous_toCircle)
      fun t ↦ sphere_subset_closedBall (hmem t)
  have hcf : Continuous fun t : UnitAddCircle ↦ f (ρ * toCircle t) :=
    hf.continuousOn.comp_continuous
      (continuous_const.mul (continuous_subtypeVal.comp continuous_toCircle)) fun t ↦ by
        simpa [abs_of_pos hρ.1] using hρ.2
  have h2 : ENNReal.ofReal 2 = 2 := ENNReal.ofReal_ofNat 2
  have hint : eLpNorm (fun t : UnitAddCircle ↦ G (toCircle t)) 2 haarAddCircle ^ (2 : ℝ) =
      eLpNorm (fun t : UnitAddCircle ↦ f (ρ * toCircle t)) (ENNReal.ofReal p) haarAddCircle
        ^ p := by
    rw [← h2, eLpNorm_rpow_eq_lintegral two_pos hcG, eLpNorm_rpow_eq_lintegral hp hcf]
    refine lintegral_congr fun t ↦ ?_
    have ht := sphere_subset_closedBall (hmem t)
    rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, (hGg _ ht).2, heq _ (hmem t),
      ← Real.rpow_mul (norm_nonneg _), div_mul_cancel₀ p two_ne_zero]
  rw [hardyNorm_eq_eLpNorm_of_analyticOnNhd hG two_ne_zero, hint]
  gcongr
  exact le_iSup₂ (f := fun r (_ : r ∈ Ioo (0 : ℝ) 1) ↦
    eLpNorm (fun t : UnitAddCircle ↦ f (r * toCircle t)) (ENNReal.ofReal p) haarAddCircle) ρ hρ

/-- A family of functions with `‖G‖₂² ≤ N` is uniformly bounded on the compact sets of the disc. -/
private lemma exists_bound_of_hardyNorm_le {G : ℕ → ℂ → ℂ} {N : ℝ≥0∞} (hN : N ≠ ∞)
    (hG : ∀ n, DifferentiableOn ℂ (G n) (ball 0 1))
    (hGN : ∀ n, hardyNorm 2 (G n) ^ (2 : ℝ) ≤ N) {K : Set ℂ} (hK : K ⊆ ball 0 1)
    (hKc : IsCompact K) : ∃ M, ∀ n, ∀ z ∈ K, ‖G n z‖ ≤ M := by
  obtain ⟨s, hs, hKs⟩ := exists_pos_lt_subset_ball one_pos hKc.isClosed hK
  refine ⟨Real.sqrt (N.toReal / (1 - s ^ 2)), fun n z hz ↦ Real.le_sqrt_of_sq_le ?_⟩
  have hzs : ‖z‖ < s := mem_ball_zero_iff.1 (hKs hz)
  have h1 : 0 < 1 - s ^ 2 := by
    have := pow_lt_one₀ hs.1.le hs.2 two_ne_zero
    linarith
  have hfin : hardyNorm 2 (G n) < ∞ :=
    (ENNReal.rpow_lt_top_iff_of_pos two_pos).1 ((hGN n).trans_lt hN.lt_top)
  have h2 := norm_sq_mul_le ⟨hG n, hfin⟩ (hK hz)
  have h3 : (hardyNorm 2 (G n)).toReal ^ 2 ≤ N.toReal := by
    rw [← Real.rpow_two, ENNReal.toReal_rpow]
    exact ENNReal.toReal_mono hN (hGN n)
  rw [le_div_iff₀ h1]
  refine le_trans ?_ (h2.trans h3)
  gcongr

/-- A bound on the `L²` norms on the circles passes to pointwise limits (Fatou). -/
private lemma hardyNorm_two_le_of_tendsto {G : ℕ → ℂ → ℂ} {H : ℂ → ℂ} {C : ℝ≥0∞}
    (hG : ∀ n, DifferentiableOn ℂ (G n) (ball 0 1)) (hH : DifferentiableOn ℂ H (ball 0 1))
    (hlim : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n ↦ G n z) atTop (𝓝 (H z)))
    (hC : ∀ n, hardyNorm 2 (G n) ≤ C) : hardyNorm 2 H ≤ C := by
  refine iSup₂_le fun r hr ↦ ?_
  have hmem : ∀ t : UnitAddCircle, (r : ℂ) * toCircle t ∈ ball (0 : ℂ) 1 := fun t ↦ by
    simpa [abs_of_pos hr.1] using hr.2
  have hc : ∀ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) →
      AEStronglyMeasurable (fun t : UnitAddCircle ↦ F (r * toCircle t)) haarAddCircle :=
    fun F hF ↦ (hF.continuousOn.comp_continuous
      (continuous_const.mul (continuous_subtypeVal.comp continuous_toCircle))
      hmem).aestronglyMeasurable
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (f := fun n (t : UnitAddCircle) ↦ G n (r * toCircle t))
    (fun n ↦ hc _ (hG n)) _ (hc H hH) (ae_of_all _ fun t ↦ hlim _ (hmem t))).trans ?_
  exact liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦
    (le_iSup₂ (f := fun s (_ : s ∈ Ioo (0 : ℝ) 1) ↦
      eLpNorm (fun t : UnitAddCircle ↦ G n (s * toCircle t)) 2 haarAddCircle) r hr).trans (hC n))

/-- Montel's theorem for the three factors. -/
private lemma exists_subseq_tendsto {B g G : ℕ → ℂ → ℂ} {p : ℝ} (hp : 0 < p) {N : ℝ≥0∞}
    (hN : N ≠ ∞) (hB : ∀ n, DifferentiableOn ℂ (B n) (ball 0 1))
    (hg : ∀ n, DifferentiableOn ℂ (g n) (ball 0 1))
    (hG : ∀ n, DifferentiableOn ℂ (G n) (ball 0 1))
    (hB1 : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, ‖B n z‖ ≤ 1)
    (hgG : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, ‖g n z‖ = ‖G n z‖ ^ (2 / p))
    (hGN : ∀ n, hardyNorm 2 (G n) ^ (2 : ℝ) ≤ N) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ H : ℂ → ℂ × ℂ × ℂ, DifferentiableOn ℂ H (ball 0 1) ∧
      TendstoLocallyUniformlyOn (fun k z ↦ (B (φ k) z, g (φ k) z, G (φ k) z)) H atTop
        (ball 0 1) := by
  have hbd : TauCeti.IsLocallyBoundedOn (fun n z ↦ (B n z, g n z, G n z)) (ball (0 : ℂ) 1) := by
    refine TauCeti.isLocallyBoundedOn_def.2 fun K hK hKc ↦ ?_
    obtain ⟨M, hM⟩ := exists_bound_of_hardyNorm_le hN hG hGN hK hKc
    refine ⟨max 1 (max (M ^ (2 / p)) M), fun n z hz ↦ ?_⟩
    simp only [Prod.norm_def]
    refine max_le_max (hB1 n z (hK hz)) (max_le_max ?_ (hM n z hz))
    rw [hgG n z (hK hz)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hM n z hz) (div_nonneg zero_le_two hp.le)
  obtain ⟨φ, H, hφ, hH, hlim⟩ :=
    TauCeti.montel isOpen_ball (fun n ↦ (hB n).prodMk ((hg n).prodMk (hG n))) hbd
  exact ⟨φ, hφ, H, hH, hlim⟩

/-- **Factorization of F. Riesz**: `|f| = |B| |G|^{2/p}` with `|B| ≤ 1` and `G ∈ H²` without zeros,
`‖G‖₂² ≤ ‖f‖_p^p`. -/
theorem exists_riesz_factorization {p : ℝ} (hp : 0 < p) (hf : MemHardy (ENNReal.ofReal p) f)
    (hf0 : ¬ EqOn f 0 (ball 0 1)) :
    ∃ B G : ℂ → ℂ, DifferentiableOn ℂ B (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ) 1, ‖B z‖ ≤ 1) ∧
      MemHardy 2 G ∧ (∀ z ∈ ball (0 : ℂ) 1, G z ≠ 0) ∧
      (∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ) 1, f z = B z * g z) ∧
        ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ = ‖G z‖ ^ (2 / p)) ∧
      hardyNorm 2 G ^ (2 : ℝ) ≤ hardyNorm (ENNReal.ofReal p) f ^ p := by
  obtain ⟨ρ, hρ, hρ1, hρ0⟩ := exists_seq_radius hf.differentiableOn hf0
  choose B g G hB hg hG hfac hGN using fun n ↦
    exists_factor_radius hp hf.differentiableOn (hρ n) (hρ0 n)
  have hN : hardyNorm (ENNReal.ofReal p) f ^ p ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hp.le hf.hardyNorm_lt_top.ne
  obtain ⟨φ, hφ, H, hH, hlim⟩ := exists_subseq_tendsto hp hN hB hg hG
    (fun n z hz ↦ (hfac n z hz).2.1) (fun n z hz ↦ (hfac n z hz).2.2.2.1) hGN
  have hBd : DifferentiableOn ℂ (fun z ↦ (H z).1) (ball 0 1) := hH.fst
  have hgd : DifferentiableOn ℂ (fun z ↦ (H z).2.1) (ball 0 1) := hH.snd.fst
  have hGd : DifferentiableOn ℂ (fun z ↦ (H z).2.2) (ball 0 1) := hH.snd.snd
  have hBl : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun k ↦ B (φ k) z) atTop (𝓝 (H z).1) :=
    fun z hz ↦ (hlim.tendsto_at hz).fst_nhds
  have hgl : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun k ↦ g (φ k) z) atTop (𝓝 (H z).2.1) :=
    fun z hz ↦ (hlim.tendsto_at hz).snd_nhds.fst_nhds
  have hGl : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun k ↦ G (φ k) z) atTop (𝓝 (H z).2.2) :=
    fun z hz ↦ (hlim.tendsto_at hz).snd_nhds.snd_nhds
  have hfBg : ∀ z ∈ ball (0 : ℂ) 1, f z = (H z).1 * (H z).2.1 := fun z hz ↦ by
    refine tendsto_nhds_unique ?_ ((hBl z hz).mul (hgl z hz))
    have hcont : ContinuousAt f z :=
      (hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).continuousAt
    have h : Tendsto (fun k ↦ (ρ (φ k) : ℂ) * z) atTop (𝓝 z) := by
      simpa using ((Complex.continuous_ofReal.tendsto 1).comp
        (hρ1.comp hφ.tendsto_atTop)).mul_const z
    exact (hcont.tendsto.comp h).congr fun k ↦ (hfac (φ k) z hz).1
  have hgne : ∀ z ∈ ball (0 : ℂ) 1, (H z).2.1 ≠ 0 := by
    have huc : UniformContinuous fun x : ℂ × ℂ × ℂ ↦ x.2.1 :=
      uniformContinuous_fst.comp uniformContinuous_snd
    have hconv : TendstoLocallyUniformlyOn (fun k ↦ g (φ k)) (fun z ↦ (H z).2.1) atTop
        (ball 0 1) := huc.comp_tendstoLocallyUniformlyOn hlim
    refine (TauCeti.hurwitz isOpen_ball (convex_ball 0 1).isPreconnected
      (Eventually.of_forall fun k ↦ hg (φ k)) hconv
      (Frequently.of_forall fun k z hz ↦ (hfac (φ k) z hz).2.2.1)).resolve_right fun h ↦ hf0 ?_
    intro z hz
    rw [hfBg z hz, h z hz, mul_zero, Pi.zero_apply]
  have hpow : ∀ z ∈ ball (0 : ℂ) 1, ‖(H z).2.1‖ = ‖(H z).2.2‖ ^ (2 / p) ∧
      ‖(H z).2.2‖ = ‖(H z).2.1‖ ^ (p / 2) := fun z hz ↦ by
    constructor
    · refine tendsto_nhds_unique (hgl z hz).norm (((hGl z hz).norm.rpow_const
        (Or.inr (div_nonneg zero_le_two hp.le))).congr fun k ↦ ?_)
      exact (hfac (φ k) z hz).2.2.2.1.symm
    · refine tendsto_nhds_unique (hGl z hz).norm (((hgl z hz).norm.rpow_const
        (Or.inr (div_nonneg hp.le zero_le_two))).congr fun k ↦ ?_)
      exact (hfac (φ k) z hz).2.2.2.2.symm
  have hnorm : hardyNorm 2 (fun z ↦ (H z).2.2) ^ (2 : ℝ) ≤
      hardyNorm (ENNReal.ofReal p) f ^ p := by
    refine (ENNReal.le_rpow_inv_iff two_pos).1
      (hardyNorm_two_le_of_tendsto (fun k ↦ hG (φ k)) hGd hGl fun k ↦ ?_)
    exact (ENNReal.le_rpow_inv_iff two_pos).2 (hGN (φ k))
  refine ⟨fun z ↦ (H z).1, fun z ↦ (H z).2.2, hBd, fun z hz ↦ ?_, ⟨hGd, ?_⟩, fun z hz ↦ ?_,
    ⟨fun z ↦ (H z).2.1, hgd, hfBg, fun z hz ↦ (hpow z hz).1⟩, hnorm⟩
  · exact le_of_tendsto' (hBl z hz).norm fun k ↦ (hfac (φ k) z hz).2.1
  · exact (ENNReal.rpow_lt_top_iff_of_pos two_pos).1 (hnorm.trans_lt hN.lt_top)
  · have h : 0 < ‖(H z).2.2‖ := by
      rw [(hpow z hz).2]
      exact Real.rpow_pos_of_pos (norm_pos_iff.2 (hgne z hz)) _
    exact norm_pos_iff.1 h

end ContractiveHardy
