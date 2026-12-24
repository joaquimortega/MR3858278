/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ContractiveHardy.Bergman.Basic

/-!
# The exponents in (6) and (17) cannot be improved

The test functions are those of the paper: `(1 - r z)^{-2/p}`, `r → 1⁻`, for (6), and `1 + ε z`,
`ε → 0⁺`, for (17).
-/

open MeasureTheory Metric Set Filter Topology AddCircle
open scoped ENNReal NNReal Real

public section

namespace ContractiveHardy

variable {α β p q : ℝ}

omit α β p q in
private lemma analyticOnNhd_one_add_mul_cpow {w : ℂ} (hw : ‖w‖ < 1) (c : ℂ) :
    AnalyticOnNhd ℂ (fun z ↦ (1 + w * z) ^ c) (closedBall 0 1) := by
  intro z hz
  refine (analyticAt_const.add (analyticAt_const.mul analyticAt_id)).cpow analyticAt_const
    (Complex.mem_slitPlane_of_norm_lt_one ?_)
  rw [mem_closedBall_zero_iff] at hz
  change ‖w * z‖ < 1
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans_lt hw

omit α β p q in
private lemma norm_one_add_mul_cpow (w z : ℂ) (s : ℝ) :
    ‖(1 + w * z) ^ (s : ℂ)‖ = ‖1 + w * z‖ ^ s :=
  Complex.norm_cpow_real _ _

omit α β p q in
private lemma coeffNorm_sq (α : ℝ) (f : ℂ → ℂ) :
    coeffNorm α f ^ (2 : ℝ) =
      ∑' n, ENNReal.ofReal (‖taylorCoeff f n‖ ^ 2 / binomCoeff α n) := by
  rw [coeffNorm, one_div, ENNReal.rpow_inv_rpow two_ne_zero]

omit α β p q in
/-- The coefficients of `(1 - r z)^{-α}`. -/
private lemma taylorCoeff_kernel (α : ℝ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    taylorCoeff (fun z ↦ (1 + (-r : ℂ) * z) ^ ((-α : ℝ) : ℂ)) n =
      (binomCoeff α n : ℂ) * (r : ℂ) ^ n := by
  refine taylorCoeff_eq_of_hasSum (a := fun n ↦ (binomCoeff α n : ℂ) * (r : ℂ) ^ n)
    (fun z hz ↦ ?_) n
  rw [mem_ball_zero_iff] at hz
  have h1 : ‖(r : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    exact (mul_le_of_le_one_right hr.1.le hz.le).trans_lt hr.2
  have h := hasSum_binomCoeff α h1
  rw [one_div, ← Complex.cpow_neg] at h
  rw [neg_mul, ← sub_eq_add_neg, Complex.ofReal_neg]
  refine h.congr_fun fun n ↦ ?_
  rw [mul_pow, mul_assoc]

omit α β p q in
private lemma exp_neg_one_le_pow {N : ℕ} (hN : 1 ≤ N) :
    Real.exp (-1) ≤ (1 - 1 / ((N : ℝ) + 1)) ^ N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : 1 - 1 / ((N : ℝ) + 1) = (1 + 1 / (N : ℝ))⁻¹ := by
    field_simp
    ring
  have h2 : (1 + 1 / (N : ℝ)) ^ N ≤ Real.exp 1 := by
    refine (pow_le_pow_left₀ (by positivity) ?_ N).trans_eq
      (show Real.exp (1 / N) ^ N = Real.exp 1 by
        rw [← Real.exp_natCast_mul, mul_one_div_cancel hN0.ne'])
    rw [add_comm]
    exact Real.add_one_le_exp _
  rw [h1, inv_pow, Real.exp_neg]
  exact inv_anti₀ (by positivity) h2

omit p q β α in
/-- A lower bound for the partial sums of a series with terms of order `(n + 1)^{γ - 1}`. -/
private lemma mul_rpow_le_sum_range {a : ℕ → ℝ} {c γ α : ℝ} (hγ : α < γ) (hα : 1 < α)
    (hc : 0 ≤ c) (N : ℕ) (h : ∀ n ≤ N, c * ((n : ℝ) + 1) ^ (γ - 1) ≤ a n) :
    c * (((N : ℝ) + 1) / 2) ^ γ ≤ ∑ n ∈ Finset.range (N + 1), a n := by
  set y : ℝ := ((N : ℝ) + 1) / 2 with hy
  have hy0 : 0 < y := by positivity
  set M := N / 2
  have hsub : Finset.Ico M (N + 1) ⊆ Finset.range (N + 1) := fun n hn ↦ by
    rw [Finset.mem_Ico] at hn
    exact Finset.mem_range.2 hn.2
  have ha : ∀ n ∈ Finset.range (N + 1), 0 ≤ a n := fun n hn ↦
    le_trans (by positivity) (h n (by rw [Finset.mem_range] at hn; lia))
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ ↦ ha n hn)
  have hterm : ∀ n ∈ Finset.Ico M (N + 1), c * y ^ (γ - 1) ≤ a n := fun n hn ↦ by
    rw [Finset.mem_Ico] at hn
    refine le_trans ?_ (h n (by lia))
    have : (N : ℝ) + 1 ≤ 2 * ((n : ℝ) + 1) := by exact_mod_cast (show N + 1 ≤ 2 * (n + 1) by lia)
    have : y ≤ (n : ℝ) + 1 := by rw [hy]; linarith
    gcongr
    linarith
  refine le_trans ?_ (Finset.card_nsmul_le_sum _ _ _ hterm)
  have hcard : y ≤ ((Finset.Ico M (N + 1)).card : ℝ) := by
    have : N + 1 ≤ 2 * (N + 1 - M) := by lia
    have : (N : ℝ) + 1 ≤ 2 * ((N + 1 - M : ℕ) : ℝ) := by exact_mod_cast this
    rw [Nat.card_Ico, hy]
    linarith
  rw [nsmul_eq_mul]
  calc c * y ^ γ = y * (c * y ^ (γ - 1)) := by
        rw [Real.rpow_sub_one hy0.ne']
        field_simp
    _ ≤ _ := by gcongr

/-- Testing (7) on `(1 - r z)^{-2/p}` gives an inequality between two series. -/
private lemma tsum_kernel_le (hα : 1 < α) (hp : 0 < p) (hβ : 1 ≤ β) {C : ℝ≥0}
    (h : ∀ f : ℂ → ℂ, MemHardy (ENNReal.ofReal p) f →
      bergmanNorm (ENNReal.ofReal (p * α)) β f ≤ C * hardyNorm (ENNReal.ofReal p) f)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∑' n, ENNReal.ofReal ((binomCoeff α n * r ^ n) ^ 2 / binomCoeff β n) ≤
      ((C : ℝ≥0∞) ^ (p * α / 2)) ^ (2 : ℝ) * ENNReal.ofReal (1 - r ^ 2)⁻¹ ^ α := by
  have hα0 : 0 < α := by linarith
  have hw : ‖(-r : ℂ)‖ < 1 := by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    exact hr.2
  set g : ℂ → ℂ := fun z ↦ (1 + (-r : ℂ) * z) ^ ((-(2 / p) : ℝ) : ℂ) with hgdef
  set G : ℝ → ℂ → ℂ := fun γ z ↦ (1 + (-r : ℂ) * z) ^ ((-γ : ℝ) : ℂ)
  have hg : AnalyticOnNhd ℂ g (closedBall 0 1) := analyticOnNhd_one_add_mul_cpow hw _
  have hG : ∀ γ, AnalyticOnNhd ℂ (G γ) (closedBall 0 1) := fun γ ↦
    analyticOnNhd_one_add_mul_cpow hw _
  have hGd : ∀ γ, DifferentiableOn ℂ (G γ) (ball 0 1) := fun γ ↦
    (hG γ).differentiableOn.mono ball_subset_closedBall
  have hrel : ∀ γ : ℝ, ∀ z ∈ closedBall (0 : ℂ) 1, ‖G γ z‖ = ‖g z‖ ^ (p * γ / 2) := by
    intro γ z _
    simp only [G, hgdef, norm_one_add_mul_cpow]
    rw [← Real.rpow_mul (norm_nonneg _)]
    congr 1
    field_simp
  have hnorm : ∀ γ : ℝ, 0 < γ → ∀ δ : ℝ, 1 ≤ δ →
      coeffNorm δ (G γ) = bergmanNorm (ENNReal.ofReal (p * γ)) δ g ^ (p * γ / 2) := by
    intro γ hγ δ hδ
    rw [coeffNorm_eq_bergmanNorm hδ (hGd γ)]
    have h1 := bergmanNorm_eq_rpow_of_norm_eq hδ two_pos (mul_pos hp hγ) one_pos hg (hG γ)
      (hrel γ)
    rwa [mul_one, mul_one, ENNReal.ofReal_ofNat] at h1
  have h1 := hnorm 1 one_pos 1 le_rfl
  have h2 := hnorm α hα0 β hβ
  rw [mul_one] at h1
  have hH : bergmanNorm (ENNReal.ofReal p) 1 g = hardyNorm (ENNReal.ofReal p) g := by
    rw [bergmanNorm, ite_eq_left rfl]
  rw [hH, coeffNorm_one_eq_hardyNorm (hGd 1)] at h1
  have hfin : hardyNorm (ENNReal.ofReal p) g < ∞ := by
    have h3 : hardyNorm 2 (G 1) < ∞ := by
      rw [hardyNorm_eq_eLpNorm_of_analyticOnNhd (hG 1) two_ne_zero]
      have hc : Continuous fun t : UnitAddCircle ↦ G 1 (toCircle t) :=
        (hG 1).continuousOn.comp_continuous
          (continuous_subtypeVal.comp continuous_toCircle) fun t ↦ by simp
      exact (hc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).eLpNorm_lt_top
    rw [h1] at h3
    exact lt_top_iff_ne_top.2 fun htop ↦ by
      rw [htop, ENNReal.top_rpow_of_pos (div_pos hp two_pos)] at h3
      exact lt_irrefl _ h3
  have hmem : MemHardy (ENNReal.ofReal p) g :=
    ⟨hg.differentiableOn.mono ball_subset_closedBall, hfin⟩
  have hS1 : hardyNorm (ENNReal.ofReal p) g ^ (p / 2 : ℝ) = coeffNorm 1 (G 1) := by
    rw [coeffNorm_one_eq_hardyNorm (hGd 1), h1]
  have hmain : coeffNorm β (G α) ≤ (C : ℝ≥0∞) ^ (p * α / 2) * coeffNorm 1 (G 1) ^ α := by
    rw [h2, ← hS1, ← ENNReal.rpow_mul, show p / 2 * α = p * α / 2 by ring,
      ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    exact ENNReal.rpow_le_rpow (h g hmem) (by positivity)
  have h4 := ENNReal.rpow_le_rpow hmain zero_le_two
  rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul (coeffNorm 1 (G 1)),
    mul_comm α, ENNReal.rpow_mul (coeffNorm 1 (G 1)), coeffNorm_sq, coeffNorm_sq] at h4
  have hr2 : r ^ 2 < 1 := pow_lt_one₀ hr.1.le hr.2 two_ne_zero
  have hser : ∑' n, ENNReal.ofReal (‖taylorCoeff (G 1) n‖ ^ 2 / binomCoeff 1 n) =
      ENNReal.ofReal (1 - r ^ 2)⁻¹ := by
    rw [← tsum_geometric_of_lt_one (sq_nonneg r) hr2, ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ by positivity) (summable_geometric_of_lt_one (sq_nonneg r) hr2)]
    refine tsum_congr fun n ↦ ?_
    simp only [G, taylorCoeff_kernel 1 hr, binomCoeff_one, Complex.ofReal_one, one_mul, div_one,
      norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    rw [← pow_mul, ← pow_mul, mul_comm]
  rw [hser] at h4
  refine le_trans (le_of_eq (tsum_congr fun n ↦ ?_)) h4
  simp only [G, taylorCoeff_kernel α hr, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hr.1.le, Real.norm_of_nonneg (binomCoeff_pos hα0 n).le]

/-- **(6) is best possible**: if (7) holds with some constant `C`, then `β ≥ α`. In particular this
is
so if it holds with `C = 1`. -/
theorem le_of_forall_bergmanNorm_le (hα : 1 < α) (hp : 0 < p) (hβ : 1 ≤ β) {C : ℝ≥0}
    (h : ∀ f : ℂ → ℂ, MemHardy (ENNReal.ofReal p) f →
      bergmanNorm (ENNReal.ofReal (p * α)) β f ≤ C * hardyNorm (ENNReal.ofReal p) f) : α ≤ β := by
  by_contra hlt
  rw [not_le] at hlt
  have hα0 : 0 < α := by linarith
  obtain ⟨c₁, d₁, hc₁, -, hb₁⟩ := exists_binomCoeff_bounds hα0
  obtain ⟨d₂, c₂, -, hc₂, hb₂⟩ := exists_binomCoeff_bounds (show 0 < β by linarith)
  set γ := 2 * α - β with hγ
  set K : ℝ≥0∞ := ((C : ℝ≥0∞) ^ (p * α / 2)) ^ (2 : ℝ) with hK
  have hKt : K ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg zero_le_two
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top)
  set c := c₁ ^ 2 / c₂ * Real.exp (-1) with hcdef
  have hc : 0 < c := by positivity
  -- the partial sums up to `N`, with `r² = 1 - 1 / (N + 1)`
  have key : ∀ N : ℕ, 1 ≤ N →
      c * (((N : ℝ) + 1) / 2) ^ γ ≤ K.toReal * ((N : ℝ) + 1) ^ α := by
    intro N hN
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    set x : ℝ := 1 - 1 / (N + 1) with hx
    have hx0 : 0 < x := by
      rw [hx, sub_pos, div_lt_one (by positivity)]
      linarith
    have hx1 : x < 1 := by
      have : (0 : ℝ) < 1 / (N + 1) := by positivity
      linarith
    have hr : √x ∈ Ioo (0 : ℝ) 1 :=
      ⟨Real.sqrt_pos.2 hx0, (Real.sqrt_lt' one_pos).2 (by simpa using hx1)⟩
    have h1 := tsum_kernel_le hα hp hβ h hr
    have h2 : (1 - √x ^ 2)⁻¹ = (N : ℝ) + 1 := by
      rw [Real.sq_sqrt hx0.le, hx, sub_sub_cancel, one_div, inv_inv]
    rw [h2, ENNReal.ofReal_rpow_of_pos (by positivity), ← hK] at h1
    have h3 : ∑ n ∈ Finset.range (N + 1),
        (binomCoeff α n * √x ^ n) ^ 2 / binomCoeff β n ≤ K.toReal * ((N : ℝ) + 1) ^ α := by
      have h4 := (sum_le_tsum (Finset.range (N + 1))).trans h1
      have hnn : ∀ n, 0 ≤ (binomCoeff α n * √x ^ n) ^ 2 / binomCoeff β n := fun n ↦
        div_nonneg (sq_nonneg _) (binomCoeff_pos (by linarith) n).le
      rw [← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hnn n] at h4
      have h5 := ENNReal.toReal_mono (ENNReal.mul_ne_top hKt ENNReal.ofReal_ne_top) h4
      rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun n _ ↦ hnn n), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity)] at h5
    refine le_trans ?_ h3
    refine mul_rpow_le_sum_range (by linarith) hα hc.le N fun n hn ↦ ?_
    have hpow : Real.exp (-1) ≤ (√x ^ n) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hx0.le]
      exact (exp_neg_one_le_pow hN).trans (pow_le_pow_of_le_one hx0.le hx1.le hn)
    have hn1 : (0 : ℝ) < n + 1 := by positivity
    have h6 : (c₁ * ((n : ℝ) + 1) ^ (α - 1)) ^ 2 / (c₂ * ((n : ℝ) + 1) ^ (β - 1)) =
        c₁ ^ 2 / c₂ * ((n : ℝ) + 1) ^ (γ - 1) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hn1.le, mul_div_mul_comm, ← Real.rpow_sub hn1, hγ]
      congr 2
      push_cast
      ring
    calc c * ((n : ℝ) + 1) ^ (γ - 1)
        = (c₁ * ((n : ℝ) + 1) ^ (α - 1)) ^ 2 / (c₂ * ((n : ℝ) + 1) ^ (β - 1))
          * Real.exp (-1) := by rw [h6, hcdef]; ring
      _ ≤ binomCoeff α n ^ 2 / binomCoeff β n * (√x ^ n) ^ 2 := by
          have hβn := binomCoeff_pos (show 0 < β by linarith) n
          gcongr
          exacts [(hb₁ n).1, (hb₂ n).2]
      _ = (binomCoeff α n * √x ^ n) ^ 2 / binomCoeff β n := by ring
  have hlim : Tendsto (fun N : ℕ ↦ c * (1 / 2) ^ γ * ((N : ℝ) + 1) ^ (γ - α)) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity) ((tendsto_rpow_atTop (by linarith)).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
  obtain ⟨N, hN1, hN2⟩ := ((hlim.eventually_gt_atTop K.toReal).and (eventually_ge_atTop 1)).exists
  have hN0 : (0 : ℝ) < N + 1 := by positivity
  have h1 := key N hN2
  have h2 : c * (((N : ℝ) + 1) / 2) ^ γ =
      c * (1 / 2) ^ γ * ((N : ℝ) + 1) ^ (γ - α) * ((N : ℝ) + 1) ^ α := by
    rw [show ((N : ℝ) + 1) / 2 = 1 / 2 * ((N : ℝ) + 1) by ring,
      Real.mul_rpow one_half_pos.le hN0.le, mul_assoc (c * _), ← Real.rpow_add hN0,
      sub_add_cancel, mul_assoc, hcdef]
    ring
  rw [h2] at h1
  exact absurd (le_of_mul_le_mul_right h1 (Real.rpow_pos_of_pos hN0 α)) (not_le.2 hN1)

omit α p in
/-- Testing (17) on `1 + ε z`. -/
private lemma one_add_sq_le_of_hardyNorm_le (hq : 0 < q) (hβ : 0 < β) {ε : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) 1)
    (h : hardyNorm (ENNReal.ofReal q) (fun z ↦ 1 + (ε : ℂ) * z) ≤
      dirichletNorm β (fun z ↦ 1 + (ε : ℂ) * z)) :
    1 + (q / 2 * ε) ^ 2 ≤ (1 + β * ε ^ 2) ^ (q / 2) := by
  set f : ℂ → ℂ := fun z ↦ 1 + (ε : ℂ) * z with hfdef
  set F : ℂ → ℂ := fun z ↦ (1 + (ε : ℂ) * z) ^ ((q / 2 : ℝ) : ℂ) with hFdef
  have hw : ‖(ε : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hε.1.le]
    exact hε.2
  have hf : AnalyticOnNhd ℂ f (closedBall 0 1) := fun z _ ↦
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have hF : AnalyticOnNhd ℂ F (closedBall 0 1) := analyticOnNhd_one_add_mul_cpow hw _
  have hFd : DifferentiableOn ℂ F (ball 0 1) := hF.differentiableOn.mono ball_subset_closedBall
  have hFf : hardyNorm 2 F = hardyNorm (ENNReal.ofReal q) f ^ (q / 2) := by
    have h1 := bergmanNorm_eq_rpow_of_norm_eq (le_refl (1 : ℝ)) two_pos hq one_pos hf hF
      fun z _ ↦ norm_one_add_mul_cpow _ _ _
    simpa [bergmanNorm] using h1
  -- the coefficients of `f`
  set a : ℕ → ℂ := fun n ↦ if n = 0 then 1 else if n = 1 then (ε : ℂ) else 0 with ha
  have ha2 : ∀ n ∉ Finset.range 2, a n = 0 := fun n hn ↦ by
    rw [Finset.mem_range] at hn
    simp only [ha]
    rw [ite_eq_right (by lia), ite_eq_right (by lia)]
  have hcoeff : ∀ n, taylorCoeff f n = a n := by
    refine taylorCoeff_eq_of_hasSum fun z _ ↦ ?_
    have h1 : HasSum (fun n ↦ a n * z ^ n) (∑ n ∈ Finset.range 2, a n * z ^ n) :=
      hasSum_sum_of_ne_finset_zero fun n hn ↦ by rw [ha2 n hn, zero_mul]
    simpa [Finset.sum_range_succ, ha, hfdef] using h1
  have hD : dirichletNorm β f ^ (2 : ℝ) = ENNReal.ofReal (1 + β * ε ^ 2) := by
    rw [dirichletNorm, one_div, ENNReal.rpow_inv_rpow two_ne_zero,
      tsum_eq_sum (s := Finset.range 2) fun n hn ↦ by simp [hcoeff, ha2 n hn]]
    rw [Finset.sum_range_succ, Finset.sum_range_one, hcoeff, hcoeff]
    simp only [ha, ite_eq_left, one_ne_zero, ite_false, norm_one, one_pow, binomCoeff_zero,
      mul_one, Complex.norm_real, Real.norm_of_nonneg hε.1.le, binomCoeff_index_one]
    rw [← ENNReal.ofReal_add one_pos.le (by positivity), mul_comm]
  -- the first two coefficients of `F`
  have h0 : taylorCoeff F 0 = 1 := by simp [taylorCoeff, hFdef]
  have h1 : taylorCoeff F 1 = ((q / 2 * ε : ℝ) : ℂ) := by
    have hd : HasDerivAt F (((q / 2 : ℝ) : ℂ) * (ε : ℂ)) 0 := by
      have h2 : HasDerivAt (fun z : ℂ ↦ 1 + (ε : ℂ) * z) (ε : ℂ) 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (ε : ℂ)).const_add 1
      have h3 := h2.cpow_const (c := ((q / 2 : ℝ) : ℂ)) (by simp)
      rw [hFdef]
      simpa using h3
    rw [taylorCoeff, iteratedDeriv_one, hd.deriv]
    simp
  have hlow : ENNReal.ofReal (1 + (q / 2 * ε) ^ 2) ≤ hardyNorm 2 F ^ (2 : ℝ) := by
    rw [← coeffNorm_one_eq_hardyNorm hFd, coeffNorm_sq]
    refine le_trans (le_of_eq ?_) (sum_le_tsum (Finset.range 2))
    rw [Finset.sum_range_succ, Finset.sum_range_one, h0, h1, binomCoeff_one, binomCoeff_one,
      Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by positivity) hε.1.le), norm_one,
      one_pow, div_one, div_one, ← ENNReal.ofReal_add one_pos.le (sq_nonneg _)]
  have hup : hardyNorm 2 F ^ (2 : ℝ) ≤ ENNReal.ofReal ((1 + β * ε ^ 2) ^ (q / 2)) := by
    rw [hFf, ← ENNReal.rpow_mul, mul_comm, ENNReal.rpow_mul,
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← hD]
    gcongr
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hlow.trans hup)

/-- If (17) holds, then `β ≥ q / 2`. -/
theorem half_le_of_forall_hardyNorm_le (hq : 0 < q) (hβ : 0 < β)
    (h : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) →
      hardyNorm (ENNReal.ofReal q) f ≤ dirichletNorm β f) : q / 2 ≤ β := by
  have key : ∀ ε ∈ Ioo (0 : ℝ) 1, 1 + (q / 2 * ε) ^ 2 ≤ (1 + β * ε ^ 2) ^ (q / 2) :=
    fun ε hε ↦ one_add_sq_le_of_hardyNorm_le hq hβ hε (h _ (by fun_prop))
  set φ : ℝ → ℝ := fun t ↦ (1 + β * t) ^ (q / 2) - (q / 2) ^ 2 * t
  have hd : HasDerivAt φ (β * (q / 2) - (q / 2) ^ 2) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + β * t) β 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul β).const_add 1
    have h2 := (h1.rpow_const (p := q / 2) (Or.inl (by simp))).sub
      ((hasDerivAt_id (0 : ℝ)).const_mul ((q / 2) ^ 2))
    exact h2.congr_deriv (by simp)
  have h0 : 0 ≤ β * (q / 2) - (q / 2) ^ 2 := by
    refine ge_of_tendsto hd.tendsto_slope_zero_right ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    have h1 := key √t ⟨Real.sqrt_pos.2 ht.1, (Real.sqrt_lt' one_pos).2 (by simpa using ht.2)⟩
    rw [mul_pow, Real.sq_sqrt ht.1.le] at h1
    have h2 : φ 0 = 1 := by simp [φ]
    rw [zero_add, smul_eq_mul, h2]
    refine mul_nonneg (inv_nonneg.2 ht.1.le) ?_
    simp only [φ]
    linarith
  have h1 : 0 < q / 2 := by positivity
  nlinarith [h1]

end ContractiveHardy
