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

/-- The powers `(1 + w z)^c` with `|w| < 1` are analytic on the closed disc. -/
private lemma analyticOnNhd_one_add_mul_cpow {w : ℂ} (hw : ‖w‖ < 1) (c : ℂ) :
    AnalyticOnNhd ℂ (fun z ↦ (1 + w * z) ^ c) (closedBall 0 1) := by
  intro z hz
  refine (analyticAt_const.add (analyticAt_const.mul analyticAt_id)).cpow analyticAt_const
    (Complex.mem_slitPlane_of_norm_lt_one ?_)
  change ‖w * z‖ < 1
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.1 hz)).trans_lt hw

/-- The modulus of a real power of `1 + w z`. -/
private lemma norm_one_add_mul_cpow (w z : ℂ) (s : ℝ) :
    ‖(1 + w * z) ^ (s : ℂ)‖ = ‖1 + w * z‖ ^ s :=
  Complex.norm_cpow_real _ _

/-- The test functions `(1 - r z)^{-γ}` for (6). -/
private noncomputable def kernel (r γ : ℝ) (z : ℂ) : ℂ := (1 + (-r : ℂ) * z) ^ ((-γ : ℝ) : ℂ)

/-- The test functions are analytic on the closed disc. -/
private lemma analyticOnNhd_kernel {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (γ : ℝ) :
    AnalyticOnNhd ℂ (kernel r γ) (closedBall 0 1) :=
  analyticOnNhd_one_add_mul_cpow (by simpa [abs_of_pos hr.1] using hr.2) _

/-- The coefficients of `(1 - r z)^{-γ}`. -/
private lemma taylorCoeff_kernel (γ : ℝ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    taylorCoeff (kernel r γ) n = (binomCoeff γ n : ℂ) * (r : ℂ) ^ n := by
  refine taylorCoeff_eq_of_hasSum (a := fun n ↦ (binomCoeff γ n : ℂ) * (r : ℂ) ^ n)
    (fun z hz ↦ ?_) n
  have h := hasSum_binomCoeff γ (mem_ball_zero_iff.1 (mul_mem_ball (Ioo_subset_Icc_self hr) hz))
  rw [one_div, ← Complex.cpow_neg] at h
  rw [kernel, neg_mul, ← sub_eq_add_neg, Complex.ofReal_neg]
  exact h.congr_fun fun n ↦ by rw [mul_pow, mul_assoc]

/-- `(1 - 1 / (N + 1))^N ≥ 1 / e`. -/
private lemma exp_neg_one_le_pow {N : ℕ} (hN : 1 ≤ N) :
    Real.exp (-1) ≤ (1 - 1 / ((N : ℝ) + 1)) ^ N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : 1 - 1 / ((N : ℝ) + 1) = (1 + 1 / (N : ℝ))⁻¹ := by
    field_simp
    ring
  rw [h1, inv_pow, Real.exp_neg]
  exact inv_anti₀ (by positivity) (Real.one_add_div_pow_le_exp (by linarith))

/-- A lower bound for the partial sums of a series with terms of order `(n + 1)^{γ - 1}`. -/
private lemma mul_rpow_le_sum_range {a : ℕ → ℝ} {c γ : ℝ} (hγ : 1 ≤ γ)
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

/-- The `H²` norm of `(1 - r z)^{-1}`. -/
private lemma coeffNorm_one_kernel_rpow_two {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    coeffNorm 1 (kernel r 1) ^ (2 : ℝ) = ENNReal.ofReal (1 - r ^ 2)⁻¹ := by
  have hr2 : r ^ 2 < 1 := pow_lt_one₀ hr.1.le hr.2 two_ne_zero
  rw [coeffNorm_rpow_two, ← tsum_geometric_of_lt_one (sq_nonneg r) hr2,
    ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)
      (summable_geometric_of_lt_one (sq_nonneg r) hr2)]
  refine tsum_congr fun n ↦ ?_
  simp only [taylorCoeff_kernel 1 hr, binomCoeff_one, Complex.ofReal_one, one_mul, div_one,
    norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
  rw [← pow_mul, ← pow_mul, mul_comm]

/-- The coefficient norms of `(1 - r z)^{-γ}` are powers of Bergman norms of
`(1 - r z)^{-2/p}`. -/
private lemma coeffNorm_kernel (hp : 0 < p) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {γ δ : ℝ}
    (hγ : 0 < γ) (hδ : 1 ≤ δ) :
    coeffNorm δ (kernel r γ) =
      bergmanNorm (ENNReal.ofReal (p * γ)) δ (kernel r (2 / p)) ^ (p * γ / 2) := by
  have hk := analyticOnNhd_kernel hr
  rw [coeffNorm_eq_bergmanNorm hδ ((hk γ).differentiableOn.mono ball_subset_closedBall)]
  have h := bergmanNorm_eq_rpow_of_norm_eq hδ two_pos (mul_pos hp hγ) one_pos (hk (2 / p)) (hk γ)
    fun z _ ↦ by
      simp only [kernel, norm_one_add_mul_cpow]
      rw [← Real.rpow_mul (norm_nonneg _)]
      congr 1
      field_simp
  rwa [mul_one, mul_one, ENNReal.ofReal_ofNat] at h

/-- Testing (7) on `(1 - r z)^{-2/p}` gives an inequality between two series. -/
private lemma tsum_kernel_le (hα : 1 < α) (hp : 0 < p) (hβ : 1 ≤ β) {C : ℝ≥0}
    (h : ∀ f : ℂ → ℂ, MemHardy (ENNReal.ofReal p) f →
      bergmanNorm (ENNReal.ofReal (p * α)) β f ≤ C * hardyNorm (ENNReal.ofReal p) f)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∑' n, ENNReal.ofReal ((binomCoeff α n * r ^ n) ^ 2 / binomCoeff β n) ≤
      ((C : ℝ≥0∞) ^ (p * α / 2)) ^ (2 : ℝ) * ENNReal.ofReal (1 - r ^ 2)⁻¹ ^ α := by
  have hα0 : 0 < α := by linarith
  have h1 := coeffNorm_kernel hp hr one_pos le_rfl
  rw [mul_one, bergmanNorm_one] at h1
  have hmain : coeffNorm β (kernel r α) ≤
      (C : ℝ≥0∞) ^ (p * α / 2) * coeffNorm 1 (kernel r 1) ^ α := by
    rw [coeffNorm_kernel hp hr hα0 hβ, h1, ← ENNReal.rpow_mul,
      show p / 2 * α = p * α / 2 by ring, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    exact ENNReal.rpow_le_rpow (h _ (memHardy_of_analyticOnNhd (analyticOnNhd_kernel hr _) _))
      (by positivity)
  have h4 := ENNReal.rpow_le_rpow hmain zero_le_two
  rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul (coeffNorm 1 _),
    mul_comm α, ENNReal.rpow_mul (coeffNorm 1 _), coeffNorm_one_kernel_rpow_two hr,
    coeffNorm_rpow_two] at h4
  refine le_trans (le_of_eq (tsum_congr fun n ↦ ?_)) h4
  simp only [taylorCoeff_kernel α hr, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hr.1.le, Real.norm_of_nonneg (binomCoeff_pos hα0 n).le]

/-- The inequality of `tsum_kernel_le` for `r² = 1 - 1 / (N + 1)`, with the sum over `n ≤ N`. -/
private lemma sum_kernel_le (hα : 1 < α) (hp : 0 < p) (hβ : 1 ≤ β) {C : ℝ≥0}
    (h : ∀ f : ℂ → ℂ, MemHardy (ENNReal.ofReal p) f →
      bergmanNorm (ENNReal.ofReal (p * α)) β f ≤ C * hardyNorm (ENNReal.ofReal p) f)
    {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.range (N + 1),
        Real.exp (-1) * (binomCoeff α n ^ 2 / binomCoeff β n) ≤
      (((C : ℝ≥0∞) ^ (p * α / 2)) ^ (2 : ℝ)).toReal * ((N : ℝ) + 1) ^ α := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set x : ℝ := 1 - 1 / (N + 1) with hx
  have hx0 : 0 < x := by
    rw [hx, sub_pos, div_lt_one (by positivity)]
    linarith
  have hx1 : x < 1 := sub_lt_self _ (by positivity)
  have h1 := tsum_kernel_le hα hp hβ h (r := √x)
    ⟨Real.sqrt_pos.2 hx0, (Real.sqrt_lt' one_pos).2 (by simpa using hx1)⟩
  have h2 : (1 - √x ^ 2)⁻¹ = (N : ℝ) + 1 := by
    rw [Real.sq_sqrt hx0.le, hx, sub_sub_cancel, one_div, inv_inv]
  rw [h2, ENNReal.ofReal_rpow_of_pos (by positivity)] at h1
  have hβn : ∀ n, 0 < binomCoeff β n := binomCoeff_pos (by linarith)
  have hnn : ∀ n, 0 ≤ (binomCoeff α n * √x ^ n) ^ 2 / binomCoeff β n := fun n ↦
    div_nonneg (sq_nonneg _) (hβn n).le
  have h4 := (sum_le_tsum (Finset.range (N + 1))).trans h1
  rw [← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hnn n] at h4
  have h5 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg zero_le_two
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top)) ENNReal.ofReal_ne_top) h4
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun n _ ↦ hnn n), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)] at h5
  refine (Finset.sum_le_sum fun n hn ↦ ?_).trans h5
  have hpow : Real.exp (-1) ≤ (√x ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hx0.le]
    exact (exp_neg_one_le_pow hN).trans
      (pow_le_pow_of_le_one hx0.le hx1.le (Finset.mem_range_succ_iff.1 hn))
  rw [mul_pow, mul_div_right_comm, mul_comm]
  exact mul_le_mul_of_nonneg_left hpow (div_nonneg (sq_nonneg _) (hβn n).le)

/-- **(6) is best possible**: if (7) holds with some constant `C`, then `β ≥ α`. In particular this
is so if it holds with `C = 1`. -/
theorem le_of_forall_bergmanNorm_le (hα : 1 < α) (hp : 0 < p) (hβ : 1 ≤ β) {C : ℝ≥0}
    (h : ∀ f : ℂ → ℂ, MemHardy (ENNReal.ofReal p) f →
      bergmanNorm (ENNReal.ofReal (p * α)) β f ≤ C * hardyNorm (ENNReal.ofReal p) f) : α ≤ β := by
  by_contra hlt
  rw [not_le] at hlt
  have hα0 : 0 < α := by linarith
  obtain ⟨c₁, d₁, hc₁, -, hb₁⟩ := exists_binomCoeff_bounds hα0
  obtain ⟨d₂, c₂, -, hc₂, hb₂⟩ := exists_binomCoeff_bounds (show 0 < β by linarith)
  set γ := 2 * α - β with hγ
  set K : ℝ≥0∞ := ((C : ℝ≥0∞) ^ (p * α / 2)) ^ (2 : ℝ)
  set c := Real.exp (-1) * (c₁ ^ 2 / c₂) with hcdef
  have hc : 0 < c := by positivity
  have key : ∀ N : ℕ, 1 ≤ N →
      c * (((N : ℝ) + 1) / 2) ^ γ ≤ K.toReal * ((N : ℝ) + 1) ^ α := by
    intro N hN
    refine (mul_rpow_le_sum_range (by linarith) hc.le N fun n _ ↦ ?_).trans
      (sum_kernel_le hα hp hβ h hN)
    have hn1 : (0 : ℝ) < n + 1 := by positivity
    have h6 : c₁ ^ 2 / c₂ * ((n : ℝ) + 1) ^ (γ - 1) =
        (c₁ * ((n : ℝ) + 1) ^ (α - 1)) ^ 2 / (c₂ * ((n : ℝ) + 1) ^ (β - 1)) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hn1.le, mul_div_mul_comm, ← Real.rpow_sub hn1, hγ]
      congr 2
      push_cast
      ring
    have hβn := binomCoeff_pos (show 0 < β by linarith) n
    rw [hcdef, mul_assoc, h6]
    gcongr
    exacts [(hb₁ n).1, (hb₂ n).2]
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

/-- The norm of `1 + ε z` in `D_β`. -/
private lemma dirichletNorm_one_add_mul_rpow_two (hβ : 0 < β) {ε : ℝ} (hε : 0 < ε) :
    dirichletNorm β (fun z ↦ 1 + (ε : ℂ) * z) ^ (2 : ℝ) = ENNReal.ofReal (1 + β * ε ^ 2) := by
  set a : ℕ → ℂ := fun n ↦ if n = 0 then 1 else if n = 1 then (ε : ℂ) else 0 with ha
  have ha2 : ∀ n ∉ Finset.range 2, a n = 0 := fun n hn ↦ by
    rw [Finset.mem_range] at hn
    simp only [ha]
    rw [ite_eq_right (by lia), ite_eq_right (by lia)]
  have hcoeff : ∀ n, taylorCoeff (fun z ↦ 1 + (ε : ℂ) * z) n = a n := by
    refine taylorCoeff_eq_of_hasSum fun z _ ↦ ?_
    have h1 : HasSum (fun n ↦ a n * z ^ n) (∑ n ∈ Finset.range 2, a n * z ^ n) :=
      hasSum_sum_of_ne_finset_zero fun n hn ↦ by rw [ha2 n hn, zero_mul]
    simpa [Finset.sum_range_succ, ha] using h1
  rw [dirichletNorm, one_div, ENNReal.rpow_inv_rpow two_ne_zero,
    tsum_eq_sum (s := Finset.range 2) fun n hn ↦ by simp [hcoeff, ha2 n hn]]
  rw [Finset.sum_range_succ, Finset.sum_range_one, hcoeff, hcoeff]
  simp only [ha, ite_eq_left, one_ne_zero, ite_false, norm_one, one_pow, binomCoeff_zero,
    mul_one, Complex.norm_real, Real.norm_of_nonneg hε.le, binomCoeff_index_one]
  rw [← ENNReal.ofReal_add one_pos.le (by positivity), mul_comm]

/-- The first two coefficients of `(1 + ε z)^s` in the `H²` norm. -/
private lemma one_add_sq_le_hardyNorm_rpow_two {s ε : ℝ} (hs : 0 < s) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ENNReal.ofReal (1 + (s * ε) ^ 2) ≤
      hardyNorm 2 (fun z ↦ (1 + (ε : ℂ) * z) ^ (s : ℂ)) ^ (2 : ℝ) := by
  set F : ℂ → ℂ := fun z ↦ (1 + (ε : ℂ) * z) ^ (s : ℂ) with hFdef
  have hF : AnalyticOnNhd ℂ F (closedBall 0 1) :=
    analyticOnNhd_one_add_mul_cpow (by simpa [abs_of_pos hε.1] using hε.2) _
  have h0 : taylorCoeff F 0 = 1 := by simp [taylorCoeff, hFdef]
  have h1 : taylorCoeff F 1 = ((s * ε : ℝ) : ℂ) := by
    have h2 : HasDerivAt (fun z : ℂ ↦ 1 + (ε : ℂ) * z) (ε : ℂ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (ε : ℂ)).const_add 1
    have hd : HasDerivAt F ((s : ℂ) * (ε : ℂ)) 0 := by
      simpa using h2.cpow_const (c := (s : ℂ)) (by simp)
    rw [taylorCoeff, iteratedDeriv_one, hd.deriv]
    simp
  rw [hardyNorm_two_sq_eq_tsum (hF.differentiableOn.mono ball_subset_closedBall)]
  refine le_trans (le_of_eq ?_) (sum_le_tsum (Finset.range 2))
  rw [Finset.sum_range_succ, Finset.sum_range_one, h0, h1, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg hs.le hε.1.le), norm_one, one_pow,
    ← ENNReal.ofReal_add one_pos.le (sq_nonneg _)]

/-- Testing (17) on `1 + ε z`. -/
private lemma one_add_sq_le_of_hardyNorm_le (hq : 0 < q) (hβ : 0 < β) {ε : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) 1)
    (h : hardyNorm (ENNReal.ofReal q) (fun z ↦ 1 + (ε : ℂ) * z) ≤
      dirichletNorm β (fun z ↦ 1 + (ε : ℂ) * z)) :
    1 + (q / 2 * ε) ^ 2 ≤ (1 + β * ε ^ 2) ^ (q / 2) := by
  have hw : ‖(ε : ℂ)‖ < 1 := by simpa [abs_of_pos hε.1] using hε.2
  have hFf := bergmanNorm_eq_rpow_of_norm_eq (le_refl (1 : ℝ)) two_pos hq one_pos
    (g := fun z ↦ 1 + (ε : ℂ) * z) (by fun_prop)
    (analyticOnNhd_one_add_mul_cpow hw ((q / 2 : ℝ) : ℂ))
    fun z _ ↦ norm_one_add_mul_cpow _ _ _
  simp only [bergmanNorm_one, mul_one, ENNReal.ofReal_ofNat] at hFf
  have hlow := one_add_sq_le_hardyNorm_rpow_two (half_pos hq) hε
  rw [hFf, ← ENNReal.rpow_mul, mul_comm (q / 2) 2, ENNReal.rpow_mul] at hlow
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hlow.trans ?_)
  rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ← dirichletNorm_one_add_mul_rpow_two hβ hε.1]
  gcongr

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
  nlinarith

end ContractiveHardy
