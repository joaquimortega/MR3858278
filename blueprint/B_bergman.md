# B. Bergman spaces, (3)–(7)

## B1 `Bergman/Basic.lean`
Polar coordinates: `AnalysisToolkit.setLIntegral_ball_eq_lintegral_circleMap` (`Complex/Polar`; it asks for a measurable function on `ℂ`: use the indicator of the ball; the inner integral is over `Ioc 0 (2π)` and `eLpNorm_circle_eq` identifies it). With `s = r²`: `(α-1)∫₀¹(1-s)^{α-2}ds = 1`.
* `lintegral_mobiusMeasure_eq`: polar coordinates for the indicator of the ball times `F`.
* `lintegral_bergmanMeasure_eq`: `dμ = (1-r²)^{-2} r dr dθ/π = 2r(1-r²)^{-2} dr · dθ/2π`, inner integral `M_p(r,f)^p`. `(1-r²)^α(1-r²)^{-2} = (1-r²)^{α-2}` for `r < 1`.
* `isProbabilityMeasure_bergmanMeasure`: `f = 1`, `p = 1`.
* `bergmanNorm_eq_lintegral`: `eLpNorm_eq_lintegral_rpow_eNorm_toReal` (this needs the measurability of `f`), `lintegral_withDensity_eq_lintegral_mul_non_measurable`.
* `coeffNorm_eq_bergmanNorm`: `α = 1`: `coeffNorm_one_eq_hardyNorm`. `α > 1`: `∫⁻‖f‖² = ∫ 2r(α-1)(1-r²)^{α-2} ∑|a_n|²r^{2n} dr = ∑|a_n|²(α-1)∫₀¹sⁿ(1-s)^{α-2}ds = ∑|a_n|²/c_α(n)` by `inv_binomCoeff_eq_integral`; Tonelli.
* `bergmanNorm_le_hardyNorm`: the measure `2r(α-1)(1-r²)^{α-2}dr` has mass 1 and `M_p(r,f) ≤ ‖f‖_{H^p}`.
* `bergmanNorm_le_of_dilate`: `f(ρ_n z) → f(z)`, Fatou (`MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm` for `α > 1`). `α = 1`: `M_p(r,f(ρ_n·)) ≤ K` for each `r`, and `f(ρ_n·) → f` uniformly on the circle of radius `r`.
* `tendsto_bergmanNorm_nhdsGT_one`: `≤` is `bergmanNorm_le_hardyNorm`. Lower bound: for `r₀ < 1`, `∫ ≥ M_p(r₀,f)^p ∫_{r₀}^1 2r(α-1)(1-r²)^{α-2}dr = M_p(r₀,f)^p (1-r₀²)^{α-1} → M_p(r₀,f)^p`. Holds also if `‖f‖ = ∞`.
* `exists_polynomial_bergmanNorm_sub_lt`: let `f_ρ = f(ρ·)`, `c_p = max(1, 2^{p-1})`. For `r < 1`, `M_p(r,f-f_ρ)^p ≤ c_p(M_p(r,f)^p+M_p(ρr,f)^p) ≤ 2c_pM_p(r,f)^p` (`monotoneOn_eLpNorm_circle`), integrable for `2r(α-1)(1-r²)^{α-2}dr` because `f ∈ A^p_α` (`lintegral_bergmanMeasure_eq`). For fixed `r`, `f_ρ → f` uniformly on the circle of radius `r`. So `‖f-f_ρ‖^p → 0` by dominated convergence in `r` (`tendsto_lintegral_of_dominated_convergence`). `f_ρ` is a uniform limit of its Taylor polynomials on the closed disc and the measure is finite. For `p < 1` use `‖·‖^p`, which is subadditive.
* `exists_tendsto_bergmanNorm_sub`: `|f(z)|^p ≤ C(K) ‖f‖_{A^p_α}^p` on compact sets `K` (`AnalysisToolkit.norm_rpow_le_circleAverage` integrated in the radius, or area version). So the sequence is uniformly Cauchy on compact sets, with an analytic limit `f`; Fatou gives `‖F_n - f‖ ≤ liminf_m ‖F_n - F_m‖ ≤ ε`.

## B2 `Bergman/Transfer.lean`
Paper: "replacing `f` by `f^α` when `f` is outer", "the left-hand side becomes larger if we factor out the inner part".
* `bergmanNorm_le_of_exponent`: if `f ≡ 0` trivial. Radii `ρ_n → 1` without zeros on the circles; `g` from `exists_zeroFree_majorant`; `G` analytic in a neighbourhood of the closed disc with `|G| = |g|^{p'/p}`. Then
  `‖f(ρ_n·)‖_{A^{p's}_β} ≤ ‖g‖_{A^{p's}_β} = ‖G‖_{A^{ps}_β}^{p/p'} ≤ (C^{2/p}‖G‖_{H^p})^{p/p'} = C^{2/p'} ‖g‖_{H^{p'}} = C^{2/p'} M_{p'}(ρ_n,f) ≤ C^{2/p'}‖f‖_{H^{p'}}`. `|f(ρ_n·)| = |g|` on the circle and `hardyNorm_eq_eLpNorm`. Then `bergmanNorm_le_of_dilate`. The case `β = 1` is included (`A_1 = H`); for `≤` between Hardy norms use `|f(ρ_n·)| ≤ |g|` in the disc.
* `hardyBergman_iff`: `s = α = β`, twice.
* `forall_coeffNorm_le_iff`: `coeffNorm α f = ‖f‖_{A²_α}` and `2 = (2/α)·α`, so the left side is `HardyBergman (2/α) α C` (`C^{2/(2/α)} = C^α`).
* `conjecture1At_iff`: `C = 1`; in `Conjecture1At` also `‖f‖_{H^p} = ∞` is allowed (trivial). `2/(2/α) = α`.

## B3 `Necessity.lean`
* `le_of_forall_bergmanNorm_le`: the test functions of the paper for boundedness: `f_r(z) = (1-rz)^{-2/p}`, `r → 1⁻`. `|f_r|^p = |(1-rz)^{-1}|²`, so `‖f_r‖_{H^p}^p = ∑r^{2n} = 1/(1-r²)`. `|f_r|^{pα} = |(1-rz)^{-α}|²`, so `‖f_r‖_{A^{pα}_β}^{pα} = ∑ c_α(n)² r^{2n}/c_β(n) ≥ c∑(n+1)^{2α-β-1}r^{2n}` (`exists_binomCoeff_bounds`, `coeffNorm_eq_bergmanNorm`). If `β < α`, then `2α-β-1 > α-1 > 0`. The hypothesis gives `∑(n+1)^{2α-β-1}r^{2n} ≤ C'(1-r²)^{-α}`. Terms `n ≤ N` with `r² = 1-1/(N+1)`: `r^{2n} ≥ (1-1/(N+1))^N ≥ e^{-1}`, so the sum is `≥ c''(N+1)^{2α-β}` and `(N+1)^{2α-β} ≤ C''(N+1)^α` for all `N`: `β ≥ α`.
  The paper also treats `C = 1` with `f = 1+εz`; that is a special case of the statement.
* `half_le_of_forall_hardyNorm_le`: `f(z) = 1+εz`. With `F = (1+εz)^{q/2}`: `‖f‖_q^q = ‖F‖₂² ≥ 1+(q²/4)ε²` (coefficient `q/2` of `z`), and `‖f‖_{D_β}² = 1+βε²`. So `1+(q²/4)ε² ≤ (1+βε²)^{q/2}` for `0<ε<1`; divide by `ε²` and let `ε → 0`: `q²/4 ≤ (q/2)β`.
