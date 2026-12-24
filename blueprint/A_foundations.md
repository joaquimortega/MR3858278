# A. Foundations (Section 1)

Circle: `UnitAddCircle` with `haarAddCircle` (total mass 1), `t ↦ toCircle t = e^{2πit}`. Bridges: `integral_haarAddCircle_comp_toCircle` (Tau Ceti, `MeasureTheory/Integral/Circle/Haar`): `∫ f(R·toCircle t) = Real.circleAverage f 0 R`. The module `Circle.lean` has the facts on circles that all the files use: `norm_mul_toCircle`, `mul_toCircle_mem_ball`, the continuity of `t ↦ f(r·toCircle t)` (`continuous_comp_mul_toCircle`), `circleAverage_eq_integral_toCircle`, the mean value property `integral_comp_mul_toCircle`, dilations (`differentiableOn_dilate`, `analyticOnNhd_dilate`) and the `p`-th power of `eLpNorm` as an integral. Write `M_p(r,f)` for the `L^p` norm on the circle of radius `r`.

**Convention.** In this Mathlib `eLpNorm f p μ = ∞` by definition if `f` is not `AEStronglyMeasurable`; `eLpNorm_mono_ae`, `eLpNorm_exponent_top` and the formula with `∫⁻` (`eLpNorm_eq_lintegral_rpow_eNorm_toReal`) ask for measurability. An analytic `f` in the disc gives a continuous `t ↦ f(r·toCircle t)` for `0 ≤ r < 1`, and is `AEStronglyMeasurable` for `bergmanMeasure α` (continuous on the ball, which carries the measure): `aestronglyMeasurable_bergmanMeasure`.

## A1 `Coefficients.lean`
* `hasSum_taylorCoeff`: `Complex.hasSum_taylorSeries_on_ball` with centre 0. `taylorCoeff_eq_of_hasSum`: `HasFPowerSeriesOnBall` with `FormalMultilinearSeries.ofScalars`, `differentiableOn_of_hasSum` and `hasSum_taylorCoeff` give a second power series of `f`; uniqueness (`HasFPowerSeriesAt.eq_formalMultilinearSeries`). `differentiableOn_of_hasSum`: same power series.
* `taylorCoeff_mul`: Cauchy product (`summable_norm` + `tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm`), then uniqueness. The summability of the norms holds inside the disc (absolute convergence of power series).
* `taylorCoeff_dilate`, `forall_taylorCoeff_eq_zero_iff`: from the two first items.
* `binomCoeff_eq_prod`: `Ring.choose (n+α-1) n = multichoose α n` (`Ring.multichoose_eq`) and `n! • multichoose = ascPochhammer` evaluated (`Ring.factorial_nsmul_multichoose_eq_ascPochhammer`); induction on `n`. All the elementary items follow from the product: positivity, `≥ 1` (each factor `(α+j)/(j+1) ≥ 1`), `n = 0, 1`, `α = 1, 2`.
* `hasSum_binomCoeff` (2): `Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero`.
* `binomCoeff_add` (9): paper: "follows at once from (2)", that is, `(1-z)^{-α}(1-z)^{-β} = (1-z)^{-α-β}` and uniqueness of the coefficients. (Also `Ring.add_choose_eq`/Vandermonde for `-α`, `-β`.) Principal branch: `1 - z` has positive real part, `cpow_add` holds since `1 - z ≠ 0`.
* `binomCoeff_sum`: induction on `s` with `binomCoeff_add` and `Finset.piAntidiag_cons`. For `s = ∅`: `c_0(n) = [n = 0]`.
* `binomCoeff_add_index_le` (paper, Lemma 7): `c(m+n) = c(m) ∏_{j<n} (β+m+j)/(m+j+1)` and `(β+m+j)/(m+j+1) ≤ (β+j)/(j+1)` because `β - 1 ≥ 0`: `(x+β-1)/x = 1 + (β-1)/x` decreases in `x`.
* `exists_binomCoeff_bounds`: `c_α(n) = Γ(n+α)/(Γ(α) n!)`. Mathlib: `Real.BohrMollerup.tendsto_logGammaSeq` / `Real.GammaSeq_tendsto_Gamma`: `n^α n!/(α(α+1)…(α+n)) → Γ(α)`; so `c_α(n)/(n+1)^{α-1}` has a finite positive limit, and it is positive for every `n`; a positive sequence with positive limit lies between two positive constants.
* `inv_binomCoeff_eq_integral`: Beta integral, `(α-1) B(n+1, α-1) = (α-1)Γ(n+1)Γ(α-1)/Γ(n+α) = n! Γ(α)/Γ(n+α)`. `Complex.betaIntegral`, or `ProbabilityTheory.beta` with `beta_eq_betaIntegralReal`; or induction on `n` with integration by parts.

## A2 `Hardy/Basic.lean`
* `eLpNorm_circle_eq`: `eLpNorm_eq_lintegral_rpow_eNorm_toReal`, `ofReal_integral_eq_lintegral_ofReal`, the bridge.
* `hardyNorm_ofReal_eq_iSup`: `Real.circleAverage_def`: `(2π)⁻¹ ∫₀^{2π} f(circleMap 0 r θ)`.
* `monotoneOn_eLpNorm_circle`: for `0 < p < ∞` the library: `AnalysisToolkit.monotoneOn_circleAverage_norm_rpow` (module `AnalysisToolkit.CirclePolynomials.Hardy`) and `eLpNorm_circle_eq`. For `p = ∞`: maximum principle: `|f| ≤ sup_{|z|=r'}|f|` in the disc of radius `r'`; for a continuous function on the circle the essential supremum is the supremum (Haar measure is positive on open sets).
* `tendsto_eLpNorm_circle`: a monotone function on `(0,1)` tends to its supremum at `1⁻` (`MonotoneOn.tendsto_nhdsWithin_Ioo_left` or `tendsto_atTop_iSup` type).
* `hardyNorm_eq_eLpNorm`: apply the monotonicity to `z ↦ f(R'z)`, `1 < R' < R`, for `≤`; `≥` by Fatou, since `f(r·) → f` pointwise on the circle as `r → 1`.
* `hardyNorm_eq_eLpNorm_of_analyticOnNhd`: the same for `f` analytic in a neighbourhood of the closed disc (compactness gives `R`); this is the form that A3 returns.
* `hardyNorm_dilate`: `z ↦ f(ρz)` is analytic in the disc of radius `1/ρ > 1`; previous item.
* `hardyNorm_mono_exponent`: `eLpNorm_le_eLpNorm_of_exponent_le` (probability measure).
* `hardyNorm_eq_zero_iff`: `eLpNorm = 0` gives `f = 0` a.e. on a circle, by continuity everywhere there; identity theorem.
* `eLpNorm_two_circle_sq`, Parseval on the circle of radius `r`: `M_2(r,f)² = ∑|a_n|² r^{2n}`, from the orthogonality of the `e(nt)` (`TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero`). `hardyNorm_two_sq_eq_tsum`: the supremum over `r` (monotone convergence: `ENNReal.tsum` of suprema). `coeffNorm_one_eq_hardyNorm` is the same with `c_1(n) = 1`.
* `norm_sq_mul_le`: Cauchy–Schwarz in the Taylor series: `|f(z)|² ≤ ∑|a_n|² ∑|z|^{2n} = ‖f‖²/(1-|z|²)`.
* `taylorPoly`: the Taylor polynomials do not increase the `H²` norm and converge in `H²`; both by Parseval.

## A3 `Hardy/Factorization.lean`
Paper: "factor out the inner part of `f`" and "`f` outer". Outer functions are used only because they have no zeros. For the inequalities it is enough to remove the zeros of the dilations `f(ρ·)`; there they are finitely many.
* `exists_zeroFree_majorant`: `AnalyticOnNhd.exists_blaschkeProduct_div_mul_eq` (Tau Ceti, `Analysis/Complex/Conformal/BlaschkeProduct`) with radius `ρ`: `f(w) = B(w/ρ) G(w)` for `|w| ≤ ρ`; put `g(z) = G(ρz)`; `|B| ≤ 1` in the closed disc (`norm_blaschkeProduct_le_one`), `|B| = 1` on the circle (`norm_blaschkeProduct_eq_one`).
* `exists_seq_radius`: the zeros of `f` in the disc are countable (isolated), so the set of the bad radii is countable; choose a good radius in `(u_n, 1)` for a sequence `u_n → 1`.
* `exists_norm_eq_rpow_closedBall`: `g` has no zeros in a disc of radius `R > 1` (compactness: `{g ≠ 0}` is open and contains the closed disc); a holomorphic logarithm exists there (`TauCeti.exists_differentiableOn_eqOn_exp_comp`, `Analysis/Complex/BranchLogRoot`, for simply connected open sets; or `DifferentiableOn.isExactOn_ball` for `g'/g`); `G = exp(s log g)`. `exists_norm_eq_rpow`: the same in the open disc.
* `exists_riesz_factorization`: radii `ρ_n → 1` of `exists_seq_radius`. `g_n` from `exists_zeroFree_majorant`, `B_n := f(ρ_n·)/g_n`, analytic, `|B_n| ≤ 1`; `|g_n| = |f(ρ_n·)|` on the circle. `G_n` with `|G_n| = |g_n|^{p/2}` (`exists_norm_eq_rpow_closedBall`): `‖G_n‖₂² = M_p(ρ_n,f)^p ≤ ‖f‖_p^p`. By `norm_sq_mul_le` the `G_n` are locally bounded, and so are `|g_n| = |G_n|^{2/p}`. By `TauCeti.montel` (`Analysis/Complex/HolomorphicFunctions/Montel/Basic`), used once with values in `ℂ × ℂ × ℂ`, a subsequence of `(B_n, g_n, G_n)` converges locally uniformly to `B`, `g`, `G`. `f = B g`; since `f ≢ 0`, `g ≢ 0`, and by `TauCeti.hurwitz` (`Analysis/Complex/Conformal/Hurwitz`) `g` has no zeros; `|G| = |g|^{p/2}` in the limit, so `G` has none. `|B| ≤ 1`, `|g| = |G|^{2/p}`, and `‖G‖₂² ≤ ‖f‖_p^p` by Fatou on each circle.
