# D. Section 3 and Question 1

`F(z) = |f(z)|²(1-|z|²)`. `mobiusMeasure = (1/π)·AnalysisToolkit.hyperbolicArea` (first private lemma; `AnalysisToolkit.Disc.Area`), so Möbius invariance is `lintegral_hyperbolicArea_comp_discInvolution`.

## D1 `WeakType/Maximal.lean`
* `exists_lintegral_radial_max_le` ("a classical theorem of Hardy and Littlewood"). For `r < ρ < 1`, `f(re(t)) = ∫P_{r/ρ}(t-s)f(ρe(s))ds`. The Poisson kernel `P_r(t) = (1-r²)/|1-re(t)|²` is a decreasing function of `‖t‖` on the circle, with integral 1. `TauCeti.lintegral_mul_le_lintegral_mul_maximalFunction` (`MaximalFunction/RadialKernel`, any proper metric space): `|f(re(t))| ≤ M(f_ρ)(t)`. The lemma asks for a profile that is antitone on `[0,∞)`: take `s ↦ P(min s (1/2))`. Then pass from the centred to the **uncentred** maximal function (`maximalFunction_le_uncenteredMaximalFunction`): on metric spaces Tau Ceti has its measurability, subadditivity, the bound on `L^∞` and the weak type (1,1) for doubling measures (`measurable_uncenteredMaximalFunction`, `uncenteredMaximalFunction_add_le`, `uncenteredMaximalFunction_le_eLpNormEssSup`, `mul_meas_lt_uncenteredMaximalFunction_le`). `scratch/rv3_maximal.lean` (referee, compiles) has: `IsDoubling haarAddCircle 2`, the strong `L²` bound (Marcinkiewicz, `Marcinkiewicz/InfiniteEndpoint`), and an instance of the kernel lemma: start from it. So `∫sup_{r<ρ'}|f(re)|² ≤ C M_2(ρ,f)² ≤ C‖f‖²` for `ρ' < ρ`; let `ρ' → 1` (monotone convergence). Measurability: the supremum can be taken over rational `r` by continuity.
* `lintegral_radial_max_lt_top`: `f ≡ 0` apart; factorization `|f| ≤ |G|^{2/p}`, `(sup|f|)^p ≤ (sup|G|)²`.
* `ae_tendsto_radialLimit`. `H²`: for polynomials there are limits everywhere. `Ω(t) = limsup_{r,s→1}|f(re(t))-f(se(t))| ≤ 2 sup_r|(f-q)(re(t))|`, and `‖f-q‖₂` is arbitrarily small (`q` a Taylor polynomial), so `Ω = 0` a.e. by the maximal theorem and Chebyshev. General `p`: `f = B g`, `|g| = |G|^{2/p}`; `B ∈ H²`. For `g` one needs the limit, not only of `|g|`: apply the `H²` case to `g^{p/2m}`-type roots: choose an integer `m` with `mp ≥ 2`, let `H` be analytic with `|H| = |g|^{1/m}` (`exists_norm_eq_rpow`; then `g/H^m` is analytic of modulus 1, so `g = cH^m`); then `|H|² = |G|^{4/(pm)} ≤ 1+|G|²`, so `H ∈ H²`, and `g = H^m` has radial limits.
  `radialLimit` is `limUnder`; `Tendsto.limUnder_eq`.
* `aestronglyMeasurable_radialLimit`: a.e. limit along `r = 1-1/n` of continuous functions.
* `eLpNorm_radialLimit`: dominated convergence with the maximal function: `∫|f(re)|^p → ∫|f*|^p`; and `tendsto_eLpNorm_circle`.

## D2 `WeakType/Main.lean`
* `bergmanNorm_rpow_eq_superlevel` (12): `‖f‖^{2α} = (α-1)∫F^αdμ` and the layer cake formula `∫F^αdμ = α∫₀^∞l^{α-1}μ(F>l)dl` (`lintegral_rpow_eq_lintegral_meas_lt_mul`); `F ≤ 1` by `norm_sq_mul_le`, so `l < 1` is enough. `F` is measurable on the disc (continuous there; use an indicator).
* `exists_radius_norm_sq_mul_lt`: `F → 0` at the boundary: for a polynomial `q`, `F_f ≤ 2F_{f-q}+2F_q ≤ 2‖f-q‖²+2‖q‖_∞²(1-|z|²)`. 
* `exists_max_at_zero`: by the previous item the maximum is attained at some `a` (`F ≢ 0`). `g(z) = f(φ_a(z))·√(1-|a|²)/(1-āz)`, `φ_a = discInvolution a`: `1-|φ_a(z)|² = (1-|a|²)(1-|z|²)/|1-āz|²`, so `F_g = F_f∘φ_a`. Same distribution by invariance of `μ`. Norm: let `Th = (h∘φ_a)·√(1-|a|²)/(1-āz)`. On the circle `|φ_a| = 1` and the square of the weight is the Poisson kernel at `a`, so `⟨Tz^m, Tz^n⟩ = P[φ_a^{m-n}](a) = φ_a(a)^{m-n} = δ_{mn}` for `m ≥ n`. So `‖Tq‖ = ‖q‖` for polynomials. For `f ∈ H²`, `q_n → f` in `H²` and `Tq_n → Tf` locally uniformly, so `‖Tf‖ ≤ ‖f‖`. `T(Tf) = f`, because `(1-āφ_a(z))(1-āz) = 1-|a|²`; so there is equality. For `f ≡ 0` take `g = f`.
* `measure_superlevel_add_one_le` (14). `λ < |f(0)|²` (the paper prints `|f(0)|`). For each `t`, `r ↦ |f(re(t))|²(1-r²)` is continuous, equal to `|f(0)|² > l` at `0`, and tends to 0 at 1; so `{r : = l}` is nonempty and compact in `[0,1)`; `r*(t)` its maximum, and `F ≤ l` for `r > r*`. The section of `E_f(l)` lies in `[0,r*]`, `∫₀^{r*}2r(1-r²)^{-2}dr = 1/(1-r*²)-1 = |f(r*e(t))|²/l-1`, and `|f|² = l/(1-r²)` on the level set is largest for `r = r*`: it is `rayMax`. Integrate in `t` (polar coordinates); the total mass of `dt` is 1. Measurability of `rayMax` in `t`: it is upper semicontinuous, or avoid it: the inequality holds for the inner integral and `lintegral_mono` needs no measurability; `∫⁻(h+1) = ∫⁻h+1` needs it only for the constant.
* `theorem6` (paper). Assume the maximum at 0 (`exists_max_at_zero`), `‖f‖ = 1`. If `l ≥ |f(0)|²` then `E = ∅`. Otherwise (14) and `rayMax ≤ (sup_r|f|)²` with the maximal theorem: `μ(E(l)) ≤ C/l-1` (15). For `l` near 1: `lemma4` and `interpConst_le` give `M` with `k(k-1)∫₀¹s^{k-1}μ(E(s))ds ≤ M` for all real `k ≥ 2` (`M = 2/(e log2)`), and by monotonicity `μ(E(l))·(k-1)l^k ≤ M`. For `1/e ≤ l < 1` choose `k-1 = 1/|log l| ≥ 1`: `l^{-(k-1)} = e`, `μ(E(l)) ≤ Me|log l|/l ≤ Me²(1/l-1)` since `|log l| ≤ 1/l-1` and `1/l ≤ e`. (The paper calls this value of `k` the *maximum* of `x ↦ c^x/x`; it is the minimum.) For `l < 1/e`: `C/l-1 ≤ C'(1/l-1)` with `C' = Ce/(e-1)`, as `1/l-1 ≥ (1-1/e)/l`.
* `exists_hardyBergman`: `α(α-1)∫₀¹l^{α-1}(1/l-1)dl = 1`, so `‖f‖_{A^{2α}_α}^{2α} ≤ C` if `‖f‖₂ = 1`; homogeneity; `HardyBergman 2 α C^{1/2α}`, and `C^{1/2α} ≤ max(1,C)`; `α = 1` trivial; all `p` by `hardyBergman_iff`.
* `exists_coeffNorm_le`: the constant is `(C^{1/2α})^α = √C`, uniform.
* `conjecture1_of_conjecture2`: the same with `C = 1`, then `conjecture1At_iff`; `p = 2` is `α = 1`.
* `conjecture2_of_question2`: normalize (`hardyNorm 2 f = 1` by a constant), `exists_max_at_zero`, (14) and (16): `μ(E)+1 ≤ 1/l`. If `l ≥ |f(0)|²` the set is empty.
* `tendsto_lintegral_rayMax`: for fixed `t` with `f(·e(t)) ≢ 0` and `r₀ < 1` with `f(r₀e(t)) ≠ 0`: for `l < F(r₀e(t))` there is a point of the level set in `(r₀,1)`, so `r*_l(t) → 1` and `rayMax = |f(r*e(t))|² → |f*(t)|²`; domination by `(sup_r|f|)² ∈ L¹`. (Zeros on the ray are isolated, so this holds for every `t`; that `f` is outer, as the paper assumes, is not needed.) `∫|f*|² = ‖f‖²`. Measurability: for each `l > 0`, `{(r,t) : F = l, r ≥ s}` is compact (`F → 0` uniformly at the boundary), so its projection `{t : r*(t) ≥ s}` is closed, and `rayMax = l/(1-r*²)` where the level set is nonempty, `0` elsewhere: `rayMax f l` is upper semicontinuous. `f ≡ 0`: `rayMax = sSup ∅ = 0`.
* `lintegral_rayMax_le_of_antitoneOn`: immediate from the limit.

## D3 `UFunction.lean`
Hypothesis "outer" of the paper: only "no zeros" is used, and only where powers of `f` occur. Integrability of `F^α` for every `α > 1`: `exists_hardyBergman`.
* `ofReal_uFun`: `integral_eq_lintegral_of_nonneg_ae`, integrability.
* `differentiableOn_uFun_complex`: `F^γ(γ-1)` with `F > 0`, `|F^γ| = F^{re γ}`; `(‖f‖²)^γ((1-|z|²))^γ = F^γ` for positive reals. On a neighbourhood `a ≤ re γ ≤ b`, `|F^γ| ≤ K(F^a+F^b)`. Holomorphy under the integral: `TauCeti.differentiableOn_integral_mul_cpow` (`ParametricIntegralHolomorphy`) is this statement with `a = |f|²(1-|z|²)`, replaced by 1 where it is not positive (outside the disc, and on the null set of the zeros; `0^γ = 0`). Zeros are allowed; `f ≡ 0` is trivial.
* `hasDerivAt_uFun`: the same theorem for real `α`: derivative `F^α+(α-1)F^αlog F`; `F^α|log F| ≤ K(F^a+F^b)` for `a < α < b`.
* `uFun_add_le`: `f^α` and `f^β` (`exists_norm_eq_rpow`) in Lemma 2 with weights `α`, `β`: `U_f(α) = ‖f^α‖²_{A²_α}`. `uFun_add_one_le`: weights `α`, `1`, `‖f‖_{H²} = 1`. (In Lean `uFun f 1 = 0`, because of the factor `α - 1`; so `1` is treated apart.)
* `tendsto_uFun_one`: paper: "Clearly `U_f(1) = 1`" (convention `A_1 = H`). As a limit: `U(α) = α(α-1)∫₀¹l^{α-2}·lμ(E(l))dl`, a mean of `lμ(E(l))` for the probability measure `(α-1)l^{α-2}dl`, which tends to `δ_0`; and `lμ(E(l)) → ‖f‖² = 1` as `l → 0`: upper bound (14) and `tendsto_lintegral_rayMax` after `exists_max_at_zero`; lower bound: for `r₀ < 1` and `t` fixed, `E(l) ⊇ {re(t) : r₀<r<1, m(t)(1-r²)>l}` with `m(t) = min_{[r₀,1)}|f(re(t))|²`, so `l·(inner integral) ≥ m(t)-l/(1-r₀²)`; Fatou and `m(t) → |f*(t)|²` as `r₀ → 1`. `lμ(E(l))` is bounded by Theorem 6.
* `exists_deriv_uFun_nonpos`: Rolle/mean value theorem on `[α,α+1]`; for `α = 1` use `U(1⁺) = 1` and `U(2) ≤ 1` (`theorem1`): extend `U` continuously by `1` at `1`.
* `uFun_kernel`: `F = 1-|φ_w̄(z)|²` for `|c|² = 1-|w|²`; invariance, `f = 1`.
* `norm_sq_mul_lt`: equality in Cauchy–Schwarz: `a_n = c w̄ⁿ`-proportional (`z` fixed): `f = c/(1-z̄ζ)`.
* `exists_forall_deriv_uFun_neg`: `F` attains its maximum `m < 1` (previous item, `F → 0` at the boundary). `log(1/F) ≥ log(1/m) =: δ > 0`; the derivative is `≤ (1-(α-1)δ)∫F^α < 0` for `α > 1+1/δ`; `∫F^α > 0`.
* `isOuter_of_analyticOnNhd`: the radial limits are the values (continuity), and `log|f|` is harmonic near the closed disc: mean value property.
* `conjecture1_of_question1`: `conjecture1At_iff` with `p = 2`. `f ≢ 0`, radii of `exists_seq_radius`, `g` from `exists_zeroFree_majorant`, normalized: outer by the previous item. `U_g` is antitone on `(1,∞)` (`hasDerivAt_uFun`, `antitoneOn_of_deriv_nonpos`) with limit 1 at `1⁺`, so `U_g(α) ≤ 1` and `‖f(ρ·)‖_A ≤ ‖g‖_A ≤ ‖g‖_H = ‖f(ρ·)‖_H ≤ ‖f‖_H`; `bergmanNorm_le_of_dilate`.

## Implementation notes
* D1 `Maximal.lean`: the bound on rational radii is replaced by lower semicontinuity of the suprema
  (they are measurable as they stand). In `ae_tendsto_radialLimit` no `limsup` oscillation or
  Chebyshev is used: by Fatou `liminf_N sup_r |(f - q_N)(re(t))| = 0` a.e., so `r ↦ f(re(t))` is
  Cauchy at `1⁻`.
* `WeakType/Main.lean` has some public helper lemmas used by `UFunction.lean`: `hardyNorm_two_eq_tsum`,
  `hardyNorm_const_mul`, `lintegral_Ioc_radial`, `lintegral_mobiusMeasure_comp`, `exists_moebius`,
  `exists_isMax_norm_sq_mul`.
* The truncations in the density argument of `exists_max_at_zero` are the Taylor polynomials
  (contraction on `H²`, so no triangle inequality for `hardyNorm` is needed). The norm identity for
  polynomials is proved through the Poisson formula (Cauchy's formula) on the circle.
* Where `|f|² (1 - |z|²) = 0`, `differentiableOn_uFun_complex` replaces the base by `1` and the
  coefficient by `0` before `TauCeti.differentiableOn_integral_mul_cpow`.
* `norm_sq_mul_lt` is proved by moving `z` to `0` (`exists_moebius`): equality in `|g(0)| ≤ ‖g‖₂`
  forces `g` constant. The equality case of Cauchy–Schwarz is not used.
* `uFun_add_one_le` and `U_f(2) ≤ 1` come from `lemma2` with `bergmanNorm 2 1 = hardyNorm 2`.
