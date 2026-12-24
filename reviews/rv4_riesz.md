# Referee report rv4: Section 4, the Riesz projection

Scope: `Riesz/Basic`, `Riesz/Contractive`, `Riesz/LogMean`, `Riesz/Duality`, `blueprint/E_riesz.md`, and the definitions of `Defs.lean` they use, against the PDF.

| Module | Statements | Written proofs | Verdict |
|---|---|---|---|
| `Riesz/Basic` | all true and faithful | one quoted module is not compiled (finding 2) | accept after a change of the document |
| `Riesz/Contractive` | all true and faithful; two redundant hypotheses (3) | correct | accept, minor |
| `Riesz/LogMean` | all true, including `logInequality_of_memLp_two` | a gap in the proof of `logInequality_of_memLp_two` (1), a missing step in `logInequality_circle` (4) | accept the statements; complete the document first |
| `Riesz/Duality` | all true and faithful | correct; names (7) | accept, minor |

No blocker. Two majors (1, 2), both in the document and not in the Lean statements.

## Major

**1. `logInequality_of_memLp_two`: the proof uses `|Θ_r|² → 1` a.e. and `E_r → E*` in `L²` without an argument.** The claim is true (see "Attempt to refute"), but these are the only delicate steps and an implementer cannot fill them literally. `|Θ*| = 1` means `|E*| = |g*|` a.e., that is, convergence of the Poisson integral of `u = log|g*| ∈ L¹(𝕋)`. I found no compiled theorem for this on the circle (Tau Ceti has Fatou only on the half-plane). `log|g| ≤ P[u]` also has no reference. Proposed text:
 * (a) `P_r u → u` in `L¹(𝕋)` (contraction, and density of the continuous functions). So there is a sequence `r_n → 1` with `P_{r_n}u → u` a.e.; hence `|E(r_n e)| = exp(P_{r_n}u) → |g*|` a.e., and, as `g* ≠ 0` a.e., `|Θ(r_n e)| → 1` a.e.
 * (b) No limit of `E_r` is needed. `∫E_r = E(0)`, so `|E(0) - ∫|Θ_r|²E_r| ≤ ‖1-|Θ_r|²‖₂ ‖E_r‖₂`, with `‖E_r‖₂² ≤ ∫P_r[|g*|²] = ‖g*‖₂²` (Jensen). The first factor tends to 0 along `r_n` by bounded convergence.
 * (c) `log|g(ρz)| ≤ P[log|g(ρ·)|](z)` for a radius `ρ` without zeros: `g(ρz) = B(z)G(z)` (`AnalyticOnNhd.exists_blaschkeProduct_div_mul_eq`), so `log|g(ρz)| ≤ log|G(z)| = P[log|G|](z)` by Mathlib's `InnerProductSpace.HarmonicOnNhd.circleAverage_poissonKernel_smul`. Let `ρ → 1` along such radii: `log⁺` by dominated convergence with the radial maximal function (`lintegral_radial_max_lt_top`), `log⁻` by Fatou.
 * (d) `E` is analytic: `CircleIntegrable.hasDerivAt_circleAverage_herglotzRieszKernel_smul` (Tau Ceti, `Analysis/Complex/Poisson/Basic`, compiled).

**2. `exists_poisson_split`: the quoted modules `MeasureTheory/Function/Lp/Young` and `Lp/GroupConvolution` of Tau Ceti are NOT compiled in the store**, so they cannot be imported (`GUIDE_impl`). Replace by the compiled `TauCeti.eLpNorm_integral_le_lintegral_eLpNorm_of_ne_top` (`MeasureTheory/Integral/MinkowskiIntegral`) with `F t s = P_ρ(s) f(t-s)` and the invariance of the Haar measure, for `r < ∞`; `r = ∞` directly from `P_ρ ≥ 0`, `∫P_ρ = 1`. (The version `eLpNorm_integral_le_lintegral_eLpNorm` that includes `∞` asks for continuity in `t`, which `f` does not have.)

## Minor

**3. `lemma8`: `hr` and `hq` are redundant.** The instance `(4 * (1 - r⁻¹)).HolderConjugate q'` gives `hq` (`ENNReal.HolderConjugate.one_le`), and `1 ≤ 4(1 - r⁻¹)` gives `r⁻¹ < 1`, so `hr` (both checked in Lean). An implementer must stop on unused hypotheses. Fix: delete both and say in the docstring that the instance contains `q ≥ 1` (the paper has `q > 1`).

**4. `logInequality_circle`, radii with zeros on the circle.** "`r ↦ ∫log|g(re)|` is increasing (Jensen)": I found no monotonicity lemma in Mathlib, Tau Ceti or the toolkit. Easier: take a good `ρ' ∈ (ρ,1)` (`exists_seq_radius`), `g(ρ'z) = B(z)E(z)`. Then `|g(ρe)| ≤ |E((ρ/ρ')e)|`, so `∫log|g(ρe)| ≤ ∫log|E((ρ/ρ')e)| = log|E(0)| ≤ log‖f‖₁`. This treats all radii at once. (`log` is monotone only where `g(ρe) ≠ 0`, that is a.e.; integrability of `log|g(ρe)|` from `circleIntegrable_log_norm`.)

**5. `marzoSeip`: the pointwise inequality is correct, and it is an identity plus positive terms:**
`1 - 4 re s + 2 re(s²) - |w|⁴ = (1 - 2 re s - |w|²)² + 2|w|²(1 - |w+v|²)`, `s = w conj v`.
I proved it in Lean from this identity (`ring`, `nlinarith`; no `sorry`). The parametrization by `u`, the division by `x` and the discriminant can be deleted. The parametrization is also right (checked symbolically), and 10⁶ random points give no violation.

**6. A remark of the paper has no formal counterpart and is not in the list "Not formalized" of the README** (p. 12: if Conjecture 4 holds for `1 < r ≤ 1+δ`, then the case `r = 1` follows). The proof of finding 1 works for every `f` with `Pf ∈ H¹`: replace (b) by `∫(1-|Θ_r|²)|E_r| ≤ ‖P_r w - w‖₁ + ∫(1-|Θ_r|²)w`, `w = |g*| ∈ L¹`. Proposed statement, stronger than the present one:
```lean
theorem logInequality_of_hardyNorm_one (hf : Integrable f haarAddCircle)
    (h : hardyNorm 1 (rieszProj f) < ∞) : LogInequality f
```
with `logInequality_of_memLp {r : ℝ≥0∞} (hr : 1 < r) (hf : MemLp f r haarAddCircle)` as a corollary (M. Riesz). If this is not wanted, add the remark to the README list.

**7. Names in `E_riesz.md`.** `TauCeti.toDual_surjective` is `MeasureTheory.Lp.toDual_surjective`; `TauCeti.MemLp.eLpNorm_le_of_forall_enorm_integral_mul_le` is `MeasureTheory.MemLp.eLpNorm_le_of_forall_enorm_integral_mul_le`. `exists_extension_norm_eq` is Mathlib's (`Analysis/Normed/Module/HahnBanach`); the Tau Ceti theorem with a similar name is in a module that is not compiled.

**8. `LogInequality`: the two hypotheses are automatic when `f ∈ L¹` and `Pf ≢ 0`** (`exists_hardyNorm_rieszProj_le` and `integrable_log_radialLimit`), so the definition is not weaker than (19). A reader cannot see this from the definition. Suggested companion lemma in `LogMean`: for `f` integrable, `LogInequality f ↔ (¬ EqOn (rieszProj f) 0 (ball 0 1) → Real.exp (∫ …) ≤ ∫ ‖f‖)`.

**9. `integrable_log_radialLimit`:** the division by `z^m` is not needed: `AnalyticOnNhd.exists_forall_le_circleAverage_log_norm` (Tau Ceti, `JensenFormula`, compiled) is the lower bound for all radii in `[s,1)`, with any order of the zero at the origin.

**10. `hardyDualNorm_le_dirichletNorm`:** only `0 < p` is used, not `1 ≤ p`. Harmless; the paper has `1 ≤ p`. Either weaken to `0 < p` or keep for fidelity.

**11. `exists_hardyNorm_le_dirichletNorm`:** say in the document that the constant must be chosen positive: `C = 0` gives `0 * ∞ = 0` when `‖f‖_D = ∞`.

**12. `NOTEBOOK.md`.** Item 4: `q → 0⁻` occurs twice ((21) and the line after it), not three times. Missing: p. 12, "(18) (taken here only for `2 ⩽ p ⩽ 4`)" should be `2 ⩽ q ⩽ 4`; p. 11, the identification of `(H^p)*` with the quotient of `L^q` needs `p < ∞`, which is not said; p. 12, "the statement from `r = 1`" should be "for `r = 1`". The other items about Section 4 (4, 5, 10) agree with the PDF; item 6 is in Section 5 and is right.

## What was checked

**ENNReal exponents.** `4 * (1 - ∞⁻¹) = 4`, `4 * (1 - 1⁻¹) = 0`; for `r < 1` the truncated value is `0`. `Conjecture4At 1` is trivially true (`q = 0`, `eLpNorm _ 0 = 0` for the continuous functions on the circles); the docstring says `1 < r`, and (19) is separate, as in the paper. The instances `(1,∞)` and `(∞,1)` are found automatically; `(4/3, 4)` needs a short proof, which I compiled. `rieszContractive_iff_conj` is true at `r, q ∈ {1,∞}`; the norming lemma asks `MemLp h q`, which holds because `(Pg)_ρ` is continuous. `lemma8`: `4(1 - 1/q*) = 4/q = r*`. Correct at `r = ∞` (`q* = 4/3`) and `r = 4/3` (`q* = ∞`). `lemma8_interval` includes `r = ∞ ↔ 4/3`.

**Interpolation.** `θ = 1 - 2/r`, `1/q = 1/4 + 1/(2r)`; dual exponents `1/ρ₁ = 3/2 - 2/r`, `1/ρ₁* = (4-r)/(2r)`: correct at both ends. The Riesz–Thorin theorem is for linear maps from simple functions to `→ₘ` classes with `1 ≤ q₀, q₁`: it applies. Both strict inequalities of `interpolation_exponent_lt` are right.

**Theorem 9.** Exponents and coefficients of the test function recomputed (`Pf = 1 - ϱε² - εz`, `ϱ = 1 - 2/r`). `r = 1`: `f = |1-εz|²`, gives `q = 0`. `r = ∞`: `|f| = 1`, gives `q ≤ 4`. `q = ∞` reduces to finite `q`; `q = 0` trivial. Numerically, with `ε = 0.05` and `r = 1, 1.2, 2, 5, ∞`: contractivity fails at `q = 4(1-1/r) + 0.1`, and this function gives no violation at `q = 4(1-1/r) - 0.1`. In Lean, `theorem9` specializes to "`RieszContractive 1 (1/2)` is false" and to "`q ≤ 4` for `r = ∞`".

**Attempt to refute `logInequality_of_memLp_two`.**
 * `Pf = 0`: `radialLimit = 0` everywhere, the first hypothesis fails, vacuous (checked in Lean).
 * Singular inner factor: `f = Θ` gives `1 ≤ 1`. For `f = Θ|1+0.7z|²`, `Θ` the atomic singular function of mass 0.5, 1, 3, the left side is 1.31, 1.19, 1.02 and the right side 1.49.
 * 3000 random trigonometric polynomials: the ratio right/left is never below 1 (up to rounding), with equality for analytic `f` without zeros.
 * Junk: `log⁺|Pf|` is always integrable, so a non-integrable logarithm means `∫ = -∞`. The junk value `exp 0 = 1` is excluded by the integrability hypothesis, and `limUnder` by Fatou's theorem.
 * The proof (`∫conj(Θ*) f = E(0)`, because `conj(f - g*) ∈ H²` vanishes at the origin) is right. The notebook is right that `logInequality_circle` with `ρ → 1` does not give it (the limit loses the singular mass). In `logInequality_circle` the hypothesis `h0` is needed (`exp 0 = 1`).

**Remark (not needed for the scaffold; by hand only, not formalized).** I believe (19) holds for every `f ∈ L¹(𝕋)`, so the second part of Conjecture 4 would be a theorem. Sketch: `g = Pf = ΘE`, `M = sup_r|g(re)|`, `ψ_n` outer with `|ψ_n*| = min(1, n/M)`. Then `∫conj(Θψ_n)f = ∫conj(ψ_n)E`, by dominated convergence since `|ψ_n|M ≤ n`, and `∫ψ_nE = ψ_n(0)E(0) → E(0)`. The difference is at most `2∫min(M,n)·min(1,|ṽ_n|)`, `ṽ_n` the conjugate function of `v_n = log⁺(M/n)`. From `|{M>λ}| = o(1/λ)` one gets `‖v_n‖₁ = o(1/n)`, and the weak type (1,1) of the conjugate function makes the difference tend to 0. This would remove the gap of notebook item 10, but it needs weak type (1,1) for the maximal Cauchy transform. It should be checked by the authors before it is written in the notebook. From memory, it is close to Vinogradov's theorem on division of Cauchy transforms by inner functions.

**`exists_hardyNorm_rieszProj_le`.** For `q → 1` the bound `(K/(1-q))^{1/q} ≤ 4K²/(1-q)` is right (`x^{-2x} ≤ e^{2/e} < 2.1`); `cos(πq/2) ≥ 1-q` by concavity; for `q < 1/2` monotonicity in the exponent gives a uniform bound, so there is no problem at `q → 0`. `MR3240999/…/Kolmogorov.lean` exists and has the quoted step.

**(21).** True for `s → 0⁺`; `|(h^s-1)/s| ≤ |log h| + |h^q-1|/q` (the document omits the absolute value).

**Duality.** `hardyDualNorm` is the norm on the polynomials; they are dense in `H^p` for `p < ∞`. `exists_rieszProj_eq_of_hardyDualNorm` is true for `1 ≤ p < ∞`, including `p = 1`, `r = ∞`. `p ≠ ∞` is needed (`f = 1/(1-z)`: the functional `h ↦ h(1)` has finite norm but is not given by a `g ∈ L¹`). The conjugations are consistent: `Λ(zⁿ) = conj a_n = ∫e(nt) conj g = conj ĝ(n)`. The two easy bounds hold also for `p = ∞`. `iSup_pairing_bergman_eq` is true for every `f : ℂ → ℂ`, also with infinite norm.

**Theorem 10.** Hypotheses exactly those of the paper. `2 < q < 4`: `r = 4/(4-q)`, `p = 4/q`, `1/p + 1/r = 1`, `4(1-1/r) = q`. `q ≥ 4`: `k = ⌊q/2⌋ ≥ 2`, `q/k ∈ [2,3)`, and `lemma7` with `β = q/(2k) ≥ 1`.

**Library.** These exist, are compiled, and have the needed form (`#check`): `MemLp.eLpNorm_le_of_forall_enorm_integral_mul_le`, `TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_ne_top`, `MeasureTheory.Lp.toDual_surjective`, `exists_extension_norm_eq`, `AnalyticOnNhd.exists_blaschkeProduct_div_mul_eq`, `AddCircle.integral_haarAddCircle_comp_toCircle`, `AnalysisToolkit.exists_circleAverage_norm_sum_fourierCoeff_rpow_le`. The module of `log_norm_le_circleAverage_log_norm` and `le_circleAverage_log_norm` is compiled (statements read, not `#check`ed). Not compiled: `Lp/Young`, `Lp/GroupConvolution`. The imports of the four modules reach every project lemma that the document uses.
