# rv1. Foundations and Bergman spaces

Scope: `Defs`, `Coefficients`, `Hardy/Basic`, `Hardy/Factorization`, `Bergman/Basic`, `Bergman/Transfer`, `Necessity`; `blueprint/A_foundations.md`, `blueprint/B_bergman.md`; compared with the PDF.
Checks: every statement by hand; Lean: `scratch/rv1_a.lean` (its only errors are four `#check`s of names that do not exist in that form, see F3); numerics for `c_α(n)` (integral formula, convolution also for `α ≤ 0`), `coeffNorm = A²_α`, the constant `C^{2/p}` (independence of `p`), and the growth in `Necessity`. All numerics agree with the statements.

## Verdicts

| Module | Verdict |
|---|---|
| `Defs` | correct and faithful; minor remarks |
| `Coefficients` | correct; minor remarks |
| `Hardy/Basic` | correct; minor remarks |
| `Hardy/Factorization` | statements correct; the written proof is complete after small clarifications (F4) |
| `Bergman/Basic` | **not ready: one false statement (F1)**; one proof depends on modules that are not compiled (F2) |
| `Bergman/Transfer` | correct |
| `Necessity` | correct |

## Blocker

**F1. `bergmanNorm_eq_lintegral` (`Bergman/Basic`) is false.** It is stated for an arbitrary `f : ℂ → ℂ`. In the Mathlib of this project `eLpNorm f p μ` is `∞` *by definition* if `f` is not `AEStronglyMeasurable` (`MeasureTheory/Function/LpSeminorm/Defs.lean`). For the indicator `f` of a non-measurable subset of the disc the left side is `∞`; the right side is at most its value for `f = 1`, which is `1`.
Checked in Lean (`scratch/rv1_a.lean`): the statement implies that the indicator of *every* `s : Set ℂ` is `AEStronglyMeasurable` for `bergmanMeasure 2` (the proof uses the `sorry` of `isProbabilityMeasure_bergmanMeasure`, a true statement).
Fix:
```lean
theorem bergmanNorm_eq_lintegral (hα : 1 < α) (hp : 0 < p)
    (hf : AEStronglyMeasurable f (bergmanMeasure α)) :
    bergmanNorm (ENNReal.ofReal p) α f = …
```
(or `hf : DifferentiableOn ℂ f (ball 0 1)`, as in the rest of the file). In `B_bergman.md` delete "`f` is arbitrary: use the version … that needs no measurability of `f`"; `lintegral_withDensity_eq_lintegral_mul_non_measurable` is still the convenient lemma for the change of density. No other module or document uses this theorem.

I looked for the same problem in all the other statements in scope: they assume `DifferentiableOn`, `MemHardy`, `MemBergman` or `ContinuousOn`, so the functions are measurable for the measures that occur, and there is no other case.

## Major

**F2. `exists_polynomial_bergmanNorm_sub_lt`: the written proof uses modules without `.olean`.** `TauCeti.MeasureTheory.Integral.BrezisLieb` and `TauCeti.MeasureTheory.Integral.Scheffe` have source but are not compiled (their imports are), and I found no Scheffé lemma in Mathlib by name. They are not needed. Proposed text:
"Let `f_ρ = f(ρ·)`, `c_p = max(1, 2^{p-1})`. For each `r < 1`, `M_p(r, f-f_ρ)^p ≤ c_p (M_p(r,f)^p + M_p(ρr,f)^p) ≤ 2c_p M_p(r,f)^p` by `monotoneOn_eLpNorm_circle`, and the right side is integrable for `2r(α-1)(1-r²)^{α-2}dr` because `f ∈ A^p_α` (`lintegral_bergmanMeasure_eq`). For fixed `r`, `f_ρ → f` uniformly on the circle of radius `r`. So `‖f-f_ρ‖^p → 0` by dominated convergence in `r` (`lintegral_bergmanMeasure_eq` for `f-f_ρ`, `tendsto_lintegral_of_dominated_convergence`)." It works for all `p > 0`; the measurability in `r` follows from continuity on `[0,1)`. The last step (Taylor polynomials of `f_ρ`) stays.

**F3. The documents do not say that `eLpNorm` is `∞` for non-measurable functions, and several library names are wrong.** With this Mathlib, `eLpNorm_mono_ae`, `eLpNorm_exponent_top`, and the formula with `∫⁻` all ask for `AEStronglyMeasurable`; every implementer will meet this. Add to `A_foundations.md` a line with the convention and one helper: `f` analytic in the disc is `AEStronglyMeasurable` for `bergmanMeasure α` (continuous on the ball, and the measure is carried by the ball), and `t ↦ f(r·toCircle t)` is continuous for `0 ≤ r < 1`. Names:

| In the document | Correct |
|---|---|
| `eLpNorm_eq_lintegral_rpow_enorm` | `eLpNorm_eq_lintegral_rpow_eNorm_toReal` (needs `AEStronglyMeasurable`; `…_enorm_toReal` is deprecated) |
| `eLpNorm_lim_le…` | `MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm` (needs measurability of the sequence and of the limit) |
| `Real.betaIntegral` | does not exist; `Complex.betaIntegral`, or `ProbabilityTheory.beta` with `beta_eq_betaIntegralReal` |
| `HasFPowerSeriesAt.iteratedDeriv…` | not found; the nearest is `HasFPowerSeriesOnBall.factorial_smul` (for `iteratedFDeriv`). Not needed: `differentiableOn_of_hasSum` and `hasSum_taylorCoeff` give a second power series for `f`; then `HasFPowerSeriesAt.eq_formalMultilinearSeries` |
| `DifferentiableOn.exists_…_exp` | not found. Use `TauCeti.exists_differentiableOn_eqOn_exp_comp` (`Analysis/Complex/BranchLogRoot`, compiled; simply connected open sets), or `DifferentiableOn.isExactOn_ball` (Mathlib) for `g'/g` |

## The factorization theorem

`exists_riesz_factorization` is true as stated for every `p > 0` and `f ≢ 0`: `B = f/g`, `|g| = |G|^{2/p}`, and the exponents in `hardyNorm 2 G ^ (2:ℝ) ≤ hardyNorm p f ^ p` are right. (Equality holds; `≤` is enough.) The other four statements of the module are true, for all real `s` and with or without zeros of `f`.

Library, all with `.olean`, and with all their Tau Ceti imports compiled:

| Name | Module |
|---|---|
| `TauCeti.montel` | `TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic` |
| `TauCeti.IsLocallyBoundedOn` (hypothesis of `montel`) | `TauCeti.Analysis.Normed.Group.LocallyBounded` |
| `TauCeti.hurwitz` (`(∀ z ∈ Ω, g z ≠ 0) ∨ ∀ z ∈ Ω, g z = 0`) | `TauCeti.Analysis.Complex.Conformal.Hurwitz` |
| `AnalyticOnNhd.exists_blaschkeProduct_div_mul_eq`, `TauCeti.norm_blaschkeProduct_le_one`, `TauCeti.norm_blaschkeProduct_eq_one` | `TauCeti.Analysis.Complex.Conformal.BlaschkeProduct` |
| `integral_haarAddCircle_comp_toCircle` | `TauCeti.MeasureTheory.Integral.Circle.Haar` |
| `AnalysisToolkit.monotoneOn_circleAverage_norm_rpow` | `AnalysisToolkit.CirclePolynomials.Hardy` |
| `AnalysisToolkit.norm_rpow_le_circleAverage` | `AnalysisToolkit.Complex.LocalEstimates` |

Missing `.olean` among the modules I examined: `TauCeti.MeasureTheory.Integral.BrezisLieb`, `TauCeti.MeasureTheory.Integral.Scheffe` (F2), and `TauCeti.Analysis.Complex.Conformal.Vitali` (not needed).

**F4 (minor). Clarify the written proof.**
1. `exists_zeroFree_majorant` does not return the Blaschke product. Say: `B_n := f(ρ_n·)/g_n`, analytic because `g_n ≠ 0`, `|B_n| ≤ 1` by the third conclusion.
2. Delete "choose `G_n(0) > 0`, and `g_n = G_n^{2/p}` with the corresponding branch". Only `|G_n| = |g_n|^{p/2}` is used (`exists_norm_eq_rpow_closedBall`).
3. Say why `g_n` is locally bounded: `|g_n| = |G_n|^{2/p}`. One call of `montel` with values in `ℂ × ℂ × ℂ` avoids three successive subsequences.
4. Hurwitz is needed only for `g`; `G ≠ 0` follows from `|G| = |g|^{p/2}`, the pointwise limit.
5. Give the names of the table instead of "search `Montel`".

## Constants and exponents

* (6) is printed with `C_α^{2/p}`. From (5) with constant `C`, `f = g^{2/p}`: `‖f‖_{A^{pα}_α} ≤ C^{2/p}‖f‖_{H^p}`. `HardyBergman` agrees. For `p = 2/α` it gives `C^α`, as in `forall_coeffNorm_le_iff`; for the constant `interpConst^{1/2α}` of Lemma 4 it gives the `√` of Theorem 5.
* `ENNReal.ofReal (p * α)`, `ofReal (p' * s)`, `ofReal (2 / α)`: positive in all statements. `ofReal ((2/α)·α) = 2`, `2/(2/α) = α`. For `C = 0`, `0 ^ (2/p) = 0`, and the statements stay true.
* `bergmanNorm_le_of_exponent`: the chain of the document is right, also for `β = 1`, `C = 0` and `f ≡ 0`.
* `α = 1` in `conjecture1At_iff`, `hardyBergman_iff`, `forall_coeffNorm_le_iff`: both sides true (with `C ≥ 1` in the third; with `C < 1` both false).
* `le_of_forall_bergmanNorm_le`: `β = 1` is covered by the proof (`c_1 = 1`). `hβ : 1 ≤ β` is necessary: for `β < 1` `bergmanMeasure β = 0` and the hypothesis is trivial.

## Minor

**F5.** Hypotheses that are not needed (the first two checked in Lean without them):
`taylorCoeff_dilate`: `hf` and `hρ` (true for every `f` and every `ρ : ℂ`); `hardyNorm_mono_exponent`: `hf`; `monotoneOn_eLpNorm_circle`, `tendsto_eLpNorm_circle`, `hardyNorm_eq_eLpNorm`, `hardyNorm_dilate`: `hp : p ≠ 0` (for `p = 0` both sides are `0`); `half_le_of_forall_hardyNorm_le`: `hβ : 0 < β` (if `β ≤ 0` the hypothesis fails for `1 + εz`). Fix: remove at least the first two.

**F6.** `hardyNorm_eq_eLpNorm` asks for analyticity in `ball 0 R`, `R > 1`, but `Hardy/Factorization` returns `AnalyticOnNhd ℂ g (closedBall 0 1)`, and `Transfer` and `exists_riesz_factorization` must convert. Fix: add `hardyNorm_eq_eLpNorm_of_analyticOnNhd (hf : AnalyticOnNhd ℂ f (closedBall 0 1))` to `Hardy/Basic`.

**F7.** `Defs`: there is no Lean statement of Question 1, and Conjecture 4 exists only as the two pieces `Conjecture4At` and `LogInequality`. Fix (optional): `def Conjecture4 : Prop := (∀ r, 1 < r → Conjecture4At r) ∧ ∀ f, Integrable f haarAddCircle → LogInequality f`, and a `Question1` with `deriv (uFun f) α ≤ 0` for `α > 1`, `f` without zeros and `hardyNorm 2 f = 1` (the paper says "outer").

**F8.** Docstring of `uFun`: say that `uFun f 1 = 0` in Lean, while the paper has `U_f(1) = 1` by the convention `A_1 = H`. (Document D says it; the definition does not.)

**F9.** B1, polar coordinates: `AnalysisToolkit.setLIntegral_ball_eq_lintegral_circleMap` (`Complex/Polar`, compiled) is the lemma to name. It asks for `Measurable f` on `ℂ`: use the indicator of the ball. The inner integral is over `Ioc 0 (2π)`, and `eLpNorm_circle_eq` identifies it.

**F10.** `NOTEBOOK.md`, item 4: `q → 0⁻` occurs twice (formula (21) and the next sentence), in the PDF and in the TeX, not three times. The items 1 and 9, which concern this scope, are right. I found no further errata in Section 1 and in the part of Section 2 up to Theorem 1.

## Definitions against the PDF

`hardyNorm` (p. 1), `binomCoeff` (2), `coeffNorm` (3), `bergmanNorm` (4) with `A_1 = H`, `mobiusMeasure`, `HardyBergman` (6), `interpConst`, `uFun` (11), `superlevel`, `rayMax` (14), `dirichletNorm` (17), Conjectures 1–4, (19) and Question 2 agree with the print, with these harmless differences:
* the paper defines `A^p_α` as the closure of the polynomials; `MemBergman` is "analytic with finite norm", and `exists_polynomial_bergmanNorm_sub_lt` with `exists_tendsto_bergmanNorm_sub` gives the equivalence;
* `Conjecture2` has `0 < l < 1`, which the paper leaves implicit (for `l > 1` the printed right side is negative). For `f ≡ 0` it is `0 ≤ …`;
* `Question2` has the hypothesis that the maximum is at `0`, from the context of (14), and `|f(0)|²`. For such `f` and `l < |f(0)|²` the set in `rayMax` is nonempty and bounded, because `|f(z)|²(1-|z|²) → 0` at the circle; `sSup` has no junk value;
* `LogInequality`: the two hypotheses exclude exactly the junk values of `Real.log 0` and of the Bochner integral. If `f` is not integrable, `rieszProj f = 0` and the statement is vacuous.
* `Conjecture1At 0` is false and `Conjecture4At 1` is trivially true; neither is used.

Remark for the author (from memory, not checked here): Conjectures 1 and 2 were proved after the paper by A. Kulikov, *Functionals with extrema at reproducing kernels*, GAFA 2022. If that is right, the docstrings and the README should say that "conjecture" refers to the paper.
