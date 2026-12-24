# Quality pass (Tau Ceti filters)

One pass (2026-12-24) by an agent that had not written the proofs, on all the modules of `ContractiveHardy/` except `Defs.lean`; `Riesz/Poisson`, `Riesz/LogMean` and `Riesz/Duality` were done last, when they were finished.
`Defs.lean` and the statements of the tag `scaffold-reviewed` were not edited.

## Mechanical checks on the final tree
* `scripts/lbuild ContractiveHardy`: success (20549 jobs), no warning (Mathlib standard linter set). The challenge and solution files build too.
* `#lint in ContractiveHardy` (14 linters): 481 declarations plus 257 generated ones, no error.
* Axioms of all the theorems of `ContractiveHardy/` (437, private ones included, and 240 generated ones): `propext`, `Classical.choice`, `Quot.sound` only.
* `python3 scripts/check_statements.py scaffold-reviewed .`: only the two known changes, `lintegral_bergmanMeasure_eq` and `bergmanNorm_le_of_dilate` (a hypothesis less in each).
* `scripts/check_constants.sh`: the 116 constants of `ContractiveHardyChallenge.lean` (69 main theorems) are equal to those of the project.
* `scripts/check_binders.py ContractiveHardy`: nothing to review.
* No `sorry`, `axiom`, `native_decide` or `set_option` in `ContractiveHardy/`. 20 files, 9075 lines (before the pass: 18 files, 10105 lines).
* `scripts/KernelProfile.lean ContractiveHardy TauCeti`: 1276 constants in 13.5 s, no proof that is expensive for the kernel. It needs almost all of the 7 GB of the memory cap.

## Q1. Library duplicates: changed
Replaced by library lemmas:
* `Continuous.integrable_of_compactSpace` (Tau Ceti) for the integrability of continuous functions on the circle, in all the files.
* `TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero` for Parseval on a circle.
* `AddCircle.integral_haarAddCircle_comp_toCircle_eq_apply` (Tau Ceti) for the mean value property (`Contractive`, `LogMean`).
* `poissonKernel` (Mathlib) and `TauCeti.ofReal_poissonKernel_eq` for a private Poisson kernel; `TauCeti.fourierCoeff_star`, `TauCeti.norm_fourier_apply`, `TauCeti.fourier_one_pow_apply`, `AddCircle.fourierCoeff_fourier` for private Fourier coefficients.
* `Complex.norm_one_sub_conj_mul` and its neighbours (Tau Ceti) for the denominators of the Möbius maps.
* In `LogMean`: `Real.log_le_rpow_div`, `tendsto_rpow_sub_one_log`, `ConvexOn.map_integral_le`, `integral_eq_lintegral_pos_part_sub_lintegral_neg_part` (Mathlib), `Integrable.eLpNorm_one_eq_ofReal_integral_norm` (Tau Ceti).
* `exists_seq_strictMono_tendsto'`, `exists_seq_tendsto_ae`, `tsum_comp_le_tsum_of_injective`, `MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm` (Mathlib) for explicit sequences and for uniform convergence where Fatou is enough.

Left:
* Modules of Tau Ceti that are not compiled in the store and cannot be imported: `Complex/PowerSeries/{FourierCoeff,Identification,Coefficient}`, `Fourier/PartialSum`, `Fourier/Pairing`, `Poisson/Series`, `Circle/ContinuousMap`, `MeasureTheory/Function/L1Space/Star`. They would shorten `fourierCoeff_comp_mul_toCircle`, `taylorCoeff_eval`, `integral_rieszProj_mul_conj` and `integrable_conj`.
* `exp_integral_mul_le` is Jensen's inequality for a density; Mathlib has it for probability measures.

## Q2. Project duplicates: changed
* New module `Circle.lean`, the lowest one, with the facts on circles and discs that several files proved privately: `norm_mul_toCircle`, `mul_toCircle_mem_ball`, `continuous_comp_mul_toCircle`, `circleAverage_eq_integral_toCircle`, `integral_comp_mul_toCircle`, dilations, `eLpNorm_ofReal_rpow_eq_lintegral` and `eLpNorm_circle_rpow_eq_lintegral`.
* New module `Moebius.lean` with the isometry of `H²` given by a Möbius map; it was a part of `WeakType/Main`.
* `Hardy/Basic`: `hardyNorm_two_eq_tsum`, `eLpNorm_two_circle_sq`, `hardyNorm_congr`, `eLpNorm_circle_le_hardyNorm`, `memHardy_of_analyticOnNhd`, `hardyNorm_le_of_norm_le`, `exists_normalized`, and the Taylor polynomials (two versions, in `WeakType/Main` and `WeakType/Maximal`). `Coefficients`: `coeffNorm_rpow_two`, `taylorCoeff_eval`. `Bergman/Basic`: `bergmanNorm_one`, `bergmanNorm_of_one_lt`, `bergmanNorm_const_mul`, `mobiusMeasure_eq_lintegral_ray`. `WeakType/Main`: the elementary facts on `|f|²(1-|z|²)`.
* `Riesz/Poisson` and `Riesz/Basic` had two Poisson kernels and two proofs of the contraction in `L^r`. `Riesz/Poisson` is now below `Riesz/Basic` and has one Poisson integral, for functions with values in a real normed space; `poissonInt_eq_rieszProj_add_conj` connects it with the Riesz projection, and `exists_poisson_split` follows from it.
* `eNorm_integral_mul_conj_le`, `fourierCoeff_comp_mul_toCircle`, `integrable_conj`, `rieszProj_add`, `rieszProj_smul` in `Riesz/Basic`, used in `Contractive`, `LogMean` and `Duality`.
* In `LogMean` the two proofs of (19) share `norm_integral_conj_mul_rieszProj_le`.
* No name is declared twice in the project any more, and every declaration that is not in the tag `scaffold-reviewed` is used.

Left: `kernelProfile` in `WeakType/Maximal` is the Poisson kernel as a function of the distance on the circle, which the theorem on radial kernels of Tau Ceti asks for; it is connected with `poissonKernel` by `poissonKernel_eq_kernelProfile`.

## Q3. Hypotheses and imports: changed
The linter of unused arguments reports nothing. `exists_seq_ae_tendsto_poissonInt` lost a hypothesis. Every import was removed in turn and the file elaborated: nine were not needed and are removed (among them `Hardy/Factorization` and `Necessity` in `Dirichlet`, which only needs `Hardy/Basic`). It was not checked systematically whether hypotheses can be weakened.

## Q4. Proofs: changed
Before the pass 26 declarations had 59 to 100 lines; now one has more than 60 (`logInequality_of_hardyNorm_one`, 61, it had 100) and six have 51 to 57. Split or shortened (lines before and after):
* `lintegral_iInf_le_superlevel` (99, 9, with the lemma `iInf_le_lintegral_ray` of 55), `logInequality_circle` (97, 33), `integrable_log_radialLimit` (92, 41), `exists_pairing_representation` (92, 42), `measure_superlevel_le_of_exp_le` (89, 21), `tendsto_uFun_one` (88, 47), `norm_zero_le_of_radius` (87, 47), `exists_of_coeffNorm_mul_eq` (78, 39), `log_norm_le_poissonInt` (77, 44), `le_of_forall_bergmanNorm_le` (75, 42), `exists_enorm_le_mul_eLpNorm` (75, 43), `lemma8_interval` (72, 10), `tsum_kernel_le` (71, 22), `hardyBergman_two_of_question1` (69, 21), `lemma2_eq_iff` (68, 44), `rieszProj_testFun` (68, 9), `integral_norm_rieszProj_rpow_le` (68, 30), `interpConst_le` (66, 38), `exists_forall_deriv_uFun_neg` (64, 36), `iSup_pairing_bergman_eq` (58, 16).
* Detours removed: uniform convergence where Fatou is enough (`hardyNorm_eq_eLpNorm`, `bergmanNorm_le_of_dilate`); the test function of Theorem 9 is an analytic function times the conjugate of an analytic function, so its coefficients need no double series; Kolmogorov's inequality for a nonnegative function uses `Pf` itself; `log|g| ≤ P[log|g*|]` is one application of Fatou with the radial maximal function, without positive and negative parts.

The mathematical arguments are the same.

## Q5. Names and docstrings: changed
Every declaration has a docstring, private ones included. Renamed (private): `theorem9_real` to `le_of_rieszContractive`, names with `enorm` to `eNorm` where they were new. Two broken docstrings (`theorem9`, `exists_rieszProj_eq_of_hardyDualNorm`) are repaired. No docstring mentions other projects, agents, or the state of the work; mistakes of the paper are in `NOTEBOOK.md`.

## Q6. Blueprint: changed
* README: the new modules and the graph of the imports.
* A: `Circle.lean`; Parseval, Taylor polynomials; the norm on the circle and the factorization with Fatou.
* B: `bergmanNorm_le_of_dilate` with Fatou for all `α ≥ 1`; the mean value inequality used for the completeness.
* C: the lemmas that are used; the converse in the case of equality of Lemma 2 with the norms from the binomial series; references to scratch files removed.
* D: section D0 for `Moebius.lean`; the implementation notes are integrated in the text; the final proofs of `ae_tendsto_radialLimit`, `tendsto_uFun_one` and `norm_sq_mul_lt`.
* E: section E0 for `Riesz/Poisson.lean`; `exists_poisson_split` through the Poisson integral; the test function of Theorem 9; the constant in Kolmogorov's theorem; the common step of the two proofs of (19); the outer function as `exp(2Pu-∫u)`; the lemmas for the duality.

## Candidates for the library
General lemmas; (p) marks private ones. That they are missing from Mathlib, Tau Ceti and AnalysisToolkit was checked by name and keyword only.

| Name | File | Statement |
|---|---|---|
| `circleAverage_eq_integral_toCircle`, `continuous_comp_mul_toCircle` | `Circle` | circle averages as integrals over `UnitAddCircle`; continuity of `t ↦ f(r e(t))`, `f` continuous in the disc |
| `exists_binomCoeff_bounds`, `tendsto_binomCoeff_div_rpow` (p) | `Coefficients` | `c_α(n) / (n + 1)^(α - 1) → 1 / Γ(α)` for the coefficients of `(1 - z)^(-α)` |
| `monotoneOn_eLpNorm_circle`, `hardyNorm_eq_eLpNorm` | `Hardy/Basic` | the `L^p` norms on circles increase, `0 < p ≤ ∞`; the Hardy norm of a function analytic in a larger disc |
| `hardyNorm_two_sq_eq_tsum`, `norm_sq_mul_le` | `Hardy/Basic` | Parseval in `H²` and the point evaluations |
| `exists_riesz_factorization` | `Hardy/Factorization` | F. Riesz: `\|f\| = \|B\| \|G\|^(2/p)`, `\|B\| ≤ 1`, `G ∈ H²` without zeros |
| `lintegral_mobiusMeasure_eq`, `lintegral_Ioc_radial` | `Bergman/Basic`, `WeakType/Main` | the Möbius invariant measure in polar coordinates |
| `exists_tendsto_bergmanNorm_sub`, `exists_polynomial_bergmanNorm_sub_lt` | `Bergman/Basic` | the weighted Bergman spaces are complete and the polynomials are dense, `0 < p < ∞` |
| `hardyNorm_moebiusOp` | `Moebius` | `h ↦ (h ∘ φ_a) √(1 - \|a\|²) / (1 - ā z)` is an isometry of `H²` |
| `isDoubling_haar` (p), `exists_lintegral_uncentered_le` (p) | `WeakType/Maximal` | the Haar measure of the circle is doubling; the maximal function is bounded in `L²(𝕋)` |
| `poissonKernel_eq_kernelProfile` (p), `antitoneOn_kernelProfile` (p) | `WeakType/Maximal` | the Poisson kernel decreases with the distance on the circle |
| `exists_lintegral_radial_max_le`, `lintegral_radial_max_lt_top` | `WeakType/Maximal` | radial maximal theorem of Hardy and Littlewood for `H^p`, `0 < p < ∞` |
| `ae_tendsto_radialLimit`, `eLpNorm_radialLimit` | `WeakType/Maximal` | Fatou's theorem for `H^p` and the norm of the radial limits |
| `integrable_log_radialLimit` | `Riesz/LogMean` | `log \|g*\|` is integrable for `g ∈ H^q`, `g ≢ 0` |
| `eLpNorm_poissonInt_le`, `tendsto_eLpNorm_poissonInt_sub` | `Riesz/Poisson` | the Poisson means are contractions of `L^r(𝕋)` and converge in `L¹(𝕋)` |
| `exp_integral_mul_le` (p) | `Riesz/Poisson` | Jensen's inequality for the exponential and a density with integral one |
| `poissonInt_eq_rieszProj_add_conj` | `Riesz/Basic` | the Poisson integral as an analytic part plus an antianalytic part |
| `fourierCoeff_comp_mul_toCircle`, `fourierCoeff_comp_mul_toCircle_of_neg` | `Riesz/Basic` | Fourier coefficients of an analytic function on a circle |
| `exists_hardyNorm_rieszProj_le_mul` | `Riesz/Basic` | theorem of M. Riesz for functions of `L^q(𝕋)`, `1 < q < ∞` |
| `marzoSeip` | `Riesz/Contractive` | `P : L^∞(𝕋) → H⁴` is a contraction |
| `exists_hardyNorm_rieszProj_le` | `Riesz/LogMean` | Kolmogorov: `‖P f‖_q ≤ C / (1 - q) ‖f‖₁`, `0 < q < 1` |
| `tendsto_integral_rpow_rpow_inv` (p) | `Riesz/LogMean` | on a probability space `‖a‖_s → exp ∫ log a` as `s → 0⁺` |
| `exists_strongDual_comp_eq` (p) | `Riesz/Duality` | a functional dominated by `‖T v‖` factors through a bounded functional on the target of `T` |
| `exists_rieszProj_eq_of_hardyDualNorm` | `Riesz/Duality` | the dual of `H^p` as a quotient of `L^r(𝕋)`, `1 ≤ p < ∞` |
