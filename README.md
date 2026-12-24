# Formalization of Brevig, Ortega-Cerdà, Seip and Zhao, *Contractive inequalities for Hardy spaces* (2018)

A Lean 4 / Mathlib formalization of

> O. F. Brevig, J. Ortega-Cerdà, K. Seip, J. Zhao, *Contractive inequalities for Hardy spaces*, Funct. Approx. Comment. Math. **59** (2018), 41–56. [doi:10.7169/facm/1680](https://doi.org/10.7169/facm/1680). arXiv:1706.00738. MR3858278.

The source is an early offprint of the journal, with pages 1–16; page numbers below and in the notebook are those of the offprint. The formalization was directed by one of the authors.

The paper studies inequalities with constant 1 for the Hardy spaces `H^p` of the disc: Carleman's inequality `∑ |a_n|²/(n+1) ≤ ‖f‖²_{H¹}` and its extensions to other `p`, their dual form, and the Riesz projection `P : L^r(𝕋) → H^q`. It proves partial results and states four conjectures.

## What is proved

The theorems, lemmas and corollaries of the paper, and the implications between its conjectures, with complete proofs: no `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`, and **no hypothesis taken from the literature**. The names are in the namespace `ContractiveHardy`.

| Paper | Lean | File |
|---|---|---|
| (1) Carleman, (3) Burbea, Theorem 1 | `carleman`, `burbea`, `theorem1`, `conjecture1At_two_div` | `LogConvex.lean` |
| (3), (5) and (6) are equivalent, with constants | `coeffNorm_eq_bergmanNorm`, `hardyBergman_iff`, `forall_coeffNorm_le_iff`, `conjecture1At_iff` | `Bergman/` |
| `A^p_α → H^p` as `α → 1⁺`; the polynomials are dense in `A^p_α` | `tendsto_bergmanNorm_nhdsGT_one`, `exists_polynomial_bergmanNorm_sub_lt` | `Bergman/Basic.lean` |
| (6) is best possible | `le_of_forall_bergmanNorm_le` | `Necessity.lean` |
| Lemma 2 with the case of equality, Corollary 3 | `lemma2`, `lemma2_eq_iff`, `corollary3` | `LogConvex.lean` |
| Lemma 4, (10), Theorem 5 | `lemma4`, `tendsto_interpConst`, `theorem5` | `Interpolation.lean` |
| (11), Question 1 and the computations on `U_f`; Question 1 implies Conjecture 1 | `hasDerivAt_uFun`, `uFun_add_le`, `exists_forall_deriv_uFun_neg`, `conjecture1_of_question1`, … | `UFunction.lean` |
| (12), (14), Theorem 6 | `bergmanNorm_rpow_eq_superlevel`, `measure_superlevel_add_one_le`, `theorem6` | `WeakType/Main.lean` |
| Conjecture 2 implies Conjecture 1; Question 2 implies Conjecture 2 | `conjecture1_of_conjecture2`, `conjecture2_of_question2` | `WeakType/Main.lean` |
| Lemma 7; Conjecture 3 for even integers; `β ≥ q/2` in (17) | `lemma7`, `conjecture3At_two_mul`, `half_le_of_forall_hardyNorm_le` | `Dirichlet.lean`, `Necessity.lean` |
| Duality of `H^p` and `L^r`, and of `A²_α` and `D_α`; (17) with a constant | `exists_rieszProj_eq_of_hardyDualNorm`, `iSup_pairing_bergman_eq`, `exists_hardyNorm_le_dirichletNorm` | `Riesz/Duality.lean` |
| (22), Lemma 8, the exponents given by interpolation, Theorem 9 | `rieszContractive_four_thirds`, `lemma8`, `lemma8_interval`, `rieszContractive_interpolation`, `theorem9` | `Riesz/Contractive.lean` |
| (21); (19) for `f ∈ L^r(𝕋)`, `r > 1`, and for `Pf ∈ H¹` | `tendsto_hardyNorm_nhdsGT_zero`, `logInequality_of_memLp`, `logInequality_of_hardyNorm_one` | `Riesz/LogMean.lean` |
| Theorem 10: Conjectures 1 and 4 imply Conjecture 3 | `theorem10` | `Riesz/Duality.lean` |

Results that the paper quotes and uses, proved here too:

| Quoted result | Lean | File |
|---|---|---|
| Hardy and Littlewood: (3) and (6) with a constant | `exists_coeffNorm_le`, `exists_hardyBergman` | `WeakType/Main.lean` |
| The maximal theorem of Hardy and Littlewood; Fatou's theorem | `exists_lintegral_radial_max_le`, `ae_tendsto_radialLimit` | `WeakType/Maximal.lean` |
| F. Riesz's factorization | `exists_riesz_factorization` | `Hardy/Factorization.lean` |
| Marzo and Seip: `P : L^∞ → H⁴` is contractive | `marzoSeip` | `Riesz/Contractive.lean` |
| M. Riesz's theorem; Kolmogorov's theorem (20) | `exists_hardyNorm_rieszProj_le_mul`, `exists_hardyNorm_rieszProj_le` | `Riesz/` |

**The conjectures.** "Conjecture" refers to the paper. Conjectures 1, 2 and 3 and the inequality (19) of Conjecture 4 have been proved in later papers (Kulikov; Llinares; Brevig, Llinares and Seip). For the rest of Conjecture 4 there is a preprint of Fu and Li (September 2026), which we have not checked. References in [`NOTEBOOK.md`](NOTEBOOK.md). Those proofs are not formalized here, except the cases of (19) in the table. In Lean the conjectures are definitions (`Conjecture1`, …), used as hypotheses only in the implications that the paper proves.

Not formalized: results that the paper mentions and does not use (the best constant of Hollenbeck and Verbitsky, the interpolation spaces of `H^p`, Helson's inequality for Dirichlet polynomials), the computation with Green's identities at the end of Section 3, (19) for `f ∈ L¹(𝕋)` with `Pf ∉ H¹` (a conjecture in the paper), and the numerical experiments of Section 5. The complete list is in [`blueprint/README.md`](blueprint/README.md).

## Statements

- The definitions are in [`ContractiveHardy/Defs.lean`](ContractiveHardy/Defs.lean).
- The circle is `UnitAddCircle` with its Haar measure of mass 1. Norms take values in `ℝ≥0∞`, so an inequality includes the case where the right-hand side is infinite.
- `A^p_α` is the space of analytic functions with finite norm; it is the closure of the polynomials (`exists_polynomial_bergmanNorm_sub_lt`, `exists_tendsto_bergmanNorm_sub`). `A^p_1 = H^p`, as in the paper.
- The Riesz projection of `f ∈ L¹(𝕋)` is the analytic function `∑_{n≥0} f̂(n) zⁿ`, and its norm is the norm of `H^q`.

## Repository

| Path | Content |
|---|---|
| `ContractiveHardy/` | the formalization |
| `ContractiveHardyChallenge.lean`, `ContractiveHardySolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | design and proof documents |
| `reviews/` | independent reviews of the definitions, statements and proof documents |
| `NOTEBOOK.md` | errors, clarifications and simplifications found in the paper |
| `fixed/` | the corrected paper (the TeX and the red-marked version are kept locally) |

## Checks

- [comparator](https://github.com/leanprover/comparator) checks the 69 main theorems. `ContractiveHardyChallenge.lean` states them with Mathlib only. See [`comparator/README.md`](comparator/README.md) and the log `comparator/last_run.log`.
- `lake build` gives no warning in `ContractiveHardy/` (Mathlib standard linter set) and `#lint` finds nothing. See [`blueprint/QUALITY_PASS.md`](blueprint/QUALITY_PASS.md).
- The axioms of all the theorems of `ContractiveHardy/` are `propext`, `Classical.choice` and `Quot.sound`.
- `ContractiveHardy/` has 20 files and about 9100 lines.

## Building

Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `b1f62893`, AnalysisToolkit `v0.3.0` (a private library of the same author; Mathlib and Tau Ceti come through it).

```sh
lake exe cache get
lake build ContractiveHardy
```
