# Blueprint: Contractive inequalities for Hardy spaces (MR3858278)

Source: `literature/2018FunctionesetApproximation.pdf` (authoritative; an early offprint, its header still shows `** (201*), 1–16`; the final pages are 41–56). The TeX (arXiv 1706.00738v2) has the same text and formulas (compared word by word; one word, "replacing `f` by/with `f^α`", and the front matter differ).

| Document | Lean modules (`ContractiveHardy/`) | Part of the paper |
|---|---|---|
| `A_foundations.md` | `Defs`, `Circle`, `Coefficients`, `Hardy/Basic`, `Hardy/Factorization` | Section 1, notation |
| `B_bergman.md` | `Bergman/Basic`, `Bergman/Transfer`, `Necessity` | (3)–(7), `A^p_α → H^p` |
| `C_logconvex_interpolation.md` | `LogConvex`, `Interpolation`, `Dirichlet` | Lemma 2, Thm 1, Cor 3, Lemma 4, (10), Thm 5, Lemma 7 |
| `D_weak_type.md` | `Moebius`, `WeakType/Maximal`, `WeakType/Main`, `UFunction` | (11), Question 1, Section 3 |
| `E_riesz.md` | `Riesz/Poisson`, `Riesz/Basic`, `Riesz/Contractive`, `Riesz/LogMean`, `Riesz/Duality` | Section 4 |

```
Circle, Coefficients → Hardy/Basic
Hardy/Basic          → Hardy/Factorization, Bergman/Basic, Moebius, Riesz/Basic
Bergman/Basic, Hardy/Factorization → Bergman/Transfer → LogConvex → Interpolation
Bergman/Basic        → Necessity
Hardy/Basic          → Dirichlet
Hardy/Factorization  → WeakType/Maximal
Moebius, Interpolation, WeakType/Maximal → WeakType/Main → UFunction
Circle → Riesz/Poisson → Riesz/Basic → Riesz/Contractive
Riesz/Contractive, WeakType/Maximal → Riesz/LogMean
Riesz/Contractive, WeakType/Main, Dirichlet, Necessity → Riesz/Duality
```

"Conjecture" and "Question" refer to the paper; what is known today is in `NOTEBOOK.md`.

Quoted results that are proved here: Hardy–Littlewood's maximal theorem, F. Riesz's factorization, Fatou, Hardy–Littlewood's inequality (6) with a constant, Marzo–Seip (`L^∞ → H⁴` and the interpolation), M. Riesz, Kolmogorov (20), duality of `H^p`.
Not formalized: the best constant of Hollenbeck–Verbitsky (quoted, not used), `[H^p,H^q]_θ ≅ H^r` (quoted, not used), Helson's inequality for Dirichlet polynomials (an example of the introduction), the computation with Green's identities at the end of Section 3 (it leads to no statement), the comment that (16) holds for `λ` close to 1 (see the notebook), the inequality (19) for the functions `f ∈ L¹(𝕋)` with `Pf ∉ H¹` (a conjecture in the paper), Section 5 (numerical experiments).

Guides: `GUIDE_impl.md`, `GUIDE_review.md`. The statements are those of the tag `scaffold-reviewed`.
