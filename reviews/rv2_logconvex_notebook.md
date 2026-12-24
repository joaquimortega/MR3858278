# rv2: `LogConvex`, `Interpolation`, `Dirichlet`, blueprint C, `NOTEBOOK.md`

Read: the PDF (all 16 pages as images), `Defs.lean`, the three modules, blueprint C, and the modules they use. The notebook changed while I was reading; the item numbers are those of the working copy with 14 items. "Offprint page" = page number printed in the PDF.

## Verdicts
| Object | Verdict |
|---|---|
| `LogConvex.lean` | Accept. All statements true and faithful. |
| `Interpolation.lean` | Accept. All statements true and faithful. |
| `Dirichlet.lean` | Accept. All statements true and faithful. |
| Blueprint C | Accept after small corrections (3–6). |
| `NOTEBOOK.md` | One erratum of the paper is missing (1), one item is not right as written (2), wrong page numbers (7). |

No blocker in my scope. One false statement seen outside it (13).

## Major
**1. Notebook, missing erratum: Lemma 4, offprint p. 5.** The paper sets `θ = {α}` and states `[L^{2k}(dA_k), L^{2(k+1)}(dA_{k+1})]_θ = L^{2(k+θ)}(dÃ_θ)` with equal norms. The interpolation parameter is wrong. With parameter `η` the exponent `s` satisfies `1/s = (1-η)/(2k) + η/(2k+2)`; `s = 2(k+θ)` needs `η = θ(k+1)/(k+θ)`, which is not `θ` for `0 < θ < 1` (`k = 2`, `θ = 1/2`: parameter `θ` gives the exponent `4.8`, not `5`; the right one is `η = 0.6`). With `[·,·]_η` the formula for `dÃ_θ` is right (`(1-η)(k+θ)/k = 1-θ`, `η(k+θ)/(k+1) = θ`), and so is the lemma, since `[ℓ²,ℓ²]_η = ℓ²` for every `η`. Blueprint C2 uses the right parameter `t = θ(k+1)/α` without saying that the paper differs.
*Fix:* add to the notebook: "**p. 5, proof of Lemma 4.** The space `L^{2(k+θ)}(dÃ_θ)`, `θ = {α}`, is the interpolation space with parameter `η = θ(k+1)/(k+θ)`, not `θ`. The lemma is not affected." Correct `fixed/` (`[·]_θ` → `[·]_η`, define `η`; also `[ℓ²,ℓ²]_η = ℓ²`), and add a remark in blueprint C2.

**2. Notebook item 8 (offprint p. 9, "(16) holds for `λ` close to 1").** The proposed correction "close to `|f(0)|²`" is not supported by the reason given in the paper. If `f` is not constant and the maximum is at `0`, then `|f(0)|² < ‖f‖² = 1`, so `λ` near `1` is outside the range and the printed sentence is empty. For `λ → |f(0)|²` the integral need not tend to `|f(0)|²`: take `f = zⁿ` moved by a Möbius map so that a maximum point goes to `0`. The maximum `M = |f(0)|²` is then attained on a whole circle through `0`, the superlevel sets are annuli, and the integral in (16) tends to `(n+1)M = (n/(n+1))ⁿ` (for `n = 1`: `1/2`, while `M = 1/4`; computed: `0.5016` at `λ = 0.99999 M`). It is still `< 1` there, but in general this needs a proof. It is clear if almost every ray meets the set of maximum points only at `0`.
*Fix:* reword item 8: "for `λ` near 1 there is nothing to prove unless `f` is constant, because `λ < |f(0)|² < 1`. Near `|f(0)|²` it is clear only if almost every ray meets the set where the maximum is attained only at `0`." In `fixed/` do not replace "close to 1" by "close to `|f(0)|²`" with "this is obvious" after it. The README may keep "not formalized".

## Minor: blueprint C
**3. Names that do not exist** (checked with `#check` or `grep`): `Finset.sum_div_sq_le…`, `inner_mul_le_norm_mul_norm`, `ENNReal.tsum_mul_tsum…`, `Finset.sigmaAntidiagonalEquivProd`. Use `Finset.sum_mul_sq_le_sq_mul_sq`, `Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul`, `Finset.sq_sum_div_le_sum_sq_div`, `ENNReal.tsum_mul_left`/`_right`, `tsum_sigma'` (the `ENNReal.` version is deprecated), `Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd`.

**4. `lemma2_eq_iff`.** The proof is right. Three details for a literal implementer:
 * Equality in Cauchy–Schwarz, without a library lemma: for `v_i > 0`, `S = ∑v_i²`, `P = ∑u_iv_i`: `∑|u_i - (P/S)v_i|² = ∑|u_i|² - |P|²/S = 0`.
 * Several functions: use only the pairs `(i₀, j)`, `j ≠ i₀`, with `i₀` fixed. The number `w` is `a_1(f_{i₀})/(α_{i₀}a_0(f_{i₀}))`, so it does not depend on `j`. This avoids the induction and the need that `∏_{i≠i₀}f_i ≢ 0`.
 * `lemma2` is for a nonempty type. For the group `(f_{i₀}f_j)·∏_{others}` a version for a nonempty `Finset` is needed, and the case of exactly two indices is separate (the empty product has no norm here, `α = 0`). State the auxiliary lemma `coeffNorm (∑ i ∈ s, α i) (∏ i ∈ s, f i ·) ≤ ∏ i ∈ s, coeffNorm (α i) (f i)` for `s.Nonempty`.

**5. `corollary3`.** The text begins with an abandoned argument ("take `p = p' = 2` … precisely", "for `f` without zeros put `g = f^{p'α/2}`"). Keep only the part from "In Lean choose `p' = 2/α`". That part is complete and right, and it needs no roots. It uses `hardyBergman_iff` twice: at `α` (from `p` to `2/α`) and at `kα` (from `2/α` to `p'`).

**6. `lemma7`.** "Induction for `N_j(g) := ‖g‖` weights" is not a proof. An induction that is the argument of the paper and needs neither `taylorCoeff` of a power nor `piAntidiag`: let `a^{(j)}` be the coefficients of `f^j`, `S_1(n) = |a_n|²/c_β(n)`, `S_{j+1}(n) = ∑_{i+l=n}S_j(i)S_1(l)`.
 (a) `|a^{(j)}_n|² ≤ c_{jβ}(n)S_j(n)`: Cauchy–Schwarz with weights `c_{jβ}(i)c_β(l)` and `binomCoeff_add`.
 (b) `V(n) = c_β(n)c_{kβ}(n)` satisfies `V(i+l) ≤ V(i)V(l)` (`binomCoeff_add_index_le` for `β` and `kβ`), hence `∑V S_{j+1} ≤ (∑V S_j)(∑V S_1)`.
 (c) `∑V S_1 = ‖f‖²_{D_{kβ}}`, so `‖f^k‖²_{D_β} ≤ ∑V S_k ≤ ‖f‖^{2k}_{D_{kβ}}`.

## Minor: notebook
**7. Page numbers.** Item 10: the sentence is on p. **12**, not 13. Item 1: `|g(0)|` in Section 5 is on p. **14**, not 15. "Source": "replacing `f` by `f^α`" is on p. **2**, not 8. Item 9: say p. 2, and also that "Burbea's result is equivalent to (5) for `α = k`" is not right with `p = 1/k` (that gives only `α = 2k`). Item 7: p. 4.

**8. Small points of the paper that are missing** (one line each is enough):
 * p. 5, proof of Lemma 4: `T` maps `ℓ²` to `L^p(𝔻, dA_α)`; here `p = 2α`.
 * p. 6, proof of Theorem 5: `x ↦ x - log x - 1` increases only for `x ≥ 1`; one needs `kβ(k) ≥ 1` (true, in blueprint C).
 * p. 13, Lemma 8: with `q > 1` the lemma does not give the endpoint `r = 4/3` (`q = 1`, `q* = ∞`) of "`4/3 ≤ r ≤ 2` implies `2 ≤ r ≤ ∞`". Harmless: `r = ∞` is known.
 * p. 14, Theorem 10: Lemma 7 applied to `2 < q < 4` gives every `q > 2` except `q = 4`; there one uses that (18) is known for even integers. The formal proof needs this case.
 * p. 12: the two inequalities after "so we get that" are conditional (Conjectures 1 and 3); known at that point only for `p = 1, 2` and `q = 2, 4`.

**9. (19) for all `f ∈ L¹`.** The last remark of the notebook ("one can use `|{|Pf| > λ}| = o(1/λ)`") does work. Complete argument, if it is wanted: let `F ∈ H^s`, `s > 0`, with `|{|F| > t}| = o(1/t)`. Then `∫_{|F| ≤ t}F → F(0)`. Proof: `O_t` outer with `|O_t| = min(1, t/|F|)`, `w = log⁺(|F|/t)`, `v` its conjugate function. `∫FO_t = F(0)O_t(0) → F(0)`; `|∫_{|F|>t}FO_t| ≤ t|{|F|>t}| → 0`; on `{|F| ≤ t}`, `|1-O_t| ≤ |v|`, so the rest is `≤ (∫_{|F|≤t}|F|²)^{1/2}‖w‖₂ = (o(t)·o(1/t))^{1/2} → 0`. Apply it to `E` and to `k = Θ·conj(f - Pf)`, `k(0) = 0`: `∫conj(Θ)f = E(0)`. Kolmogorov's weak type inequality and the density of `L²` give the hypothesis. No change of the statements is required.

**10. References in "The conjectures today".** Checked: Kulikov, Llinares, and Fu–Li (arXiv 2609.08603) exist and say what is written (from abstracts and search results). Brevig–Llinares–Seip: title and doi right, and their Theorem 1 is (19) for all `L¹`; the volume is known: Comput. Methods Funct. Theory **26**, 123–140 (online October 2024).

## Minor: Lean
**11. Hypotheses.** `coeffNorm_mul_le` holds for `0 < α`, `0 < β` (only `binomCoeff_pos` is used); weakening is optional. The hypothesis `hq : 0 < q` of `lemma7` replaces `2 ≤ q` of the paper; this is a correct generalization. In `lemma2_eq_iff` the hypothesis `MemBergman` cannot be weakened to analytic: for `f_1 = f_2 = (1-z)^{-1}`, `α_1 = α_2 = 1`, (8) is `∞ = ∞`, and `w = 1 ∉ 𝔻`.

**12. Imports.** `Dirichlet.lean` imports `Hardy.Factorization` and `Necessity`; neither is used by the proofs of C3 (`Hardy.Basic` is enough). If `Riesz/Duality` relies on `Necessity` through it, import it there.

## Outside my scope
**13. Blocker in `Bergman/Basic.lean`, `bergmanNorm_eq_lintegral`: false for arbitrary `f`.** In this Mathlib `eLpNorm f p μ = ∞` if `f` is not a.e. strongly measurable (`eLpNorm_of_not_aestronglyMeasurable`, checked). For the indicator of a non-measurable subset of the disc the left-hand side is `∞` and the right-hand side is `≤ 1`. *Fix:* add `hf : DifferentiableOn ℂ f (ball 0 1)`. The file `scratch/rv1_a.lean` shows that the first referee is looking at the same point. The statements of my modules are not affected: all the functions are analytic in the disc.

## What was checked
* **Constants.** `√(2/(e log 2)) = 1.03027942…`, square `1.06147569…`; `theorem5_const` proved in Lean from the `d9` bounds of Mathlib (`scratch/rv2_a.lean`). `interpConst`: equal to 1 at integers; maximum on a grid of `[2, 22)` is `1.0614757` at `α = 2.4425` (theory: `1 + 1/log 2 = 2.4427`), below the bound and equal to it in the limit. `interpConst 1000.5 = 1.0000001`. The chain in the proof of Theorem 5 checked by hand; `1 + 1/β(k) ∈ [k, k+1]`.
* **Principal branch.** `re(1 - wz) > 0`, so `(1 - wz) ^ (-(α i) : ℂ)` is analytic; its Taylor coefficients agree with `c_α(n)wⁿ` to `1e-15` for random `w`, `α`. Equality in (8) for three factors to 14 digits, common value `(1-|w|²)^{-∑α/2}`; strict inequality when one `w` is different. The coercion is `-↑(α i)`.
* **Degenerate cases.** `f_i ≡ 0` with another norm `∞`: `0 ≤ 0·∞ = 0`. `c_i = 0` is covered by the first alternative. `C = 0` in `HardyBergman`: hypothesis false (`f = 1`). `∞` on the right: all constants are positive.
* **Riesz–Thorin (Tau Ceti).** `TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_ne_top` applies: with `T : SimpleFunc ℕ ℂ →ₗ[ℂ] (ℂ →ₘ[mobiusMeasure] ℂ)`, `count` on `ℕ`, `p₀ = p₁ = 2`, `q₀ = 2k`, `q₁ = 2k+2`, `t = θ(k+1)/(k+θ)`, the application is proved in `scratch/rv2_a.lean`, exponents included. To be added to the blueprint: `T` must be defined and linear on *all* simple functions, also those not in `ℓ²` (constants, for example). This is fine, because `∑a_nzⁿ` converges in the disc for bounded `a`, and for `a ∉ ℓ²` the endpoint bounds read `≤ M·∞ = ∞`, as `M₀, M₁ > 0`. The bounds and the final constant of C2 are right.
* **Errata.** Items 1–7, 9–14 agree with the PDF (except the pages in 7). Item 3 checked numerically for `f = 1 + 0.3z + 0.2iz²`, `λ = 1/2`: `μ(E) = 1.23268`; printed intermediate line `0.76732`; with both signs changed `1.23268`; final formula `1.23268`. Not run: numerical tests of Lemma 7, Lemma 4 and Theorem 5 on random functions; their proofs were checked by hand.
