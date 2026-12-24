# Notebook: Contractive inequalities for Hardy spaces (MR3858278)

O. F. Brevig, J. Ortega-Cerdà, K. Seip, J. Zhao, Funct. Approx. Comment. Math. 59 (2018), 41–56.

**Source.** The PDF used is an early offprint of the journal: its header still shows `** (201*), 1–16`, so it is not the version with the final page numbers. Page numbers below are those of the offprint. The TeX used for `fixed/` is arXiv 1706.00738v2; a full comparison with the PDF found the same mathematics, one different word (p. 8, "replacing `f` by `f^α`") and a different front matter.

## Mistakes and gaps in the paper
1. **p. 8 and Question 2, p. 9.** `λ < |f(0)|` should be `λ < |f(0)|²`. The same in Section 5 (p. 15): `0 < λ < |g(0)|²`.
2. **p. 9, proof of Theorem 6.** `x ↦ c^x/x` (`c > 1`) has a *minimum* at `x = 1/log c`, not a maximum. The choice needs `k - 1 ≥ 1`, that is `λ ≥ 1/e`; for smaller `λ` one uses (15).
3. **p. 10, second Green identity.** The signs of the two integrals of the intermediate line are wrong; the final formula is right (checked numerically).
4. **p. 12.** The norm of the Riesz projection is `1/sin(π/q)`, not `1/sin(πq)`; the limits are `q → 0⁺`, not `q → 0⁻` (twice).
5. **p. 14, proof of Theorem 10.** "Conjecture 3 with `r = 4/(4-q)`" should be Conjecture 4, and "Corollary 1" should be Conjecture 1.
6. **p. 15.** "contractive for `q ≥ 4(1-1/r)`" should be `≤`.
7. **Lemma 2, equality.** False as stated if some `f_j = 0`, or if `k = 1`. The formal statement has `k ≥ 2` and the alternative `f_j = 0`. "Now obvious" needs an argument (`blueprint/C`).
8. **p. 9.** "(16) holds for `λ` close to 1" means close to `|f(0)|²`.
9. **Introduction.** (3) is known for `p = 2/k` (Theorem 1), not only for `p = 1/k`.
10. **p. 13.** "The case `r = 1` follows by taking the limit" has a gap for `f ∈ L¹` that is in no `L^r`, `r > 1`. See the next section.

## An observation that is not in the paper
The inequality (19), the second part of Conjecture 4, **is true for `f ∈ L²(𝕋)`**. If `Pf = ΘE` (inner times outer), then `∫ conj(Θ) f = ∫ conj(Θ) Pf = E(0)`, because `conj(Θ)(f - Pf)` has mean zero, and `|E(0)| = exp ∫ log|Pf|`. For `f ∈ L¹(𝕋)` the same proof gives the inequality on every circle of radius `ρ < 1`.

## Simplifications (the formal proof stays with the paper)
* Lemma 4 is Hölder's inequality for `|f|²(1-|z|²)`: `∫(F^k)^{1-θ}(F^{k+1})^θ dμ ≤ (∫F^k dμ)^{1-θ}(∫F^{k+1} dμ)^θ`. No interpolation of operators is needed.
* In the limit `λ → 0` of (14) the hypothesis "outer" is not needed.

## Changes in the formalization
* Outer functions are used in the paper only because they have no zeros. Here the zeros of the dilations `f(ρ·)` are removed with finite Blaschke products, and `ρ → 1`.
* In Lemma 4 the change of measure is replaced by the weight `(1-|z|²)^{1/2}` in the operator.
* `P : L^∞ → H⁴`, quoted in the paper, is proved from the inequality `|w|⁴ ≤ 1 - 4 re s + 2 re s²`, `s = w conj v`, for `|w+v| ≤ 1`.
* The Riesz projection is treated on the circles of radius `ρ < 1`, without boundary values.
