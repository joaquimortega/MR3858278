# Notebook: Contractive inequalities for Hardy spaces (MR3858278)

O. F. Brevig, J. Ortega-Cerdà, K. Seip, J. Zhao, Funct. Approx. Comment. Math. 59 (2018), 41–56.

**Source.** The PDF used is an early offprint of the journal: its header still shows `** (201*), 1–16`, so it is not the version with the final page numbers. Page numbers below are those of the offprint. The TeX used for `fixed/` is arXiv 1706.00738v2; a full comparison with the PDF found the same mathematics, one different word (p. 2, "replacing `f` by `f^α`") and a different front matter.

## Mistakes and gaps in the paper
1. **p. 8 and Question 2, p. 9.** `λ < |f(0)|` should be `λ < |f(0)|²`. The same in Section 5 (p. 14): `0 < λ < |g(0)|²`.
2. **p. 9, proof of Theorem 6.** `x ↦ c^x/x` (`c > 1`) has a *minimum* at `x = 1/log c`, not a maximum. The choice needs `k - 1 ≥ 1`, that is `λ ≥ 1/e`; for smaller `λ` one uses (15).
3. **p. 10, second Green identity.** The signs of the two integrals of the intermediate line are wrong; the final formula is right (checked numerically).
4. **p. 12.** The norm of the Riesz projection is `1/sin(π/q)`, not `1/sin(πq)`; the limits are `q → 0⁺`, not `q → 0⁻` (twice).
5. **p. 14, proof of Theorem 10.** "Conjecture 3 with `r = 4/(4-q)`" should be Conjecture 4, and "Corollary 1" should be Conjecture 1.
6. **p. 15.** "contractive for `q ≥ 4(1-1/r)`" should be `≤`.
7. **p. 4, Lemma 2, equality.** False as stated if some `f_j = 0`, or if `k = 1`. The formal statement has `k ≥ 2` and the alternative `f_j = 0`. "Now obvious" needs an argument (`blueprint/C`).
8. **p. 9.** "It is clear that (16) holds for `λ` close to 1": here `λ < |f(0)|²`, and `|f(0)|² < 1` unless `f` is constant, so for `λ` near 1 there is nothing to prove. Near `|f(0)|²` it is clear only if almost every ray meets the set of maximum points of `|f(z)|²(1-|z|²)` only at `0`. In general the integral does not tend to `|f(0)|²`: for `f(z) = z`, moved by a Möbius map, the limit is `1/2` and `|f(0)|² = 1/4`.
9. **p. 2.** (3) is known for `p = 2/k` (Theorem 1), not only for `p = 1/k`. With `p = 1/k`, Burbea's result is (5) for `α = 2k` only.
10. **p. 12.** "The case `r = 1` follows by taking the limit" has a gap for `f ∈ L¹` that is in no `L^r`, `r > 1`. See the next section.
11. **p. 12.** "(18) (taken here only for `2 ≤ p ≤ 4`)" should be `2 ≤ q ≤ 4`; "the statement from `r = 1`" should be "for `r = 1`".
12. **p. 11.** The identification of `(H^p)*` with a quotient of `L^q` needs `p < ∞`.
13. **p. 9, end of the proof of Theorem 6.** "The estimate in (13) can therefore be improved" should be (15).
14. **p. 8.** Conjecture 2 needs a range for `λ`: `0 < λ < 1` (for `λ > 1` the right-hand side is negative). Question 2 is about functions such that `|f(z)|²(1-|z|²)` has its maximum at `0`, as in (14).
15. **p. 5, proof of Lemma 4.** The space `L^{2(k+θ)}(dÃ_θ)`, `θ = {α}`, is the interpolation space with parameter `η = θ(k+1)/(k+θ)`, not `θ`. The lemma is not affected, since `[ℓ², ℓ²]_η = ℓ²`. Also, `T` maps `ℓ²` to `L^p(𝔻, dA_α)` with `p = 2α`.
16. **p. 6, proof of Theorem 5.** `x ↦ x - log x - 1` increases only for `x ≥ 1`; one needs `kβ(k) ≥ 1`, which is true.
17. **p. 13, Lemma 8.** With `q > 1` the lemma does not give `r = ∞` from `r = 4/3`; this case is the theorem of Marzo and Seip. The formal statement allows `q ≥ 1`.
18. **p. 14, Theorem 10.** Lemma 7 and `2 < q < 4` give every `q > 2` except `q = 4`; there (18) is known, because `4` is even.
19. **p. 12.** The two inequalities after "so we get that" are Conjectures 1 (dual form) and 3; at that point they are known only for `p = 1, 2` and `q = 2, 4`.

## The conjectures today
"Conjecture" in this repository refers to the paper. Later work:
* Conjectures 1 and 2: A. Kulikov, *Functionals with extrema at reproducing kernels*, GAFA 32 (2022), 938–949.
* Conjecture 3: A. Llinares, *Contractive inequalities between Dirichlet and Hardy spaces*, Rev. Mat. Iberoam. 40 (2024), 389–398.
* Conjecture 4, the inequality (19): O. F. Brevig, A. Llinares, K. Seip, *Critical exponents of the Riesz projection*, Comput. Methods Funct. Theory 26, 123–140 (online 2024), doi 10.1007/s40315-024-00566-z.
* Conjecture 4, `1 < r < ∞`: X. Fu, D. Li, *On the contractivity of the Riesz projection*, arXiv:2609.08603 (September 2026, preprint; not checked here).

These theorems are not formalized here, with one exception: the inequality (19) is proved for every `f ∈ L^r(𝕋)`, `r > 1`, and for every `f ∈ L¹(𝕋)` with `Pf ∈ H¹`, with the idea of Brevig, Llinares and Seip: if `Pf = ΘE` (inner times outer), then `E(0) = ∫ conj(Θ) f`. For general `f ∈ L¹(𝕋)` only the inequality on the circles of radius `ρ < 1` is proved. (If `Pf ∉ H¹`, the identity `E(0) = ∫ conj(Θ) f` needs one more argument: `1/(1-z)` is in `H^p` and in `conj(H^p)`, `p < 1`, so the zero Fourier coefficient is not determined by the splitting alone. One can use `|{|Pf| > λ}| = o(1/λ)`.)

## Simplifications (the formal proof stays with the paper)
* Lemma 4 is Hölder's inequality for `|f|²(1-|z|²)`: `∫(F^k)^{1-θ}(F^{k+1})^θ dμ ≤ (∫F^k dμ)^{1-θ}(∫F^{k+1} dμ)^θ`. No interpolation of operators is needed.
* The inequality (14) holds for every `0 < λ < |f(0)|²`; that `|f(z)|²(1-|z|²)` has its maximum at `0` is not needed.
* In the limit `λ → 0` of (14) the hypothesis "outer" is not needed.

## Changes in the formalization
* Outer functions are used in the paper only because they have no zeros. Here the zeros of the dilations `f(ρ·)` are removed with finite Blaschke products, and `ρ → 1`.
* In Lemma 4 the change of measure is replaced by the weight `(1-|z|²)^{1/2}` in the operator.
* `P : L^∞ → H⁴`, quoted in the paper, is proved with the original argument of Marzo and Seip.
* The Riesz projection is treated on the circles of radius `ρ < 1`, without boundary values.
* "By the Cauchy–Schwarz inequality `|f(z)|²(1-|z|²) < 1`" if `f` is not a kernel (p. 7): proved by moving `z` to `0` with a Möbius map; equality in `|g(0)| ≤ ‖g‖₂` forces `g` to be constant.
* Lemma 7: the Cauchy–Schwarz inequality is applied to one factor at a time, by induction on `k`, with the weights of the paper.
* Fatou's theorem on radial limits, the maximal theorem, and the theorems of M. Riesz and Kolmogorov, quoted in the paper, are proved (M. Riesz's theorem comes from the library AnalysisToolkit).
* The hypothesis "outer" in the computations with `U_f` (pp. 6–7) is replaced by "without zeros", and it is dropped where no powers of `f` are taken. In Question 1 it is kept.
