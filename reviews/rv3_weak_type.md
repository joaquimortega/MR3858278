# Referee 3: weak type, `U_f`, Question 1

Scope: `WeakType/Maximal.lean`, `WeakType/Main.lean`, `UFunction.lean`, `blueprint/D_weak_type.md`, and in `Defs.lean`: `superlevel`, `uFun`, `rayMax`, `Conjecture2`, `Question2`. Compared with pp. 6–10 of the PDF.

## Verdicts
| Module | Verdict |
|---|---|
| `Defs.lean` (this part) | True and faithful; **Question 1 is missing** (finding 1); docstring of `uFun` (5) |
| `WeakType/Maximal.lean` | Accept; the statements are right. Blueprint: small corrections (7, 8) |
| `WeakType/Main.lean` | All statements true; accept after removing unused hypotheses (2, 3, 4). One proof is unfinished in the blueprint (6) |
| `UFunction.lean` | All statements true; accept after adding Question 1 (1); superfluous `h0` (4) |

No blocker. No false statement was found.

## Findings

**1. (major, completeness) Question 1 is not formalized.** The title of `UFunction.lean`, of `D_weak_type.md` and the table of the README announce it, the list "Not formalized" does not mention it, and there is no declaration. The paper also says that a positive answer is enough ("it would be enough to prove that `U_f(α) ≤ 1` … to conclude"). `Question2` has both the definition and the implication. Proposed (elaborates, `scratch/rv3_maximal.lean`):
```lean
/-- Question 1, for the functions without zeros (the paper: outer functions): `U_f' ≤ 0` on `(1, ∞)`. -/
def Question1 : Prop :=
  ∀ f : ℂ → ℂ, MemHardy 2 f → (∀ z ∈ ball (0 : ℂ) 1, f z ≠ 0) → hardyNorm 2 f = 1 →
    ∀ α : ℝ, 1 < α → deriv (uFun f) α ≤ 0            -- Defs.lean
/-- An affirmative answer to Question 1 implies Conjecture 1. -/
theorem conjecture1_of_question1 (h : Question1) : Conjecture1   -- UFunction.lean
```
Proof: `f ≢ 0`, `ρ` from `exists_seq_radius`, `g` from `exists_zeroFree_majorant`, normalized. `U_g` is antitone on `(1,∞)` (`hasDerivAt_uFun`, `antitoneOn_of_deriv_nonpos`) with limit 1 at `1⁺` (`tendsto_uFun_one`), so `U_g(α) ≤ 1`, `‖f(ρ·)‖_A ≤ ‖g‖_A ≤ ‖g‖_H = ‖f(ρ·)‖_H ≤ ‖f‖_H`; then `bergmanNorm_le_of_dilate` and `conjecture1At_iff` (`p = 2`).
"Without zeros" is a larger class than "outer", so `Question1` asks for more than the paper, and the implication is slightly weaker than the one of the paper. The proof uses only functions `g` that are analytic and without zeros on the closed disc (these are outer), so the hypothesis can be restricted to them if the exact strength is wanted. The choice must be stated in the docstring.

**2. (major, unused hypothesis) `measure_superlevel_add_one_le`: `hmax` is not used.** The written proof needs only `F(0) = |f(0)|² > l`, continuity and `F → 0` at the boundary. Numerical check with `f = (1+z)/√2` (`|f(0)|² = 0.5`, `max F = 0.84`), `l = 0.49, 0.3, 0.1, 0.01, 0.001`: both sides agree within the error of quadrature (the sets are star-shaped here). `GUIDE_impl` tells the implementer to stop on an unused hypothesis. Fix: delete `hmax`; say in the docstring that the paper assumes it "without loss of generality".

**3. (major, unused hypotheses) `tendsto_lintegral_rayMax`: `hmax` and `hf0` are not used.** If `f = 0` on the disc then `rayMax = sSup ∅ = 0` for `l > 0` and the limit is `0 = ‖f‖²`. If `f ≢ 0`, the proof takes a point `r₀e(t)` with `f ≠ 0` and never the point 0. The blueprint uses `l < |f(0)|²` only for measurability, and this is not needed: for each `l > 0` and `f ∈ H²`, `F → 0` uniformly at the boundary, so `{(r,t) : F = l, r ≥ s}` is compact, its projection `{t : r*(t) ≥ s}` is closed, and `rayMax = l/(1-r*²)` where the level set is nonempty, `0` elsewhere; so `rayMax f l` is upper semicontinuous. Example `f = z`: `rayMax` is the larger root of `s(1-s) = l`, limit 1. Fix: delete both hypotheses, replace the sentence on measurability by this argument.
In `exists_max_at_zero`, `hf0` is also superfluous (minor): for `f = 0` on the disc take `g = f`.

**4. (minor, superfluous hypothesis) `h0` in `differentiableOn_uFun_complex`, `hasDerivAt_uFun`, `exists_forall_deriv_uFun_neg`.** All three hold for functions with zeros: `0^γ = 0` for `re γ > 1`, the zero set is null (or `f = 0`), and in the derivative the integrand is `0 · log(1/0) = 0`. Checked numerically for `f = z` and `f = c(z²+z+0.3)` (zeros in the disc): difference quotient and formula agree to `1e-5`. Fix: delete `h0`, or keep it and say in the docstring that it is the hypothesis of the paper. `h0` is needed by the argument for `uFun_add_le`, `uFun_add_one_le`, `exists_deriv_uFun_nonpos` (powers of `f`); keep it there.

**5. (minor, docstring) `uFun f 1 = 0` in Lean** (checked: `by simp [uFun]`), while (11) and the convention `A_1 = H` give `U_f(1) = ‖f‖² = 1`. No statement uses the value at 1, and `tendsto_uFun_one`, `exists_deriv_uFun_nonpos` are formulated so that they are right. The docstring of `uFun` in `Defs.lean` must say it ("for `α > 1`; the value at `α = 1` is `0`, not `‖f‖²`"); now only the blueprint does. The case `α = β = 1` of the paper's `U_f(α+β) ≤ U_f(α)U_f(β)`, `U_f(2) ≤ 1`, is `theorem1` for `k = 2`: mention it in the docstring of `uFun_add_one_le`.

**6. (minor, proof unfinished) `exists_max_at_zero`, `‖g‖₂ = ‖f‖₂`.** The blueprint lists three routes and says "choose". The route by `isLeast_harmonic_majorant_zero` does not work as it stands: the lemma is about the value at 0, but `u∘φ_a · (1-|a|²)/|1-āz|²` is not harmonic (the weight equals the Poisson kernel only on the circle). A complete short proof: let `T h = (h∘φ_a)·√(1-|a|²)/(1-āz)`. On the circle `|φ_a| = 1` and the square of the weight is the Poisson kernel at `a`, so `⟨T zᵐ, T zⁿ⟩ = P[φ_a^{m-n}](a) = φ_a(a)^{m-n} = δ_{mn}` for `m ≥ n`. So `‖Tq‖ = ‖q‖` for polynomials. For `f ∈ H²`, `q_n → f` in `H²`, `Tq_n → Tf` locally uniformly, so `‖Tf‖ ≤ ‖f‖`. And `T(Tf) = f` exactly, because `(1-āφ_a(z))(1-āz) = 1-|a|²` (no unimodular constant), so equality.

**7. (minor, blueprint) Maximal function: use the uncentred one.** The Marcinkiewicz theorem needs `AEMeasurable (T v)`. For the centred function Tau Ceti has this only on finite-dimensional normed spaces with a Haar measure (`measurable_maximalFunction`), not on the circle. For the uncentred function everything is there for (pseudo)metric spaces: `measurable_uncenteredMaximalFunction`, `uncenteredMaximalFunction_add_le`, `uncenteredMaximalFunction_le_eLpNormEssSup`, `mul_meas_lt_uncenteredMaximalFunction_le`, and `maximalFunction_le_uncenteredMaximalFunction` to combine with the kernel lemma. Also: the profile must be antitone on `[0,∞)`, and the Poisson kernel as a function of `‖t‖` decreases only on `[0,1/2]`; take `ρ(s) = P(min s (1/2))`. `AddCircle.volume_closedBall` is for `volume`, equal to `haarAddCircle` by `volume_eq_smul_haarAddCircle`.

**8. (minor, blueprint) `lintegral_radial_max_lt_top`, `ae_tendsto_radialLimit`.** `exists_riesz_factorization` needs `f ≢ 0`; treat `f = 0` apart. `exists_norm_eq_rpow` gives only `|H| = |g|^{1/m}`, not `H^m = g`; then `g/H^m` is analytic of modulus 1, so `g = c H^m`, which is enough.

**9. (minor, interfaces)** Three facts are used in several declarations and in two modules, but have no public statement: `F → 0` at the boundary (Main: `exists_max_at_zero`, (14), the limit; UFunction: `exists_forall_deriv_uFun_neg`), measurability of `superlevel f l`, and polar coordinates for `mobiusMeasure` and a nonnegative Borel function (`lintegral_bergmanMeasure_eq` is only for `|f|^p`; (14) and the lower bound in `tendsto_uFun_one` need it for sets). Fix: public lemmas in `Bergman/Basic` (polar coordinates) and at the top of `WeakType/Main` (the other two).

**10. (minor, blueprint)** `theorem6`: the constant `M` comes from `lemma4` with `interpConst_le`, not from `theorem5` (which is about coefficients and `p < 1`). `differentiableOn_uFun_complex`: `TauCeti.differentiableOn_integral_mul_cpow` (`ParametricIntegralHolomorphy`, compiled) is exactly the statement, with `F = 1`, `α = 1`, `a = |f|²(1-|z|²)`, replaced by 1 where this is not positive (outside the disc, and on the null set of zeros).

**11. (minor, completeness)** p. 9: "if the integral increases with `1/λ`, then (16) would follow" is an immediate consequence of `tendsto_lintegral_rayMax`; add it (two lines) or put it in the list "Not formalized".

**12. Errata missing in `NOTEBOOK.md`.** (a) p. 9, end of the proof of Theorem 6: "The estimate in (13) can therefore be improved" should be (15). (b) p. 8, Conjecture 2 has no range for `λ`; for `λ > 1` the right-hand side is negative, so `0 < λ ≤ 1` is needed (`Conjecture2` has `0 < l < 1`, right). (c) p. 9, Question 2 does not repeat the hypothesis that `|f|²(1-|z|²)` has its maximum at 0; `Question2` has it, right. The errata 1, 2, 3 and 8 of the notebook are confirmed (3 recomputed by hand).

## Checked and correct
* **`rayMax`.** For `f ∈ H²`, `0 < l < |f(0)|²` the set is nonempty and compact, so the `sSup` is the maximum of (14), `l/(1-r*²)`. It is upper semicontinuous in `t` for every `l > 0` (finding 3), so the lower integral is the integral, and `Question2` is not weakened by non-measurability. Where the set is empty the value 0 does no harm. In (14) measurability of `rayMax` is not needed.
* **`Question2`.** Homogeneous in `f`, no normalization needed. `|f(0)|²` is right: with maximum at 0 the level set is empty for `λ > |f(0)|²`. Constants (the normalized kernels): `rayMax = |c|²`, equality. Not refuted: 766 random polynomials of degree 1–8 moved by a Möbius map to have the maximum at 0, 30 values of `λ` each, and an optimization over functions with `max F < 0.9`: largest ratio `1.00003`, the error of the grid. For `f = 1+εh`, `h(0) = 0`, the second-order term is `M(s)+(1-s)M'(s) ≤ M(1)`, `s = 1-λ`, `M(s) = ∑|h_n|²sⁿ` convex; so it is also right near the constants. The same tests without the maximum at 0 gave no counterexample either.
* **`Conjecture2`.** `f = 0`: empty set. Kernels: equality `1/l-1`. The use of `toReal` is safe because of `MemHardy`.
* `bergmanNorm_rpow_eq_superlevel`: constants and range `(0,1)` right. `measure_superlevel_add_one_le`: also true at `l = |f(0)|²`, the strict inequality is only that of the paper. `theorem6`: the argument in two ranges (`l < 1/e`, `l ≥ 1/e`) is complete. `exists_hardyBergman`, `exists_coeffNorm_le`: one constant for all `α`, `p`, right. `conjecture1_of_conjecture2`, `conjecture2_of_question2`: right.
* `tendsto_uFun_one`: true for every normalized `f ∈ H²`, zeros allowed; `U(1.02) = 0.996` for `(1+z)/√2`, `0.980` for `z`. `exists_deriv_uFun_nonpos` at `α = 1`: `a ∈ (1,2)`, so the junk value at 1 does not enter; the mean value theorem for the extension by 1 with `U(2) ≤ 1` is right.
* Derivative statements for unbounded `f`: `F ≤ ‖f‖²` is bounded and `F^a` is integrable for every `a > 1`, so the domination by `F^a+F^b`, `1 < a < α < b`, is enough. Formula checked numerically.
* `uFun_kernel`, `norm_sq_mul_lt` (with `f = 0` excluded by `c = 0`, `w = z̄`), `exists_forall_deriv_uFun_neg` (`deriv` is not junk for `a > 1`; choose `A ≥ 1`): right.
* `radialLimit`, `eLpNorm_radialLimit`, `aestronglyMeasurable_radialLimit`: right for all `0 < p < ∞`.
* **Tau Ceti.** `RadialKernel`, `Doubling`, `UncenteredMaximalFunction`, `Marcinkiewicz/InfiniteEndpoint`, `ParametricIntegralHolomorphy`, `Hardy/HarmonicMajorant` and `AnalysisToolkit.Disc.Area` exist with `.olean`. `scratch/rv3_maximal.lean` compiles: `IsDoubling haarAddCircle 2` on `UnitAddCircle`, the strong `L²` bound for the uncentred maximal function, and an instance of the kernel lemma.
