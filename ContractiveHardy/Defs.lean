/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Statement-level definitions

O. F. Brevig, J. Ortega-Cerdà, K. Seip, J. Zhao, *Contractive inequalities for Hardy spaces*,
Funct. Approx. Comment. Math. **59** (2018), 41–56 (MR3858278).

## Conventions

* The unit disc is `ball (0 : ℂ) 1`. The unit circle with the measure `dθ / 2π` is
  `UnitAddCircle = ℝ / ℤ` with its normalized Haar measure; the point `t` is `e^{2πit}`, which is
  `AddCircle.toCircle t`.
* Exponents `p`, `q`, `r` of norms are in `ℝ≥0∞`; the norms are in `ℝ≥0∞`, and they are `∞` when the
  function is not in the space.
* Analytic functions are functions `ℂ → ℂ` that are differentiable in the unit disc.
-/

open MeasureTheory Metric Set Filter Topology AddCircle
open scoped ENNReal NNReal Real

@[expose] public noncomputable section

namespace ContractiveHardy

/-! ### Hardy and Bergman spaces -/

/-- The norm (a quasi-norm if `p < 1`) of the Hardy space `H^p` of the unit disc: the supremum over
`0 < r < 1` of the `L^p` norms, for `dθ / 2π`, on the circles of radius `r`. -/
def hardyNorm (p : ℝ≥0∞) (f : ℂ → ℂ) : ℝ≥0∞ :=
  ⨆ r ∈ Ioo (0 : ℝ) 1, eLpNorm (fun t : UnitAddCircle ↦ f (r * toCircle t)) p haarAddCircle

/-- `f` belongs to the Hardy space `H^p` of the unit disc. -/
structure MemHardy (p : ℝ≥0∞) (f : ℂ → ℂ) : Prop where
  /-- `f` is analytic in the disc. -/
  differentiableOn : DifferentiableOn ℂ f (ball 0 1)
  /-- The norm is finite. -/
  hardyNorm_lt_top : hardyNorm p f < ∞

/-- The Möbius invariant measure `dμ(z) = (1 - |z|²)⁻² dx dy / π` of the unit disc. -/
def mobiusMeasure : Measure ℂ :=
  (volume.restrict (ball (0 : ℂ) 1)).withDensity
    fun z ↦ ENNReal.ofReal (1 / (1 - ‖z‖ ^ 2) ^ 2 / π)

/-- The measure `(α - 1) (1 - |z|²)^α dμ(z)` of the Bergman space `A^p_α`, `α > 1`. -/
def bergmanMeasure (α : ℝ) : Measure ℂ :=
  mobiusMeasure.withDensity fun z ↦ ENNReal.ofReal ((α - 1) * (1 - ‖z‖ ^ 2) ^ α)

/-- The norm (4) of the Bergman space `A^p_α`, with the convention `A^p_1 = H^p` of the paper. -/
def bergmanNorm (p : ℝ≥0∞) (α : ℝ) (f : ℂ → ℂ) : ℝ≥0∞ :=
  if α = 1 then hardyNorm p f else eLpNorm f p (bergmanMeasure α)

/-- `f` belongs to the Bergman space `A^p_α` of the unit disc, `α ≥ 1`. -/
structure MemBergman (p : ℝ≥0∞) (α : ℝ) (f : ℂ → ℂ) : Prop where
  /-- `f` is analytic in the disc. -/
  differentiableOn : DifferentiableOn ℂ f (ball 0 1)
  /-- The norm is finite. -/
  bergmanNorm_lt_top : bergmanNorm p α f < ∞

/-! ### Coefficients -/

/-- The coefficient `a_n` of `f(z) = ∑ a_n z^n`. -/
def taylorCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ := iteratedDeriv n f 0 / n.factorial

/-- The coefficient (2) of the binomial series: `c_α(n) = binom(n + α - 1, n)`. -/
def binomCoeff (α : ℝ) (n : ℕ) : ℝ := Ring.choose (n + α - 1) n

/-- `(∑ |a_n|² / c_α(n))^{1/2}`, the left-hand side of (3) for `α = 2 / p`. -/
def coeffNorm (α : ℝ) (f : ℂ → ℂ) : ℝ≥0∞ :=
  (∑' n, ENNReal.ofReal (‖taylorCoeff f n‖ ^ 2 / binomCoeff α n)) ^ (1 / 2 : ℝ)

/-- The norm `‖f‖_{D_β} = (∑ |a_n|² c_β(n))^{1/2}` of (17). -/
def dirichletNorm (β : ℝ) (f : ℂ → ℂ) : ℝ≥0∞ :=
  (∑' n, ENNReal.ofReal (‖taylorCoeff f n‖ ^ 2 * binomCoeff β n)) ^ (1 / 2 : ℝ)

/-- The inequality (6) with constant `C`: `‖f‖_{A^{pα}_α} ≤ C^{2/p} ‖f‖_{H^p}` for `f ∈ H^p`. -/
def HardyBergman (p α : ℝ) (C : ℝ≥0) : Prop :=
  ∀ f : ℂ → ℂ, MemHardy (ENNReal.ofReal p) f →
    bergmanNorm (ENNReal.ofReal (p * α)) α f ≤ (C : ℝ≥0∞) ^ (2 / p) * hardyNorm (ENNReal.ofReal p) f

/-- The constant of Lemma 4: `(α - 1) / (([α] - 1)^{1 - {α}} [α]^{α})`, `[α]` and `{α}` the integer
and fractional parts of `α`. -/
def interpConst (α : ℝ) : ℝ :=
  (α - 1) / (((⌊α⌋ : ℝ) - 1) ^ (1 - Int.fract α) * (⌊α⌋ : ℝ) ^ Int.fract α)

/-! ### Superlevel sets and the function `U_f` -/

/-- The set `E_f(l) = {z ∈ 𝔻 : |f(z)|² (1 - |z|²) > l}`. -/
def superlevel (f : ℂ → ℂ) (l : ℝ) : Set ℂ :=
  {z ∈ ball (0 : ℂ) 1 | l < ‖f z‖ ^ 2 * (1 - ‖z‖ ^ 2)}

/-- The function (11): `U_f(α) = ∫ |f|^{2α} (α - 1) (1 - |z|²)^α dμ`.
This is for `α > 1`: in Lean `uFun f 1 = 0`, while `U_f(1) = ‖f‖²` in the paper. -/
def uFun (f : ℂ → ℂ) (α : ℝ) : ℝ :=
  ∫ z, ‖f z‖ ^ (2 * α) * ((α - 1) * (1 - ‖z‖ ^ 2) ^ α) ∂mobiusMeasure

/-- The largest value of `|f(re^{iθ})|²` over the points of the ray of angle `θ` where
`|f(re^{iθ})|² (1 - r²) = l`; the integrand of (14) and (16). -/
def rayMax (f : ℂ → ℂ) (l : ℝ) (t : UnitAddCircle) : ℝ :=
  sSup {x : ℝ | ∃ r ∈ Ico (0 : ℝ) 1, ‖f (r * toCircle t)‖ ^ 2 * (1 - r ^ 2) = l ∧
    x = ‖f (r * toCircle t)‖ ^ 2}

/-! ### The Riesz projection -/

/-- The Riesz projection `P f(z) = ∑_{n ≥ 0} f̂(n) z^n` of a function on the circle, as an analytic
function in the disc. -/
def rieszProj (f : UnitAddCircle → ℂ) (z : ℂ) : ℂ := ∑' n : ℕ, AddCircle.fourierCoeff f n * z ^ n

/-- `P` is a contraction from `L^r(𝕋)` to `H^q`. -/
def RieszContractive (r q : ℝ≥0∞) : Prop :=
  ∀ f : UnitAddCircle → ℂ, MemLp f r haarAddCircle →
    hardyNorm q (rieszProj f) ≤ eLpNorm f r haarAddCircle

/-- The radial limit of a function of the disc at the point `t` of the circle (a junk value if the
limit does not exist). -/
def radialLimit (g : ℂ → ℂ) (t : UnitAddCircle) : ℂ :=
  limUnder (𝓝[<] (1 : ℝ)) fun r ↦ g (r * toCircle t)

/-- The norm of `f(z) = ∑ a_n z^n` in the dual space `(H^p)^*`, for the pairing of `L²(𝕋)`: the norm
of the functional `∑ b_n z^n ↦ ∑ b_n conj a_n` on the polynomials with the norm of `H^p`. -/
def hardyDualNorm (p : ℝ≥0∞) (f : ℂ → ℂ) : ℝ≥0∞ :=
  ⨆ (h : Polynomial ℂ) (_ : hardyNorm p (fun z ↦ h.eval z) ≤ 1),
    ‖∑ n ∈ h.support, h.coeff n * starRingEnd ℂ (taylorCoeff f n)‖ₑ

/-! ### The conjectures of the paper -/

/-- Conjecture 1 for the exponent `p`: the inequality (3). -/
def Conjecture1At (p : ℝ) : Prop :=
  ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) →
    coeffNorm (2 / p) f ≤ hardyNorm (ENNReal.ofReal p) f

/-- Conjecture 1: the inequality (3) holds for every `0 < p ≤ 2`. -/
def Conjecture1 : Prop := ∀ p : ℝ, 0 < p → p ≤ 2 → Conjecture1At p

/-- `f` is an outer function: `f(0) ≠ 0` and `log |f(0)| = ∫ log |f*|`, `f*` the radial limits. -/
def IsOuter (f : ℂ → ℂ) : Prop :=
  f 0 ≠ 0 ∧ Integrable (fun t ↦ Real.log ‖radialLimit f t‖) haarAddCircle ∧
    Real.log ‖f 0‖ = ∫ t, Real.log ‖radialLimit f t‖ ∂haarAddCircle

/-- **Question 1** (an affirmative answer): `U_f' ≤ 0` on `(1, ∞)` for the outer functions `f` with
`‖f‖_{H²} = 1`. -/
def Question1 : Prop :=
  ∀ f : ℂ → ℂ, MemHardy 2 f → IsOuter f → hardyNorm 2 f = 1 →
    ∀ α : ℝ, 1 < α → deriv (uFun f) α ≤ 0

/-- Conjecture 2: the sharp weak type inequality for the Möbius invariant measure. -/
def Conjecture2 : Prop :=
  ∀ f : ℂ → ℂ, MemHardy 2 f → ∀ l : ℝ, 0 < l → l < 1 →
    mobiusMeasure (superlevel f (l * (hardyNorm 2 f).toReal ^ 2)) ≤ ENNReal.ofReal (1 / l - 1)

/-- Conjecture 3 for the exponent `q`: the inequality (18). -/
def Conjecture3At (q : ℝ) : Prop :=
  ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) →
    hardyNorm (ENNReal.ofReal q) f ≤ dirichletNorm (q / 2) f

/-- Conjecture 3: the inequality (18) holds for every `2 ≤ q < ∞`. -/
def Conjecture3 : Prop := ∀ q : ℝ, 2 ≤ q → Conjecture3At q

/-- Conjecture 4 for the exponent `r`, `1 < r ≤ ∞`: the Riesz projection is a contraction from
`L^r(𝕋)` to `H^q`, `q = 4 (1 - 1 / r)`. -/
def Conjecture4At (r : ℝ≥0∞) : Prop := RieszContractive r (4 * (1 - r⁻¹))

/-- The inequality (19) for one function `f` on the circle, with the radial limits of `P f`. If
`log |P f|` is not integrable, or if `P f` is `0` on a set of positive measure, then the left-hand
side of (19) is `0` and there is nothing to prove. -/
def LogInequality (f : UnitAddCircle → ℂ) : Prop :=
  (∀ᵐ t ∂haarAddCircle, radialLimit (rieszProj f) t ≠ 0) →
    Integrable (fun t ↦ Real.log ‖radialLimit (rieszProj f) t‖) haarAddCircle →
      Real.exp (∫ t, Real.log ‖radialLimit (rieszProj f) t‖ ∂haarAddCircle)
        ≤ ∫ t, ‖f t‖ ∂haarAddCircle

/-- Question 2 (with `|f(0)|²` where the paper has `|f(0)|`): the inequality (16) for the functions
`f ∈ H²` such that `|f(z)|² (1 - |z|²)` attains its maximum at `0`. -/
def Question2 : Prop :=
  ∀ f : ℂ → ℂ, MemHardy 2 f → (∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ^ 2 * (1 - ‖z‖ ^ 2) ≤ ‖f 0‖ ^ 2) →
    ∀ l : ℝ, 0 < l → l < ‖f 0‖ ^ 2 →
      ∫⁻ t, ENNReal.ofReal (rayMax f l t) ∂haarAddCircle ≤ hardyNorm 2 f ^ 2

end ContractiveHardy
