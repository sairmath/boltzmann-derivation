module

public import Boltzmann.Kinetic.BolNorm
public import Boltzmann.Kinetic.MildSolution

/-!
# The standing bound of equation (1.29)

Section 1.5 replaces the two hypotheses of Theorem 1 by a single bound that the
rest of the paper uses: for a constant `B` depending only on
`(d, t_fin, beta, A, B_0)`,

```text
‖f(t)‖_{Bol beta} + ‖grad_x f(t)‖_{Bol beta} ≤ B < ∞,    for all t in [0, t_fin].
```

The source derives this from (1.16) and (1.17) by Proposition A.1, which is an
appendix estimate on the propagation of the `Bol` norm along the Boltzmann
equation.  That proposition is stated with an unspecified implied constant and
its proof is a Duhamel-plus-dyadic-decomposition argument several pages long; it
is not formalized here and is not assumed as an axiom either.  The standing
bound is therefore a *named hypothesis*, to be discharged by whoever supplies
Proposition A.1, and everything downstream that needs it must take it as an
argument.

What this file does prove is the one structural fact that makes the source's
bookkeeping legible.  The initial datum is bounded in `Bol_{2 beta}` by (1.17)
while the standing bound is stated in `Bol_{beta}`, and Proposition A.1 runs
with a decreasing weight `beta(t)` starting at `beta(0) ≥ beta`.  Losing weight
this way is harmless in exactly one direction: the `Bol` norm is monotone in the
weight parameter, so a bound at the larger weight implies one at the smaller.
That monotonicity is proved below, and it is what lets a `Bol_{2 beta}` bound be
read as a `Bol_{beta}` bound.

The gradient summand is a parameter, for the same reason as in the concrete
Theorem-1 model: a density here has extended-nonnegative values, so the library
cannot form its spatial gradient.  Dropping the summand would make the
hypothesis weaker and hence every conditional statement using it stronger than
the source's, which is the direction that must never happen silently.  So the
summand is supplied by the caller instead of omitted.
-/

@[expose] public section

namespace Boltzmann.Kinetic

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- The Maxwellian weight is monotone in the weight parameter, since the
exponent is multiplied by a nonnegative squared norm. -/
theorem maxwellianWeight_mono_beta {beta beta' : ℝ} (h : beta ≤ beta')
    (z : Boltzmann.PhasePoint d) :
    maxwellianWeight beta z ≤ maxwellianWeight beta' z := by
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

/-- The weighted integrand of (1.15) is monotone in the weight parameter. -/
theorem bolIntegrand_mono_beta {beta beta' : ℝ} (h : beta ≤ beta')
    (f : Boltzmann.PhasePoint d → ℝ≥0∞) (z : Boltzmann.PhasePoint d) :
    bolIntegrand beta f z ≤ bolIntegrand beta' f z := by
  unfold bolIntegrand
  exact mul_le_mul' (maxwellianWeight_mono_beta h z) le_rfl

/-- The local supremum of (1.15) is monotone in the weight parameter. -/
theorem bolLocalSup_mono_beta {beta beta' : ℝ} (h : beta ≤ beta')
    (f : Boltzmann.PhasePoint d → ℝ≥0∞) (k : Fin d → ℤ) :
    bolLocalSup beta f k ≤ bolLocalSup beta' f k :=
  iSup_mono fun z ↦ bolIntegrand_mono_beta h f z.1

/-- **The `Bol` norm is monotone in the weight parameter.**

This is the step behind the source's passage from a `Bol_{2 beta}` bound on the
initial datum to a `Bol_{beta}` standing bound.  It goes in one direction only:
a bound at the larger weight gives one at the smaller, never the reverse. -/
theorem bolNorm_mono_beta {beta beta' : ℝ} (h : beta ≤ beta')
    (f : Boltzmann.PhasePoint d → ℝ≥0∞) :
    bolNorm beta f ≤ bolNorm beta' f :=
  ENNReal.tsum_le_tsum fun k ↦ bolLocalSup_mono_beta h f k

/-- A finite bound descends to smaller weights. -/
theorem BolNormBounded.mono_beta {beta beta' bound : ℝ}
    {f : Boltzmann.PhasePoint d → ℝ≥0∞} (hf : BolNormBounded beta' f bound)
    (h : beta ≤ beta') : BolNormBounded beta f bound :=
  le_trans (bolNorm_mono_beta h f) hf

/-- The standing bound of equation (1.29), as a named hypothesis.

`gradientBound` stands for the `‖grad_x f(t)‖_{Bol beta}` summand, which the
library cannot form for an extended-nonnegative density; it is supplied by the
caller rather than dropped, so that the hypothesis is not silently weakened.

This is not derived from anything.  The source obtains it from (1.16) and (1.17)
through Proposition A.1, which is not formalized here. -/
def StandingBolBound (beta B T : ℝ) (f : TimeDependentDensity d)
    (gradientBound : ℝ → ℝ → ℝ → TimeDependentDensity d → Prop) : Prop :=
  (∀ t ∈ Set.Icc (0 : ℝ) T, BolNormBounded beta (f t) B) ∧
    gradientBound beta B T f

/-- The density half of the standing bound. -/
theorem StandingBolBound.density {beta B T : ℝ} {f : TimeDependentDensity d}
    {gradientBound : ℝ → ℝ → ℝ → TimeDependentDensity d → Prop}
    (h : StandingBolBound beta B T f gradientBound) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, BolNormBounded beta (f t) B := h.1

/-- The density half of the standing bound descends to smaller weights.

Only the density half is claimed.  The gradient summand is an opaque parameter,
so nothing here says how it behaves under a change of weight; a caller who needs
the full bound at the smaller weight has to supply that half separately. -/
theorem StandingBolBound.density_mono_beta {beta beta' B T : ℝ}
    {f : TimeDependentDensity d}
    {gradientBound : ℝ → ℝ → ℝ → TimeDependentDensity d → Prop}
    (h : StandingBolBound beta' B T f gradientBound) (hbeta : beta ≤ beta') :
    ∀ t ∈ Set.Icc (0 : ℝ) T, BolNormBounded beta (f t) B :=
  fun t ht ↦ (h.density t ht).mono_beta hbeta

/-- At a single time the standing bound gives a finite `Bol` norm. -/
theorem StandingBolBound.bolNorm_ne_top {beta B T : ℝ}
    {f : TimeDependentDensity d}
    {gradientBound : ℝ → ℝ → ℝ → TimeDependentDensity d → Prop}
    (h : StandingBolBound beta B T f gradientBound) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) : bolNorm beta (f t) ≠ ⊤ :=
  bolNorm_ne_top_of_bounded (h.density t ht)

end

end Boltzmann.Kinetic
