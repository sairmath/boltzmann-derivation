module

public import Boltzmann.Main.StatementCandidate
public import Boltzmann.Kinetic.PaperSolution
public import Boltzmann.Statistical.CorrelationError

/-!
# Legacy incomplete instance of the Theorem-1 representation model

AUDIT STATUS (2026-09-12): this compatibility model is NOT the concrete
statement of paper Theorem 1. The reviewed replacement for the explicitly
classical-along-characteristics route is
`Boltzmann.Main.TheoremOneClassicalConclusionAtRate`, in
`Boltzmann.Main.TheoremOneClassicalStatement`.

This old model leaves `W` arbitrary and unconnected to epsilon and the initial
datum, omits probability normalization, uses an unconstrained gradient-bound
parameter instead of the joint bound (1.17), and takes `toReal` of an error
without a finite-error guard. Its old solution predicate also imposes
conditions outside the stated interval. Existing declarations are preserved
only so conditional consumers can be migrated explicitly; no theorem about
this model is silently promoted to the corrected target. The historical
implementation notes below do not override this audit status.

`MainStatementModel` was written as an interface with three bare types and five
abstract fields.  The kinetic pieces now exist, so this file builds an instance
whose fields are the real objects wherever the library has them.

What became concrete.  The initial datum is a nonnegative phase density, the
solution is a time-dependent one, and the external input is the sector-density
evolution the correlation functions are built from.  The solution predicate is
the paper-facing one of Definition 1.4.  The error is the `L¹` distance of
equation (1.18) between the rescaled `s`-particle correlation function and the
product comparison density, and its nonnegativity is immediate since it is the
real value of an extended-nonnegative integral.

Two fields could not be instantiated faithfully, and both are handled in the
open rather than papered over.

The initial-data hypothesis (1.17) bounds `‖f₀‖` plus `‖∇ₓ f₀‖` in the
`Bol_{2β}` norm.  The library has the norm but no gradient of an
extended-nonnegative density, so the second summand cannot be written.
Instantiating with the first summand alone would *weaken the hypothesis* and so
*strengthen* the resulting statement past what the source claims, which is the
one direction that must never happen silently.  The gradient bound is therefore
a parameter of this construction, supplied by whoever builds the model, and the
instantiated field is the conjunction.

The Maxwellian bound (1.16) is an `L^∞` bound, and that is now what the model
uses.  The pointwise bound is kept alongside it, together with the implication
from pointwise to essential supremum, since the pointwise form is what a caller
usually has in hand.  An earlier version of this file instantiated the field
with the pointwise bound; that was strictly stronger than the source's
hypothesis and so made the conditional statement weaker than Theorem 1.  Using
the essential supremum restores the source's strength rather than exceeding
it.

Nothing here asserts `MainConditionalStatement`.  It remains a `Prop`-valued
definition with no theorem claiming it holds, and this file adds no connection
between the Theorem-1 statement and Proposition 5.12, which is still open.
-/

@[expose] public section

namespace Boltzmann.Main

open Boltzmann.Kinetic Boltzmann.Statistical MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- The pointwise Maxwellian bound.

This is strictly stronger than the source's `L^∞` bound, and is not what the
model uses; it is kept because it is the form a caller usually has in hand, and
because the implication to the essential-supremum bound is what connects the
two. -/
def maxwellianSupBound (beta A : ℝ) (f : TimeDependentDensity d) (T : ℝ) :
    Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z : Boltzmann.PhasePoint d,
    maxwellianWeight (2 * beta) z * f t z ≤ ENNReal.ofReal A

/-- The essential-supremum Maxwellian bound of equation (1.16).

This is the source's own hypothesis: the `L^∞` norm of `e^{2β|v|²} f(t)` is
bounded by `A` at every time of the interval. -/
def maxwellianEssSupBound (beta A : ℝ) (f : TimeDependentDensity d) (T : ℝ) :
    Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) T,
    essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight (2 * beta) z * f t z) volume ≤ ENNReal.ofReal A

/-- The pointwise bound implies the essential-supremum bound, which is the
direction that holds. -/
theorem maxwellianEssSupBound_of_sup {beta A : ℝ}
    {f : TimeDependentDensity d} {T : ℝ}
    (h : maxwellianSupBound beta A f T) : maxwellianEssSupBound beta A f T := by
  intro t ht
  exact essSup_le_of_ae_le _ (Filter.Eventually.of_forall (h t ht))

/-- The legacy incomplete Theorem-1 model, retained only for compatibility.

The arbitrary `gradientBound`, sector evolution and unguarded `toReal` field
are not a faithful instantiation of Theorem 1. Use the explicitly scoped
`TheoremOneClassicalConclusionAtRate` target for the repaired definition;
the new initial-regularity module expresses the actual joint gradient bound. -/
def concreteMainStatementModel
    (gradientBound : ℝ → ℝ → NonnegativePhaseDensity d → Prop) :
    MainStatementModel d where
  InitialDatum := NonnegativePhaseDensity d
  Solution := TimeDependentDensity d
  ExternalInput := SectorDensityEvolution d
  initialDataAssumptions beta B₀ f₀ :=
    BolNormBounded (2 * beta) f₀ B₀ ∧ gradientBound beta B₀ f₀
  paperBoltzmannSolution f₀ f interval :=
    ∃ T : ℝ, interval = Set.Icc (0 : ℝ) T ∧ PaperBoltzmannSolution T f₀ f
  maxwellianBound beta A f T := maxwellianEssSupBound beta A f T
  correlationError W epsilon s t f₀ f :=
    (correlationErrorL1 epsilon W s t.toNNReal (f t)).toReal
  correlationError_nonneg := by
    intro _ _ _ _ _ _
    exact ENNReal.toReal_nonneg

@[simp]
theorem concreteMainStatementModel_correlationError
    (gradientBound : ℝ → ℝ → NonnegativePhaseDensity d → Prop)
    (W : SectorDensityEvolution d) (epsilon : ℝ) (s : ℕ) (t : ℝ)
    (f₀ : NonnegativePhaseDensity d) (f : TimeDependentDensity d) :
    (concreteMainStatementModel gradientBound).correlationError W epsilon s t
        f₀ f =
      (correlationErrorL1 epsilon W s t.toNNReal (f t)).toReal := rfl

/-- The solution field of the concrete model is the paper-facing predicate on
the interval it is applied to. -/
theorem concreteMainStatementModel_paperBoltzmannSolution
    (gradientBound : ℝ → ℝ → NonnegativePhaseDensity d → Prop)
    (f₀ : NonnegativePhaseDensity d) (f : TimeDependentDensity d) (T : ℝ) :
    (concreteMainStatementModel gradientBound).paperBoltzmannSolution f₀ f
        (Set.Icc (0 : ℝ) T) ↔
      ∃ T' : ℝ, Set.Icc (0 : ℝ) T = Set.Icc (0 : ℝ) T' ∧
        PaperBoltzmannSolution T' f₀ f :=
  Iff.rfl

end

end Boltzmann.Main
