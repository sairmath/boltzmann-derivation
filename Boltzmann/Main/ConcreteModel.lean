import Boltzmann.Main.StatementCandidate
import Boltzmann.Kinetic.PaperSolution
import Boltzmann.Statistical.CorrelationError

/-!
# A concrete instance of the Theorem-1 representation model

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

The Maxwellian bound (1.16) is an `L^∞` bound.  What is written here is the
pointwise bound at every phase point and every time in the interval, which is
strictly stronger.  A stronger hypothesis makes the conditional statement
weaker, so this is the safe direction, but it is not faithful and is flagged as
such: replacing it by an essential-supremum bound is a later refinement.

Nothing here asserts `MainConditionalStatement`.  It remains a `Prop`-valued
definition with no theorem claiming it holds, and this file adds no connection
between the Theorem-1 statement and Proposition 5.12, which is still open.
-/

namespace Boltzmann.Main

open Boltzmann.Kinetic Boltzmann.Statistical
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- The pointwise Maxwellian bound standing in for equation (1.16).

The source bounds the `L^∞` norm; this bounds the same quantity at every phase
point and every time of the interval, which is strictly stronger and therefore
yields a weaker conditional statement. -/
def maxwellianSupBound (beta A : ℝ) (f : TimeDependentDensity d) (T : ℝ) :
    Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z : Boltzmann.PhasePoint d,
    maxwellianWeight (2 * beta) z * f t z ≤ ENNReal.ofReal A

/-- The concrete Theorem-1 model.

`gradientBound` stands for the `‖∇ₓ f₀‖` summand of equation (1.17), which the
library cannot yet express; it is supplied by the caller rather than dropped. -/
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
  maxwellianBound beta A f T := maxwellianSupBound beta A f T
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
