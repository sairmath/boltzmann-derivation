module

public import Boltzmann.Main.Proposition61ThroughOfCores
public import Boltzmann.Main.Section14ExactTClassRateCoreOfGainCore
public import Boltzmann.Main.Section14TErrorZeroClassRateCoreOfGainCore
public import Boltzmann.Main.Section14GeneralTreeTailRate
public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateAssembly

/-!
# The covered Proposition 6.1 from the Section 14.3 per-piece bound

Locked arXiv:2408.07818v3: Section 14 (the proof of Proposition 6.1, printed
pp. 169--179), Section 9.2 (the proof of Proposition 6.2) and the proof of
Theorem 1 (p. 62).

The three Section 14.3 statements of `Proposition61ThroughOfCores` are now
reduced to one:
* the `rho = 0` tree tail is proved (`coveredTreeTailRate_holds`);
* the per-representative core for `rho > 0`
  (`section14ExactTClassRateCore_of_gainCore`) and the single-root `rho = 1`
  core (`section14RhoOneClassRateCore_of_gainCore`) follow from the gain core
  `Section14GainCoreStatement`;
* the gain core follows from the per-piece bound
  `Section14PieceBoundStatement` (`section14GainCore_of_pieceBound`).

## What is proved

* `namedActualCoveredThroughProducerRestrictedGamma_of_gainCore` and
  `namedActualCoveredThroughProducerRestrictedGamma_of_pieceBound`: the
  restricted covered Proposition 6.1 producer from the gain core, respectively
  from the per-piece bound.
* `theoremOneClassicalExplicitRateStatement_of_pieceBoundAndProposition63`:
  Theorem 1 from the per-piece bound and a context-form Proposition 6.3
  producer.

## Nonclaims

`Section14PieceBoundStatement` and the Proposition 6.3 producer are not proved
here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Boltzmann.Main.BlueprintActualCoveredTheoremOneRestrictedPositive
open Boltzmann.Main.BlueprintActualCoveredThroughProducerRestrictedGamma
open Boltzmann.Estimates.Section14ChoiceTwoClassBolRate

/-- **The covered Proposition 6.1 producer from the Section 14.3 gain core.** -/
theorem namedActualCoveredThroughProducerRestrictedGamma_of_gainCore (d Gamma : ℕ) (hd : 2 ≤ d)
    (positiveGamma : 1 ≤ Gamma) (T beta A B0 : ℝ) (nonnegativeT : 0 ≤ T) (positiveBeta : 0 < beta)
    (core : Section14GainCoreStatement d Gamma T beta
      (theoremOneSpatialEssentialDensityCoefficient beta T A B0 d).toReal) :
    NamedActualCoveredThroughProducerRestrictedGamma d Gamma hd T beta A B0 :=
  namedActualCoveredThroughProducerRestrictedGamma_of_cores d Gamma hd positiveGamma T beta A B0
    nonnegativeT positiveBeta (section14ExactTClassRateCore_of_gainCore positiveBeta core)
    (coveredTreeTailRate_holds d Gamma hd T beta A B0 nonnegativeT positiveBeta)
    (section14RhoOneClassRateCore_of_gainCore positiveBeta core)

/-- **The covered Proposition 6.1 producer from the Section 14.3 per-piece
bound.** -/
theorem namedActualCoveredThroughProducerRestrictedGamma_of_pieceBound (d Gamma : ℕ) (hd : 2 ≤ d)
    (positiveGamma : 1 ≤ Gamma) (T beta A B0 : ℝ) (nonnegativeT : 0 ≤ T) (positiveBeta : 0 < beta)
    (piece : Section14PieceBoundStatement d Gamma T beta) :
    NamedActualCoveredThroughProducerRestrictedGamma d Gamma hd T beta A B0 :=
  namedActualCoveredThroughProducerRestrictedGamma_of_gainCore d Gamma hd positiveGamma T beta A B0
    nonnegativeT positiveBeta
    (section14GainCore_of_pieceBound (by omega) positiveBeta ENNReal.toReal_nonneg piece)

/-- **Theorem 1 from the Section 14.3 per-piece bound and a context-form
Proposition 6.3 producer.** -/
theorem theoremOneClassicalExplicitRateStatement_of_pieceBoundAndProposition63
    (d Gamma : ℕ) (hd : 2 ≤ d) (positiveGamma : 1 ≤ Gamma)
    (piece : ∀ (T beta : ℝ), 0 ≤ T → 0 < beta → Section14PieceBoundStatement d Gamma T beta)
    (proposition63 : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      CoveredP63ContextualProducer d Gamma hd T beta A B0) :
    TheoremOneClassicalExplicitRateStatement d :=
  theoremOneClassicalExplicitRateStatement_of_coresAndProposition63 d Gamma hd positiveGamma
    (fun T beta A B0 nonnegativeT positiveBeta _ _ =>
      section14ExactTClassRateCore_of_gainCore positiveBeta
        (section14GainCore_of_pieceBound (by omega) positiveBeta ENNReal.toReal_nonneg
          (piece T beta nonnegativeT positiveBeta)))
    (coveredTreeTailRate_holds_all d Gamma hd)
    (fun T beta A B0 nonnegativeT positiveBeta _ _ =>
      section14RhoOneClassRateCore_of_gainCore positiveBeta
        (section14GainCore_of_pieceBound (by omega) positiveBeta ENNReal.toReal_nonneg
          (piece T beta nonnegativeT positiveBeta)))
    proposition63

end Boltzmann.Main
