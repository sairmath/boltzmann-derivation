module

public import Boltzmann.Main.Proposition61ReductionToClassRates
public import Boltzmann.Main.Section14ExactTClassRateCore
public import Boltzmann.Main.Section14TErrorPositiveClassRateHolds

/-!
# The covered Proposition 6.1 from the Section 14.3 cores

Locked arXiv:2408.07818v3: Section 14 (the proof of Proposition 6.1, printed
pp. 169--179), Section 9.2 (the proof of Proposition 6.2) and the proof of
Theorem 1 (p. 62).

The three per-class rate heads of the covered Proposition 6.1 reduce to three
analytic statements of Section 14.3:
* `Section14ExactTClassRateCore`: (14.28) for every exact `T` representative
  with NoTwo and `rho > 0` (it gives the sub-leading head, and the error classes
  with a positive-`rho` source through the deletion comparison);
* `CoveredTreeTailRate`: the `rho = 0` tree tail;
* `Section14RhoOneClassRateCore`: (14.28) for the single-root `rho = 1`
  molecules (the error classes with a `rho = 0` source).

## What is proved

* `namedActualCoveredThroughProducerRestrictedGamma_of_cores`: the restricted
  covered Proposition 6.1 producer (the same representative `q`, the strict
  layer induction through `L`) from the three statements.
* `theoremOneClassicalExplicitRateStatement_of_coresAndProposition63`: Theorem 1
  from the three statements and a context-form Proposition 6.3 producer.

## Nonclaims

None of the three statements and no Proposition 6.3 producer is proved here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Boltzmann.Main.BlueprintActualCoveredTheoremOneRestrictedPositive
open Boltzmann.Main.BlueprintActualCoveredThroughProducerRestrictedGamma

/-- **The covered Proposition 6.1 producer from the Section 14.3 cores.** -/
theorem namedActualCoveredThroughProducerRestrictedGamma_of_cores (d Gamma : ℕ) (hd : 2 ≤ d)
    (positiveGamma : 1 ≤ Gamma) (T beta A B0 : ℝ) (nonnegativeT : 0 ≤ T) (positiveBeta : 0 < beta)
    (exactTCore : Section14ExactTClassRateCore d Gamma hd T beta A B0)
    (treeTail : CoveredTreeTailRate d Gamma hd T beta A B0)
    (rhoOneCore : Section14RhoOneClassRateCore d Gamma hd T beta A B0) :
    NamedActualCoveredThroughProducerRestrictedGamma d Gamma hd T beta A B0 :=
  namedActualCoveredThroughProducerRestrictedGamma_of_contextualPieceRates d Gamma hd T beta A B0
    nonnegativeT positiveBeta
    (coveredP61ContextualPieceRates_of_threeClassRates d Gamma hd T beta A B0
      (coveredSubleadingClassRate_of_exactTCore positiveGamma exactTCore) treeTail
      (coveredErrorClassRate_of_cores positiveGamma rhoOneCore exactTCore))

/-- **Theorem 1 from the Section 14.3 cores and a context-form Proposition 6.3
producer.** -/
theorem theoremOneClassicalExplicitRateStatement_of_coresAndProposition63
    (d Gamma : ℕ) (hd : 2 ≤ d) (positiveGamma : 1 ≤ Gamma)
    (exactTCore : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      Section14ExactTClassRateCore d Gamma hd T beta A B0)
    (treeTail : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      CoveredTreeTailRate d Gamma hd T beta A B0)
    (rhoOneCore : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      Section14RhoOneClassRateCore d Gamma hd T beta A B0)
    (proposition63 : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      CoveredP63ContextualProducer d Gamma hd T beta A B0) :
    TheoremOneClassicalExplicitRateStatement d :=
  theoremOneClassicalExplicitRateStatement_of_classRatesAndProposition63 d Gamma hd positiveGamma
    (fun T beta A B0 nonnegativeT positiveBeta nonnegativeA nonnegativeB0 =>
      coveredSubleadingClassRate_of_exactTCore positiveGamma
        (exactTCore T beta A B0 nonnegativeT positiveBeta nonnegativeA nonnegativeB0))
    treeTail
    (fun T beta A B0 nonnegativeT positiveBeta nonnegativeA nonnegativeB0 =>
      coveredErrorClassRate_of_cores positiveGamma
        (rhoOneCore T beta A B0 nonnegativeT positiveBeta nonnegativeA nonnegativeB0)
        (exactTCore T beta A B0 nonnegativeT positiveBeta nonnegativeA nonnegativeB0))
    proposition63

end Boltzmann.Main
