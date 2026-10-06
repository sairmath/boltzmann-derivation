module

public import Boltzmann.Main.Proposition61ThroughOfPieceBound
public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRatePiece

/-!
# The covered Proposition 6.1 holds

Locked arXiv:2408.07818v3: Section 14 (the proof of Proposition 6.1, printed
pp. 169--179), Section 9.2 (the proof of Proposition 6.2) and the proof of
Theorem 1 (p. 62).

The Section 14.3 per-piece bound `Section14PieceBoundStatement` is proved for
every `d ≥ 2`, `Gamma` and `beta > 0` (`section14PieceBound_of_spine`). With
the reductions of `Proposition61ThroughOfPieceBound` (the proved `rho = 0` tree
tail, both cores from the gain core, the gain core from the per-piece bound,
the proved class counts and sums) this proves the restricted covered
Proposition 6.1 producer: for every datum the same classical representative
`q` carries the solution properties, the standing Bol bound and the strict
layer induction `ActualCoveredProposition61Through` through the last layer,
for every parameter set of the `Gamma`-indexed family with `epsilon` below a
threshold fixed after the layer count and the horizon `L tau ≤ T`.

## What is proved

* `namedActualCoveredThroughProducerRestrictedGamma_holds`: the restricted
  covered Proposition 6.1 producer, for every `d ≥ 2`, `Gamma ≥ 1`, `T ≥ 0`,
  `beta > 0` and `A`, `B0`.
* `theoremOneClassicalExplicitRateStatement_of_contextualProposition63`:
  Theorem 1 from a context-form Proposition 6.3 producer alone.

## Nonclaims

No Proposition 6.3 producer is proved here, so Theorem 1 is not claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Boltzmann.Main.BlueprintActualCoveredTheoremOneRestrictedPositive
open Boltzmann.Main.BlueprintActualCoveredThroughProducerRestrictedGamma
open Boltzmann.Estimates.Section14ChoiceTwoClassBolRate

/-- **The covered Proposition 6.1 holds** (restricted, `Gamma`-indexed form). -/
theorem namedActualCoveredThroughProducerRestrictedGamma_holds (d Gamma : ℕ) (hd : 2 ≤ d)
    (positiveGamma : 1 ≤ Gamma) (T beta A B0 : ℝ) (nonnegativeT : 0 ≤ T) (positiveBeta : 0 < beta) :
    NamedActualCoveredThroughProducerRestrictedGamma d Gamma hd T beta A B0 :=
  namedActualCoveredThroughProducerRestrictedGamma_of_pieceBound d Gamma hd positiveGamma T beta A B0
    nonnegativeT positiveBeta (section14PieceBound_of_spine d Gamma hd T beta positiveBeta)

/-- **Theorem 1 from a context-form Proposition 6.3 producer.** The covered
Proposition 6.1 and the Section 9.2 rate are proved. -/
theorem theoremOneClassicalExplicitRateStatement_of_contextualProposition63 (d Gamma : ℕ)
    (hd : 2 ≤ d) (positiveGamma : 1 ≤ Gamma)
    (proposition63 : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      CoveredP63ContextualProducer d Gamma hd T beta A B0) :
    TheoremOneClassicalExplicitRateStatement d :=
  theoremOneClassicalExplicitRateStatement_of_pieceBoundAndProposition63 d Gamma hd positiveGamma
    (fun T beta _ positiveBeta => section14PieceBound_of_spine d Gamma hd T beta positiveBeta)
    proposition63

end Boltzmann.Main
