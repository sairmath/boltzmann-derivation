module

public import Boltzmann.Main.BlueprintActualCoveredTheoremOneRestrictedPositive
public import Boltzmann.Main.Proposition61PieceRatesOfClassRates
public import Boltzmann.Main.Proposition72NaturalTCountingHolds

/-!
# Theorem 1 from the three per-class rates of Section 14.3 and Proposition 6.3

Locked arXiv:2408.07818v3: Section 14 (the proof of Proposition 6.1, printed pp. 169–179:
the leading terms (14.27), the sub-leading terms (14.28)–(14.30)), Proposition 7.2 (p. 63),
Section 9.2 (the proof of Proposition 6.2) and the proof of Theorem 1 (p. 62).

The contextual piece-rates of the covered Proposition 6.1 follow from the three per-class rate
heads and the two class counts (`coveredP61ContextualPieceRates_of_classRates`); the counts are
proved (`coveredSubleadingClassCount_holds`, `coveredErrorClassCount_holds`). With the closed
Section 9.2 rate and the restricted positive scaled assembly, Theorem 1 therefore follows from
the three per-class rates and a context-form Proposition 6.3 producer.

## What is proved

* `coveredP61ContextualPieceRates_of_threeClassRates`: the contextual piece-rates from the
  three per-class rate heads.
* `theoremOneClassicalExplicitRateStatement_of_classRatesAndProposition63`: Theorem 1 from the
  three per-class rate heads (for every `T, β, A, B₀`) and the context-form Proposition 6.3
  producer.

## Nonclaims

None of the three per-class rate heads (`CoveredSubleadingClassRate`, `CoveredTreeTailRate`,
`CoveredErrorClassRate`) and no Proposition 6.3 producer is proved here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Boltzmann.Main.BlueprintActualCoveredTheoremOneRestrictedPositive

/-- **The contextual piece-rates of the covered Proposition 6.1 from the three per-class
rates**, the two class counts being proved. -/
theorem coveredP61ContextualPieceRates_of_threeClassRates (d Gamma : ℕ) (hd : 2 ≤ d)
    (T beta A B0 : ℝ)
    (subleading : CoveredSubleadingClassRate d Gamma hd T beta A B0)
    (treeTail : CoveredTreeTailRate d Gamma hd T beta A B0)
    (error : CoveredErrorClassRate d Gamma hd T beta A B0) :
    CoveredP61ContextualPieceRates d Gamma hd T beta A B0 :=
  coveredP61ContextualPieceRates_of_classRates d Gamma hd T beta A B0 subleading treeTail error
    (coveredSubleadingClassCount_holds d Gamma) (coveredErrorClassCount_holds d Gamma)

/-- **Theorem 1 from the three per-class rates of Section 14.3 and a context-form Proposition
6.3 producer.** -/
theorem theoremOneClassicalExplicitRateStatement_of_classRatesAndProposition63
    (d Gamma : ℕ) (hd : 2 ≤ d) (positiveGamma : 1 ≤ Gamma)
    (subleading : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      CoveredSubleadingClassRate d Gamma hd T beta A B0)
    (treeTail : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      CoveredTreeTailRate d Gamma hd T beta A B0)
    (error : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      CoveredErrorClassRate d Gamma hd T beta A B0)
    (proposition63 : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      CoveredP63ContextualProducer d Gamma hd T beta A B0) :
    TheoremOneClassicalExplicitRateStatement d :=
  theoremOneClassicalExplicitRateStatement_of_contextualPieceRatesAndProposition63 d Gamma hd
    positiveGamma
    (fun T beta A B0 nonnegativeT positiveBeta nonnegativeA nonnegativeB0 =>
      coveredP61ContextualPieceRates_of_threeClassRates d Gamma hd T beta A B0
        (subleading T beta A B0 nonnegativeT positiveBeta nonnegativeA nonnegativeB0)
        (treeTail T beta A B0 nonnegativeT positiveBeta nonnegativeA nonnegativeB0)
        (error T beta A B0 nonnegativeT positiveBeta nonnegativeA nonnegativeB0))
    proposition63

end Boltzmann.Main
