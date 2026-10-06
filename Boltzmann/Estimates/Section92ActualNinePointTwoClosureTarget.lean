module

public import Boltzmann.Estimates.Section92ActualNinePointTwoClosureSymmetrized
public import Boltzmann.Estimates.Section92ActualNinePointTwoNoOBornAssemblyRate
public import Boltzmann.Estimates.Section92Eq954InputsB

/-!
# Section 9.2 and Theorem 1 from the terminal theorem of the matched empty ends

Locked arXiv:2408.07818v3: Proposition 9.2(3) (p. 77), the fold (9.74)–(9.80)
with the local bounds (9.78)–(9.79), the per-leaf (9.81) and the paragraph after
it, Part 6 (printed pp. 88–90), the (9.54) counts (pp. 85–86), Proposition 9.7
(pp. 84–85) and the proof of Proposition 6.2 assuming Proposition 9.7.

The whole Section 9.2 chain on the Outputs without O-born empty ends is now
assembled from one statement, the terminal theorem `MatchedEmptyTerminalWTargetB`
(`Section92ActualMatchedEmptyTerminalStatementB`):

* the terminal theorem gives the deficit ledger input at incoming-witness choices
  on the Outputs admissible for the cell symmetrization
  (`Section92ActualLinkLedgerWitnessB.ledgerDeficitWitnessTransfersInputWS_of_target`);
* that input gives the sector input `CappedLeafSumDeficitInputNB`
  (`Section92ActualNinePointTwoClosureSymmetrized`);
* with the proved (9.54) counts (`Section92Eq954InputsB`) these are the named
  inputs `NinePointTwoPerLeafInputsBoundedDeficitNB`, hence the bounded
  per-candidate leaf-sum producer `UniformActualCandidateLeafSumProducerBoundedDeficitNB`
  (`Section92ActualNinePointTwoNoOBornAssembly`), and with the twin Proposition 9.7
  export and the two named producers outside Section 9.2, Theorem 1
  (`Section92ActualNinePointTwoNoOBornAssemblyRate`).

## What is proved

* `ninePointTwoPerLeafInputsBoundedDeficitNB_of_target`,
  `uniformActualCandidateLeafSumProducerBoundedDeficitNB_of_target`: the NB named
  inputs and the NB leaf-sum producer from `MatchedEmptyTerminalWTargetB`.
* `uniformActualImageCandidateRateProducerScaledPositive_of_target`: the published
  head `UniformActualImageCandidateRateProducerScaledPositive` from it.
* `theoremOneClassicalExplicitRateStatement_of_target`: Theorem 1 from it and the
  two named producers outside Section 9.2 (the covered Through producer of
  Proposition 6.1 and the Proposition 6.3 producer).

## Nonclaims

`MatchedEmptyTerminalWTargetB` is a hypothesis here; neither of the two named
producers outside Section 9.2 is proved here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualNinePointTwoClosure

open Section92ActualNinePointTwoNoOBornAssembly Section92ActualLinkLedgerWitnessB
open Section92ActualMatchedEmptyTerminalStatementB Section92Eq954InputsB
open Boltzmann.Main.BlueprintActualCoveredTheoremOneFromNamedProducers

/-- **The NB named inputs of Section 9.2 from the terminal theorem**: the sector
input through the cell symmetrization and the proved (9.54) counts. -/
theorem ninePointTwoPerLeafInputsBoundedDeficitNB_of_target (d Gamma : ℕ) (hd : 2 ≤ d)
    (target : MatchedEmptyTerminalWTargetB d hd) :
    NinePointTwoPerLeafInputsBoundedDeficitNB d Gamma hd :=
  ⟨cappedLeafSumDeficitInputNB_of_ledgerDeficitWitnessTransfersWS d Gamma hd
      (ledgerDeficitWitnessTransfersInputWS_of_target d Gamma hd target),
    eq954RegularInput_exists d, eq954ErrorInputOn_exists d⟩

/-- **The bounded per-candidate leaf-sum producer with deficits on the Outputs
without O-born empty ends, from the terminal theorem.** -/
theorem uniformActualCandidateLeafSumProducerBoundedDeficitNB_of_target (d Gamma : ℕ)
    (hd : 2 ≤ d) (target : MatchedEmptyTerminalWTargetB d hd) :
    UniformActualCandidateLeafSumProducerBoundedDeficitNB d Gamma hd :=
  uniformActualCandidateLeafSumProducerBoundedDeficitNB_of_inputs d Gamma hd
    (ninePointTwoPerLeafInputsBoundedDeficitNB_of_target d Gamma hd target)

/-- **The scaled rooted per-candidate rates at the positive root sets (the
published head) from the terminal theorem.** -/
theorem uniformActualImageCandidateRateProducerScaledPositive_of_target (d Gamma : ℕ)
    (hd : 2 ≤ d) (target : MatchedEmptyTerminalWTargetB d hd) :
    Section92ActualCandidateLeafSum.UniformActualImageCandidateRateProducerScaledPositive d Gamma
      hd :=
  uniformActualImageCandidateRateProducerScaledPositive_of_leafSumBoundedDeficitNB d Gamma hd
    (uniformActualCandidateLeafSumProducerBoundedDeficitNB_of_target d Gamma hd target)

/-- **Theorem 1 from the terminal theorem of the matched empty ends** and the two
named producers outside Section 9.2 (the covered Through producer of
Proposition 6.1 and the Proposition 6.3 producer). -/
theorem theoremOneClassicalExplicitRateStatement_of_target (d Gamma : ℕ) (hd : 2 ≤ d)
    (positiveGamma : 1 ≤ Gamma) (target : MatchedEmptyTerminalWTargetB d hd)
    (coveredThrough : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      NamedActualCoveredThroughProducer d hd T beta A B0)
    (proposition63 : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      NamedProposition63Producer d hd beta B0) :
    Boltzmann.Main.TheoremOneClassicalExplicitRateStatement d :=
  theoremOneClassicalExplicitRateStatement_of_candidateLeafSumBoundedDeficitProducersNB d Gamma hd
    positiveGamma (uniformActualCandidateLeafSumProducerBoundedDeficitNB_of_target d Gamma hd target)
    coveredThrough proposition63

end Boltzmann.Estimates.Section92ActualNinePointTwoClosure
