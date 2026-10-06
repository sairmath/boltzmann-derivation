module

public import Boltzmann.Estimates.Section92ActualLinkLedgerTransfersB
public import Boltzmann.Estimates.Section92ActualNinePointTwoDeficitBridge

/-!
# Section 9.2 reduced to the terminal payment of the matched empty ends

Locked arXiv:2408.07818v3: the fold (9.74)–(9.80), the local bounds (9.78)–(9.79), the per-leaf
(9.81) and the paragraph after it (printed pp. 88–90), Proposition 9.2(3) (p. 77), Definition
9.4(3f) (p. 84) and the count (9.54) (pp. 84–85).

Every input of the Section 9.2 assembly with deficits is now produced except one per-leaf
analytic statement: `MatchedEmptyTerminalB` (`Section92ActualLinkLedgerTransfersB`), the terminal
integration of the matched empty ends, each paid with its matched initial link with the partner
held fixed (Proposition 9.2(3)), i.e. the empty-end coordinates integrated first inside the
terminal lift. The node transfers are derived, the `{44}` inputs come from the run, the (9.54)
counts are proved (`Section92Eq954InputsB`), and the deficit of the canonical unpaid empty ends
is absorbed at the final scalar payment.

## What is proved

* `uniformActualCandidateLeafSumProducerBoundedDeficit_of_matchedEmptyB`: the bounded
  per-candidate leaf-sum producer with deficits from the named inputs of the ledger route
  (`LedgerRouteNamedInputsB`, whose only per-leaf field is `MatchedEmptyTerminalB`).
* `theoremOneClassicalExplicitRateStatement_of_matchedEmptyB`: Theorem 1 from the same named
  inputs and the two named producers outside Section 9.2 (the covered Through producer of
  Proposition 6.1 and Proposition 6.3).

## Nonclaims

`MatchedEmptyTerminalB` is not proved here, so neither the Section 9.2 rate nor Theorem 1 is
produced. As stated it is likely false: it quantifies over every weight `H ≤ 1` (a weight that
confines an empty end near its link partner shrinks the inventory constant but not the integral)
and over every choice of anchors (an anchor may be an empty end). The live route takes the
ledger weight and the incoming witness choices only, on Outputs whose cells ignore the
atom-free empty ends and whose deletions splice no empty end
(`Section92ActualMatchedEmptyTerminalStatementB`, `Section92ActualLinkLedgerWitnessB`).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualNinePointTwoMatchedEmptyReduction

open Boltzmann.Main.BlueprintActualCoveredTheoremOneFromNamedProducers
open Section92ActualNinePointTwoDeficitAssembly Section92ActualNinePointTwoDeficitBridge
open Section92ActualLinkLedgerTransfersB Section92Eq954InputsB

/-- **The per-candidate leaf-sum producer of Section 9.2 from the terminal payment of the
matched empty ends**: the named inputs of the ledger route give the deficit ledger input
(`ledgerDeficitWeightedNodeTerminalTransfersInput_of_matchedEmptyB`), which with the proved
(9.54) counts gives the bounded producer with deficits. -/
theorem uniformActualCandidateLeafSumProducerBoundedDeficit_of_matchedEmptyB (d Gamma : ℕ)
    (hd : 2 ≤ d) (inputs : LedgerRouteNamedInputsB d Gamma hd) :
    UniformActualCandidateLeafSumProducerBoundedDeficit d Gamma hd :=
  uniformActualCandidateLeafSumProducerBoundedDeficit_of_inputs d Gamma hd
    (ninePointTwoPerLeafInputsBoundedDeficit_of_ledgerDeficitTransfers
      (ledgerDeficitWeightedNodeTerminalTransfersInput_of_matchedEmptyB d Gamma hd inputs)
      (eq954RegularInput_exists d) (eq954ErrorInputOn_exists d))

/-- **Theorem 1 from the terminal payment of the matched empty ends** and the two named
producers outside Section 9.2. -/
theorem theoremOneClassicalExplicitRateStatement_of_matchedEmptyB (d Gamma : ℕ) (hd : 2 ≤ d)
    (positiveGamma : 1 ≤ Gamma) (inputs : LedgerRouteNamedInputsB d Gamma hd)
    (coveredThrough : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      NamedActualCoveredThroughProducer d hd T beta A B0)
    (proposition63 : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      NamedProposition63Producer d hd beta B0) :
    Boltzmann.Main.TheoremOneClassicalExplicitRateStatement d :=
  theoremOneClassicalExplicitRateStatement_of_candidateLeafSumBoundedDeficitProducers d Gamma hd
    positiveGamma (uniformActualCandidateLeafSumProducerBoundedDeficit_of_matchedEmptyB d Gamma hd
      inputs) coveredThrough proposition63

end Boltzmann.Estimates.Section92ActualNinePointTwoMatchedEmptyReduction
