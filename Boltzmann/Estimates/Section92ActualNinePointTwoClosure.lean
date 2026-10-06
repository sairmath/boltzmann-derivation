module

public import Boltzmann.Estimates.Section92ActualNinePointTwoClosureTarget
public import Boltzmann.Estimates.Section92ActualMatchedEmptyTerminalProof2B

/-!
# The closure of Section 9.2

Locked arXiv:2408.07818v3: Section 9.2 (Proposition 9.2(3), p. 77; the counts
(9.54), pp. 85–86; the payment (9.67)–(9.71), the fold (9.72)–(9.80) with the
local bounds (9.78)–(9.79), the per-leaf (9.81), the paragraph after it and
Part 6, pp. 88–90), Proposition 9.7 (pp. 84–85), the proof of Proposition 6.2
assuming Proposition 9.7, and Theorem 1.

The terminal theorem of the matched empty ends at incoming-witness choices
`MatchedEmptyTerminalWTargetB` is proved
(`Section92ActualMatchedEmptyTerminalProof2B.matchedEmptyTerminalWTarget`). With
the assembly `Section92ActualNinePointTwoClosureTarget` (the restricted deficit
ledger input, the cell symmetrization, the proved (9.54) counts and the twin
Proposition 9.7 export) the per-candidate leaf-sum producer of Section 9.2 and
the published scaled rate head hold outright, and Theorem 1 follows from the two
named producers outside Section 9.2.

## What is proved

* `ninePointTwoPerLeafInputsBoundedDeficitNB_holds`: the named inputs
  `NinePointTwoPerLeafInputsBoundedDeficitNB d Γ hd` (the sector input
  `CappedLeafSumDeficitInputNB` and the (9.54) counts), for every `d ≥ 2` and `Γ`.
* `uniformActualCandidateLeafSumProducerBoundedDeficitNB_holds`: the bounded
  per-candidate leaf-sum producer with deficits on the Outputs without O-born
  empty ends, `UniformActualCandidateLeafSumProducerBoundedDeficitNB d Γ hd`.
* `uniformActualImageCandidateRateProducerScaledPositive_holds`: the published
  head `UniformActualImageCandidateRateProducerScaledPositive d Γ hd`.
* `theoremOneClassicalExplicitRateStatement_of_coveredThroughAndProposition63`:
  `TheoremOneClassicalExplicitRateStatement d` from `1 ≤ Γ`, the covered Through
  producer (Proposition 6.1) and the Proposition 6.3 producer only.

## Nonclaims

The covered Through producer of Proposition 6.1 and the Proposition 6.3 producer
are not proved here; they remain the two hypotheses of Theorem 1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualNinePointTwoClosure

open Section92ActualNinePointTwoNoOBornAssembly
open Section92ActualMatchedEmptyTerminalProof2B
open Boltzmann.Main.BlueprintActualCoveredTheoremOneFromNamedProducers

/-- **The named inputs of the Section 9.2 per-leaf chain with deficits on the
Outputs without O-born empty ends hold.** -/
theorem ninePointTwoPerLeafInputsBoundedDeficitNB_holds (d Gamma : ℕ) (hd : 2 ≤ d) :
    NinePointTwoPerLeafInputsBoundedDeficitNB d Gamma hd :=
  ninePointTwoPerLeafInputsBoundedDeficitNB_of_target d Gamma hd
    (matchedEmptyTerminalWTarget d hd)

/-- **The closure of Section 9.2: the bounded per-candidate leaf-sum producer
with deficits on the Outputs without O-born empty ends holds.** -/
theorem uniformActualCandidateLeafSumProducerBoundedDeficitNB_holds (d Gamma : ℕ)
    (hd : 2 ≤ d) : UniformActualCandidateLeafSumProducerBoundedDeficitNB d Gamma hd :=
  uniformActualCandidateLeafSumProducerBoundedDeficitNB_of_target d Gamma hd
    (matchedEmptyTerminalWTarget d hd)

/-- **The scaled rooted per-candidate rates at the positive root sets (the
published head) hold.** -/
theorem uniformActualImageCandidateRateProducerScaledPositive_holds (d Gamma : ℕ)
    (hd : 2 ≤ d) :
    Section92ActualCandidateLeafSum.UniformActualImageCandidateRateProducerScaledPositive d Gamma
      hd :=
  uniformActualImageCandidateRateProducerScaledPositive_of_target d Gamma hd
    (matchedEmptyTerminalWTarget d hd)

/-- **Theorem 1 from the two named producers outside Section 9.2**: the covered
Through producer of Proposition 6.1 and the Proposition 6.3 producer. -/
theorem theoremOneClassicalExplicitRateStatement_of_coveredThroughAndProposition63
    (d Gamma : ℕ) (hd : 2 ≤ d) (positiveGamma : 1 ≤ Gamma)
    (coveredThrough : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      NamedActualCoveredThroughProducer d hd T beta A B0)
    (proposition63 : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      NamedProposition63Producer d hd beta B0) :
    Boltzmann.Main.TheoremOneClassicalExplicitRateStatement d :=
  theoremOneClassicalExplicitRateStatement_of_target d Gamma hd positiveGamma
    (matchedEmptyTerminalWTarget d hd) coveredThrough proposition63

end Boltzmann.Estimates.Section92ActualNinePointTwoClosure
