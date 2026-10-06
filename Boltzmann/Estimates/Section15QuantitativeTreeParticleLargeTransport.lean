module

public import Boltzmann.Estimates.Section15QuantitativeTreeParticleLargeStatement
public import Boltzmann.Estimates.Section15QuantitativeTreeTransportProducer

/-!
# Section 15 tree, file 12: the core transport

Locked source: arXiv:2408.07818v3, printed page 178, proof of Proposition
6.3, with the analog (15.2) of (9.51) and the leaf count
`C^{|M|} |log ε|^{C* ρ}` of Proposition 9.7.

The relayered word of tree file 11 is reused unchanged: GAIN's output on the
carrier `C = M°^{+j}` is read on `M°` with the same splitting tree, cut trees,
cells, legality, classification, once-only payment and counters.  Only the
ledger is sharpened:
* GAIN's regular (9.51) on `C` with `|H′| = s(C) = s(M°) + j` gives, on every
  leaf, `(υ/2)·#good + (d−1)(s(M°) − #bad) ≥ C13₉₇⁻¹ρ(C) − (d−1)j`;
* `ρ(C) ≥ ρ' + κ` (the composite), `j ≤ 2` and `C13₉₇ ≤ C13` give at least
  `C13⁻¹(ρ' + κ) − 2(d−1)`.
The leaf count is that of tree file 11.  No branch of (3.7) and no class
qualification is read.

Nonclaims: GAIN's Proposition 9.7 for the relaxed caps is a premise of the
target (`ArtificialRootTransportCore`), not a result here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeTreeParticleLarge

open Classical Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.HardSphere.Proposition97Qualified
open Boltzmann.Estimates.Section15QuantitativeCount
open Boltzmann.Estimates.Section15QuantitativeTreeRemoval
open Boltzmann.Estimates.Section15QuantitativeTreeArtificialRoot
open Boltzmann.Estimates.Section15QuantitativeTree
open Boltzmann.Estimates.Section15QuantitativeTreeTransport

noncomputable section

/-- GAIN's regular (9.51) on the carrier gives the sharpened lower bound on
the relayered ledger, once `ρ' + κ ≤ ρ(C)`. -/
theorem ledger_lower_core {d : ℕ} {gainConstants constants : Constants}
    (cThirteen : gainConstants.cThirteen ≤ constants.cThirteen) (dimension : 2 ≤ d)
    (rhoPrime kappa rhoC sourceRoots chosen good bad : ℕ) (rhoLe : rhoPrime + kappa ≤ rhoC)
    (chosenLe : chosen ≤ 2)
    (gain : gainConstants.cThirteen⁻¹ * (rhoC : ℝ) - 0 ≤
      RawIncidence.upsilon d / 2 * (good : ℝ) +
        ((d : ℝ) - 1) * (((sourceRoots + chosen : ℕ) : ℝ) - (bad : ℝ))) :
    constants.cThirteen⁻¹ * ((rhoPrime : ℝ) + (kappa : ℝ)) - 2 * ((d : ℝ) - 1) ≤
      RawIncidence.upsilon d / 2 * (good : ℝ) + ((d : ℝ) - 1) * ((sourceRoots : ℝ) - (bad : ℝ)) := by
  have lower := ledger_lower cThirteen dimension (rhoPrime + kappa) rhoC sourceRoots chosen good bad
    rhoLe chosenLe gain
  push_cast at lower
  exact lower

/-- Target: the core transport producer. -/
theorem artificialRootTransportCoreProducer : ArtificialRootTransportCoreProducer := by
  intro d Gamma L gainConstants constants epsilonZero relations parameters _compatible _sameL
    sameGamma epsilonSmall source selection lowerLe upperLe input aligned outputs
  let roots : ExplicitRoots (carrier source selection) := ⟨_, rfl⟩
  obtain ⟨out⟩ := outputs roots (carrierInput input) (carrierInput_aligned input aligned)
  have chosenTop := selection.chosenTopLines (removal source)
  have logLarge : 1 ≤ |Real.log parameters.epsilon| :=
    one_le_abs_log parameters.epsilon_positive (epsilonSmall.le.trans relations.epsilonZero_le)
  have lowerRho := removal_truncationLowerRho source
  have kappa := removal_truncationTopKappa source
  refine ⟨{ word := relayeredWord out.word
            legal := fun leaf => relayered_legal out.word out.legal leaf
            leafCount := ?_
            classified := fun leaf => relayered_classified input out.word leaf (out.classified leaf)
            paidOnce := fun leaf => relayered_paidOnce out.word leaf (out.paidOnce leaf)
            estimate := ?_ }⟩
  · -- the page-178 leaf count, as in tree file 11
    unfold LeafCountBound
    rw [relayered_card_leaf, lowerRho, kappa]
    have growth : (carrier source selection).definition71Rho ≤
        2 * truncationLowerRho source + truncationTopKappa source + 2 + 2 * Gamma := by
      rw [← sameGamma]
      exact upperLe
    exact leafCount_le relations logLarge _ _ _ _ growth out.leafCount
  · -- the sharpened lower bound on every leaf
    intro leaf
    have rootsCard : roots.labels.card =
        Proposition97Blueprint.rootCard (removal source) + selection.lines.card := by
      rw [← q97_qualified_rootCard_eq roots]
      exact artificial_rootCard chosenTop
    have gain : gainConstants.cThirteen⁻¹ * ((carrier source selection).definition71Rho : ℝ) - 0 ≤
        RawIncidence.upsilon d / 2 * (goodCount (carrierInput input) out.word leaf : ℝ) +
          ((d : ℝ) - 1) * (((Proposition97Blueprint.rootCard (removal source) +
            selection.lines.card : ℕ) : ℝ) - (badCount out.word leaf : ℝ)) := by
      rw [← rootsCard]
      exact out.estimate leaf
    unfold ledger
    rw [relayered_goodCount, relayered_badCount]
    have rhoLe : truncationLowerRho (removal source) + truncationTopKappa (removal source) ≤
        (carrier source selection).definition71Rho := by
      rw [lowerRho, kappa]
      exact lowerLe
    have chosenLe : selection.lines.card ≤ 2 := by
      rw [selection.card_eq]
      omega
    exact ledger_lower_core relations.cThirteen_le input.dimension _ _ _ _ _ _ _ rhoLe chosenLe gain

end

end Boltzmann.Estimates.Section15QuantitativeTreeParticleLarge
