module

public import Boltzmann.Molecule.Definition93OrientedRecoveredInheritedBoundary
public import Boltzmann.Molecule.Definition73SharedBondStateUpdate

/-!
# The supplied original G boundary survives the actual G update

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79, the literal original boundary in (9.22) and (9.26).

At any actual G raw update, the independently inherited original G.top1
coordinate is exactly the second phase of the supplied ordered top pair.
This holds for every actual free state, every G seed and every signed time.
It derives the original-boundary readback needed to apply support of the
SAME original Q to an actual contact witness; no reader-image, contact,
source-law, new-copy agreement or AE premise is used. The statement does
not identify original mixed-fixed measures or a physical indicator.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OrientedRecoveredUpdatedBoundary

open OrientedRecoveredInheritedBoundary GeneralCutRawStateRecovery
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors

noncomputable section

/-- Original G.top1 reads the actual supplied top phase after the literal
G update, independently of the seed and all other output coordinates. -/
theorem recoverOriginalCutPair_fixed_top_one_update
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom)
    (exhaustive : ∀ original : data.incidence.Atom, original = F ∨ original = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (originalFixed : (presentations G).topEdgeAtSlot 1 ∈ data.incidence.fixedEndEdges)
    (atom : (generalCutOutputData data wellFormed {F} false).incidence.Atom)
    (freeState : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wellFormed {F} true).incidence)
    (seed : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wellFormed {F} false).incidence)
    (output : (PhasePoint d × PhasePoint d) × ℝ) :
    let wholePresentations := generalCutOriginalBranchPresentationFamily
      wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
    let presentation := generalCutOutputBranchPresentationFamily
      data wellFormed {F} false wholePresentations atom
    (recoverOriginalCutPair data wellFormed {F} d
      (freeState, presentation.updateAllEdgePhaseTimeState seed output)).1
        ((presentations G).topEdgeAtSlot 1) = output.1.2 := by
  let wholePresentations := generalCutOriginalBranchPresentationFamily
    wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
  let presentation := generalCutOutputBranchPresentationFamily
    data wellFormed {F} false wholePresentations atom
  have readback := recoverOriginalCutPair_fixed_top_one data wellFormed F G exhaustive
    presentations originalFixed atom
    (freeState, presentation.updateAllEdgePhaseTimeState seed output)
  have pairReadback := presentation.updateAllEdgePhaseTimeState_outgoingPhasePair
    (generalCutOutputData_wellFormed data wellFormed {F} false).linePathWellFormed
    seed output
  exact readback.trans (congrArg Prod.snd pairReadback)

end

end Boltzmann.Molecule.OrientedRecoveredUpdatedBoundary
