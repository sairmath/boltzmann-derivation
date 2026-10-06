module

public import Boltzmann.Molecule.Definition814TerminalFixedLineEmbedding
public import Boltzmann.Molecule.Definition812GeneralCutOutputFactors

/-!
# Pointwise original-state readback for actual all-C cuts

All original bonds in one ov-segment are the same literal edge when every
atom is C. Thus the original affected-bond diagonal holds at EVERY raw
phase assignment, not merely under an ambient or singular measure.
The existing phase prescription consequently preserves both ordered
phase pairs in either actual output at every original raw state.

For the terminal fixed output, every bottom reads its literal inherited
original bottom. These are coordinate identities needed to compare the
existing inverse history charts. No source identity, contact, positivity,
fixed-end status, or fullness is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AllCCutRawReadback

open Classical
open RawIncidence.OvSegment
open GeneralCutInheritedEnds GeneralCutPhaseReader GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open AllCSegmentSingleton TerminalFixedLineEmbedding

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- For all-C molecules the actual affected-bond condition is pointwise
automatic; no null set is restricted to a contact fiber. -/
theorem originalAffectedBondDiagonal_of_allC
    (hpath : M.LinePathWellFormed) (selection : Finset M.Atom)
    (allC : ∀ atom : M.Atom, M.atomKind atom = .C)
    (phases : Definition73AllEdgePhaseConfiguration d M) :
    OriginalAffectedBondDiagonal hpath selection d phases := by
  intro edgeClass first second
  let segment := AffectedSegmentPorts.canonicalOriginalSegment hpath edgeClass.val
  have firstMember : first.val.val ∈ segment.edges :=
    (mem_bondsInSegment segment first.val).mp first.property
  have secondMember : second.val.val ∈ segment.edges :=
    (mem_bondsInSegment segment second.val).mp second.property
  rw [segment_edges_singleton allC segment, List.mem_singleton] at firstMember secondMember
  exact congrArg phases (firstMember.trans secondMember.symm)

variable (data : MoleculeData) (wellFormed : data.WellFormed)

/-- Both ordered phase pairs of either actual output equal the original
ones at the actual decoded atom, for EVERY original raw assignment. -/
theorem allC_output_phasePairs
    (selection : Finset data.incidence.Atom) (side : Bool)
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (atom : (generalCutOutputData data wellFormed selection side).incidence.Atom) :
    let output := generalCutOutputState data wellFormed selection side
      (generalCutOriginalState wellFormed.linePathWellFormed wellFormed.parentAcyclic selection state)
    let outputPresentations := generalCutOutputBranchPresentationFamily data wellFormed selection side
      (generalCutOriginalBranchPresentationFamily wellFormed.linePathWellFormed
        wellFormed.parentAcyclic selection presentations)
    let originalAtom := (generalCutOutputAtomEquiv data wellFormed selection side atom).val
    (outputPresentations atom).incomingPhasePair output.1 =
        (presentations originalAtom).incomingPhasePair state.1 ∧
      (outputPresentations atom).outgoingPhasePair output.1 =
        (presentations originalAtom).outgoingPhasePair state.1 := by
  have outputPairs := generalCutOutput_phasePairs data wellFormed selection side
    (generalCutOriginalBranchPresentationFamily wellFormed.linePathWellFormed
      wellFormed.parentAcyclic selection presentations)
    (generalCutOriginalState wellFormed.linePathWellFormed wellFormed.parentAcyclic selection state) atom
  have originalPairs := generalCutOriginalBranchPresentation_phasePairs
    wellFormed.linePathWellFormed wellFormed.parentAcyclic selection
    (presentations (generalCutOutputAtomEquiv data wellFormed selection side atom).val) state.1
    (originalAffectedBondDiagonal_of_allC wellFormed.linePathWellFormed selection allC state.1)
  exact ⟨outputPairs.1.trans originalPairs.1, outputPairs.2.trans originalPairs.2⟩

variable (schedule : data.incidence.Definition73AtomLinearization)
  (last : Fin data.incidence.atomCount)

local notation "selection" => ({schedule.atomAt last} : Finset data.incidence.Atom)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData data wellFormed selection false)

/-- Bottom readback of the actual fixed raw output, with the original
owner supplied by the PROVED embedding. Empty carriers are allowed. -/
theorem terminalFixed_output_bottom
    (hlast : last.val + 1 = data.incidence.atomCount)
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (line : (Fixed).Line) :
    (generalCutOutputState data wellFormed selection false
        (generalCutOriginalState wellFormed.linePathWellFormed wellFormed.parentAcyclic
          selection state)).1
        ((generalCutOutputData_wellFormed data wellFormed selection false).lineEndWellFormed.bottomEndOf line).val =
      state.1 (wellFormed.lineEndWellFormed.bottomEndOf
        (terminalFixedLineEmbedding data wellFormed schedule last hlast allC line)).val := by
  let restriction := generalCutOutputRealization data wellFormed selection false
  let bottom := (generalCutOutputData_wellFormed data wellFormed selection false).lineEndWellFormed.bottomEndOf line
  have edgeDecode : (restriction.edgeEquiv.symm bottom.val).val =
      (restriction.bottomEndEquiv.symm bottom).val.val := by
    have mapped := restriction.bottomEndEquiv_edge (restriction.bottomEndEquiv.symm bottom)
    rw [Equiv.apply_symm_apply] at mapped
    rw [mapped, Equiv.symm_apply_apply]
  change generalCutPhaseReader wellFormed.linePathWellFormed wellFormed.parentAcyclic
    selection d state.1 (restriction.edgeEquiv.symm bottom.val).val = _
  rw [edgeDecode]
  have inherited := terminalFixedLineEmbedding_bottomEnd
    data wellFormed schedule last hlast allC line
  change (restriction.bottomEndEquiv.symm bottom).val = _ at inherited
  rw [inherited]
  exact generalCutPhaseReader_named_untouched wellFormed.linePathWellFormed
    wellFormed.parentAcyclic selection d state.1
      (generalCutEndUntouched wellFormed.linePathWellFormed selection
        ⟨(wellFormed.lineEndWellFormed.bottomEndOf
          (terminalFixedLineEmbedding data wellFormed schedule last hlast allC line)).val,
          ((data.incidence.isBottomEnd_iff _).mp
            (wellFormed.lineEndWellFormed.bottomEndOf
              (terminalFixedLineEmbedding data wellFormed schedule last hlast allC line)).property).1⟩)

end

end Boltzmann.Molecule.AllCCutRawReadback
