module

public import Boltzmann.Molecule.Definition93IncomingOMixedRawReadback
public import Boltzmann.Molecule.Definition91ActualFullOneAtomSource
public import Boltzmann.Molecule.Definition73SingleAtomRawStateExt
public import Boltzmann.Molecule.Definition93OrientedTwoAtomCutCarriers
public import Boltzmann.Molecule.Definition814GeneralCutOutputKernelComposition

/-!
# Full actual joint decoder for the incoming mixed33A source

The literal two-backward-contact decoder maps to the complete actual free
singleton and complete native O fixed singleton, at the SAME pair passed
from F. O serial equality is explicit here, before it is discharged by
its genuine local support in the source consumer. No fixed flag, signed
clock or coordinate is reversed. Consumer: incoming33A source in14.28/P6.1.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.Molecule.Section14IncomingMixedNativeSeam
open Classical MeasureTheory ProbabilityTheory
open IncomingOMixedRawReadback IncomingOMixedTopChart OrientedTwoAtomSchedule
open BackwardPrefixBase BackwardPrefixSuccessor TerminalFixedTopRawSurface
open OrientedTwoAtomCutCarriers ActualFullOneAtomSource SingleAtomRawStateExt
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors GeneralCutOutputKernelComposition
noncomputable section

private theorem singleton_seed_update
    {M : RawIncidence} {d : ℕ} (path : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily)
    (atom : M.Atom) (only : ∀ other : M.Atom, other = atom)
    (bottomShape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = (p atom).bottomEdgeAtSlot 0 ∨ edge = (p atom).bottomEdgeAtSlot 1)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (incoming : PhasePoint d × PhasePoint d) (output : Definition73LocalPhaseTimeOutput d)
    (inputRead : (p atom).incomingPhasePair state.1 = incoming)
    (outputRead : (p atom).kernelOutputCoordinates state = output) :
    state = (p atom).updateAllEdgePhaseTimeState
      (definition73BottomSeed ((bottomPairChart d path (p atom) bottomShape).symm incoming)) output := by
  let seed := definition73BottomSeed
    ((bottomPairChart d path (p atom) bottomShape).symm incoming)
  let target := (p atom).updateAllEdgePhaseTimeState seed output
  have targetInput : (p atom).incomingPhasePair target.1 = incoming := by
    calc
      _ = (p atom).incomingPhasePair seed.1 := by
        apply Prod.ext
        · exact (p atom).updateOutgoingAllEdgePhase_apply_bottomEnd path seed.1 output.1
            ((p atom).bottomEdgeAtSlot 0) ((bottomShape _).mpr (Or.inl rfl))
        · exact (p atom).updateOutgoingAllEdgePhase_apply_bottomEnd path seed.1 output.1
            ((p atom).bottomEdgeAtSlot 1) ((bottomShape _).mpr (Or.inr rfl))
      _ = _ := bottomPairChart_symm_incoming d path (p atom) bottomShape incoming
  have inputEq : (p atom).incomingPhasePair state.1 = (p atom).incomingPhasePair target.1 :=
    inputRead.trans targetInput.symm
  apply rawState_eq_of_singleAtom path p atom only state target inputEq
  · exact (congrArg Prod.fst outputRead).trans
      ((p atom).updateAllEdgePhaseTimeState_outgoingPhasePair path seed output).symm
  · exact (congrArg Prod.snd outputRead).trans
      ((p atom).updateAllEdgePhaseTimeState_time_self seed output).symm
  · intro bottom _empty
    rcases (bottomShape bottom.val).mp bottom.property with first | second
    · rw [first]
      exact congrArg Prod.fst inputEq
    · rw [second]
      exact congrArg Prod.snd inputEq

/-- The SAME full free and fixed states retain both original signed clocks. -/
theorem incoming_mixed_joint_two_backward_readback
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (slot : Fin 2) (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot slot = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (phases : PhasePoint d × (PhasePoint d × PhasePoint d))
    (freeAtom : (generalCutOutputData data wellFormed {F} true).incidence.Atom)
    (fixedAtom : (generalCutOutputData data wellFormed {F} false).incidence.Atom)
    (bottomF : PhasePoint d × PhasePoint d) (timeF timeG : ℝ) :
    let hp := wellFormed.linePathWellFormed
    let two := atomCount_eq_two F G different exhaustive
    let first := Fin.cast two.symm (0 : Fin 2)
    let last := Fin.cast two.symm (1 : Fin 2)
    let firstOwners := actualBottomOwnerPair schedule presentations first
    let lastOwners := actualBottomOwnerPair schedule presentations last
    let bottomG := (definition73PhasePairAtSlot bottomF slot, phases.2.2)
    let top := (originalTopTripleChart data wellFormed F G different exhaustive
      presentations bond bondForm uniqueBond secondBond noEmpty d).symm phases
    let previous := Function.update (Function.update top lastOwners.1 bottomF.1)
      lastOwners.2 bottomF.2
    let state := terminalRawChart schedule hp presentations last two.symm
      (definition73GrowingHistoryAppend 1
        (definition73GrowingHistoryAppend 0
          (backwardZeroHistory hp
            (Function.update (Function.update previous firstOwners.1 bottomG.1)
              firstOwners.2 bottomG.2),
            ((definition73PhasePairAtSlot bottomF slot, phases.2.2), timeG)),
          ((phases.1, phases.2.1), timeF)))
    let wholeP := generalCutOriginalBranchPresentationFamily
      wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
    let freeP := generalCutOutputBranchPresentationFamily data wellFormed {F} true wholeP
    let fixedP := generalCutOutputBranchPresentationFamily data wellFormed {F} false wholeP
    let freePath := (generalCutOutputData_wellFormed data wellFormed {F} true).linePathWellFormed
    let fixedPath := (generalCutOutputData_wellFormed data wellFormed {F} false).linePathWellFormed
    let freeBottom := actual_output_bottom_shape data wellFormed F G exhaustive noEmpty true freeAtom (freeP freeAtom)
    let fixedBottom := actual_output_bottom_shape data wellFormed F G exhaustive noEmpty false fixedAtom (fixedP fixedAtom)
    generalCutJointOutputState data wellFormed {F}
      (generalCutOriginalState wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} state) =
      ((freeP freeAtom).updateAllEdgePhaseTimeState
        (definition73BottomSeed ((bottomPairChart d freePath (freeP freeAtom) freeBottom).symm bottomF))
        ((phases.1, phases.2.1), timeF),
        (fixedP fixedAtom).updateAllEdgePhaseTimeState
          (definition73BottomSeed ((bottomPairChart d fixedPath (fixedP fixedAtom) fixedBottom).symm bottomG))
          (bottomG, timeG)) := by
  intro hp two first last firstOwners lastOwners bottomG top previous state
    wholeP freeP fixedP freePath fixedPath freeBottom fixedBottom
  have reads := terminalRawChart_two_contact_readbacks data wellFormed F G different exhaustive
    presentations slot bond bondForm uniqueBond firstBond secondBond noEmpty schedule
    phases bottomF bottomG timeF timeG
  have atF : (generalCutOutputAtomEquiv data wellFormed {F} true freeAtom).val = F :=
    Finset.mem_singleton.mp (of_decide_eq_true
      (generalCutOutputAtomEquiv data wellFormed {F} true freeAtom).property)
  have atG : (generalCutOutputAtomEquiv data wellFormed {F} false fixedAtom).val = G := by
    have absent := of_decide_eq_false (generalCutOutputAtomEquiv data wellFormed {F} false fixedAtom).property
    rcases exhaustive (generalCutOutputAtomEquiv data wellFormed {F} false fixedAtom).val with one | other
    · exact False.elim (absent (Finset.mem_singleton.mpr one))
    · exact other
  have onlyFree (other : (generalCutOutputData data wellFormed {F} true).incidence.Atom) : other = freeAtom := by
    apply (generalCutOutputAtomEquiv data wellFormed {F} true).injective
    apply Subtype.ext
    exact (Finset.mem_singleton.mp (of_decide_eq_true
      (generalCutOutputAtomEquiv data wellFormed {F} true other).property)).trans atF.symm
  have onlyFixed (other : (generalCutOutputData data wellFormed {F} false).incidence.Atom) : other = fixedAtom := by
    apply (generalCutOutputAtomEquiv data wellFormed {F} false).injective
    apply Subtype.ext
    have absent := of_decide_eq_false (generalCutOutputAtomEquiv data wellFormed {F} false other).property
    rcases exhaustive (generalCutOutputAtomEquiv data wellFormed {F} false other).val with one | second
    · exact False.elim (absent (Finset.mem_singleton.mpr one))
    · exact second.trans atG.symm
  have freeRead := actual_output_original_phasePairs data wellFormed {F} bond uniqueBond presentations true state freeAtom
  have fixedRead := actual_output_original_phasePairs data wellFormed {F} bond uniqueBond presentations false state fixedAtom
  dsimp only at freeRead fixedRead
  rw [atF] at freeRead
  rw [atG] at fixedRead
  apply Prod.ext
  · apply singleton_seed_update freePath freeP freeAtom onlyFree freeBottom
    · exact freeRead.1.trans reads.1
    · exact Prod.ext (freeRead.2.1.trans reads.2.1) (freeRead.2.2.trans reads.2.2.1)
  · apply singleton_seed_update fixedPath fixedP fixedAtom onlyFixed fixedBottom
    · exact fixedRead.1.trans reads.2.2.2.1
    · exact Prod.ext (fixedRead.2.1.trans reads.2.2.2.2.1) (fixedRead.2.2.trans reads.2.2.2.2.2)

end
end Boltzmann.Molecule.Section14IncomingMixedNativeSeam
