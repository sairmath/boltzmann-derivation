module

public import Boltzmann.Molecule.Definition93OutgoingUnfixedDoubleUpdateReadback
public import Boltzmann.Molecule.Definition93OutgoingOMixedOriginalMiddleLift
public import Boltzmann.Molecule.Definition91ActualFullOneAtomSource
public import Boltzmann.Molecule.Definition73SingleAtomRawStateExt
public import Boltzmann.Molecule.Definition814GeneralCutOutputKernelComposition

/-!
# The actual outgoing mixed free/fixed source seam

The original two-update decoder, with the SAME supplied mixed boundary,
reads as the complete actual free state and the actual fixed singleton's
native bottom-seed/update decoder. Original signed clocks and both ordered
pairs are retained. This is the coordinate step consumed by the actual
mixed33A native source composition in14.28/P6.1; no independent source or
fixed-volume almost-everywhere statement is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14OutgoingMixedNativeSeam
open Classical MeasureTheory ProbabilityTheory
open OutgoingOMixedBottomChart OutgoingOMixedOriginalMiddleLift
open OutgoingUnfixedDoubleUpdateReadback OrientedTwoAtomCutCarriers
open ActualFullOneAtomSource SingleAtomRawStateExt
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open GeneralCutOutputKernelComposition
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

variable (data : MoleculeData) (wf : data.WellFormed)
  (F G : data.incidence.Atom) (different : F ≠ G)
  (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
  (p : data.incidence.Definition73AtomBranchPresentationFamily)
  (slot : Fin 2) (bond : data.incidence.Edge)
  (bondForm : data.incidence.edgeForm bond = .bond)
  (uniqueBond : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge = .bond → edge = bond)
  (firstBond : (p F).topEdgeAtSlot slot = bond)
  (secondBond : (p G).bottomEdgeAtSlot 0 = bond)
  (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)

include different exhaustive bondForm uniqueBond firstBond secondBond noEmpty

/-- The SAME actual free raw state is unchanged by the remaining G update.
The entire actual fixed state uses its genuine singleton decoder at the
copied free top slot and inherited second mixed parameter. No contact or
C/O hypothesis is needed for this exact decoder square. -/
theorem outgoing_mixed_joint_middle_update
    {d : ℕ}
    (freeAtom : (generalCutOutputData data wf {F} true).incidence.Atom)
    (fixedAtom : (generalCutOutputData data wf {F} false).incidence.Atom) :
    let wholeP := generalCutOriginalBranchPresentationFamily wf.linePathWellFormed wf.parentAcyclic {F} p
    let freeP := generalCutOutputBranchPresentationFamily data wf {F} true wholeP
    let fixedP := generalCutOutputBranchPresentationFamily data wf {F} false wholeP
    let fixedPath := (generalCutOutputData_wellFormed data wf {F} false).linePathWellFormed
    let fixedBottom := actual_output_bottom_shape data wf F G exhaustive noEmpty false fixedAtom (fixedP fixedAtom)
    ∀ (boundary : PhasePoint d × PhasePoint d)
      (freeState : Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData data wf {F} true).incidence),
      freeState.1 ((freeP freeAtom).bottomEdgeAtSlot 0) = boundary.1 →
      ∀ outputG : Definition73LocalPhaseTimeOutput d,
        generalCutJointOutputState data wf {F}
          (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic {F}
            ((p G).updateAllEdgePhaseTimeState
              (originalMiddleLift data wf F G different exhaustive p bond bondForm uniqueBond
                secondBond noEmpty (freeP freeAtom) boundary freeState) outputG)) =
        (freeState, (fixedP fixedAtom).updateAllEdgePhaseTimeState
          (definition73BottomSeed ((bottomPairChart d fixedPath (fixedP fixedAtom) fixedBottom).symm
            (definition73PhasePairAtSlot ((freeP freeAtom).outgoingPhasePair freeState.1) slot, boundary.2)))
          outputG) := by
  intro wholeP freeP fixedP fixedPath fixedBottom boundary freeState cutoff outputG
  let chart := originalBottomTripleChart data wf F G different exhaustive p
    bond bondForm uniqueBond secondBond noEmpty d
  let bottom := chart.symm (boundary.1, (freeState.1 ((freeP freeAtom).bottomEdgeAtSlot 1), boundary.2))
  let seed := definition73BottomSeed bottom
  let outputF := (freeP freeAtom).kernelOutputCoordinates freeState
  let middle := (p F).updateAllEdgePhaseTimeState seed outputF
  let finalState := (p G).updateAllEdgePhaseTimeState middle outputG
  have reads := double_update_readbacks_without_fixed_shape data wf F G different exhaustive p
    slot bond bondForm uniqueBond firstBond secondBond noEmpty bottom outputF outputG
  have triple := originalBottomTripleChart_symm_apply data wf F G different exhaustive p
    bond bondForm uniqueBond secondBond noEmpty d
    (boundary.1, (freeState.1 ((freeP freeAtom).bottomEdgeAtSlot 1), boundary.2))
  have firstBottom := (bottom_end_iff data wf F G different exhaustive p
    bond bondForm uniqueBond secondBond noEmpty ((p F).bottomEdgeAtSlot 0)).mpr (Or.inl rfl)
  have secondBottom := (bottom_end_iff data wf F G different exhaustive p
    bond bondForm uniqueBond secondBond noEmpty ((p F).bottomEdgeAtSlot 1)).mpr (Or.inr (Or.inl rfl))
  have lastBottom := (bottom_end_iff data wf F G different exhaustive p
    bond bondForm uniqueBond secondBond noEmpty ((p G).bottomEdgeAtSlot 1)).mpr (Or.inr (Or.inr rfl))
  have seedFirst : seed.1 ((p F).bottomEdgeAtSlot 0) = freeState.1 ((freeP freeAtom).bottomEdgeAtSlot 0) :=
    (definition73BottomSeed_bottom bottom ⟨_, firstBottom⟩).trans
      ((congrArg Prod.fst triple).trans cutoff.symm)
  have seedSecond : seed.1 ((p F).bottomEdgeAtSlot 1) = freeState.1 ((freeP freeAtom).bottomEdgeAtSlot 1) :=
    (definition73BottomSeed_bottom bottom ⟨_, secondBottom⟩).trans (congrArg (fun z => z.2.1) triple)
  have seedLast : seed.1 ((p G).bottomEdgeAtSlot 1) = boundary.2 :=
    (definition73BottomSeed_bottom bottom ⟨_, lastBottom⟩).trans (congrArg (fun z => z.2.2) triple)
  have atF : (generalCutOutputAtomEquiv data wf {F} true freeAtom).val = F :=
    Finset.mem_singleton.mp (of_decide_eq_true (generalCutOutputAtomEquiv data wf {F} true freeAtom).property)
  have atG : (generalCutOutputAtomEquiv data wf {F} false fixedAtom).val = G := by
    have absent := of_decide_eq_false (generalCutOutputAtomEquiv data wf {F} false fixedAtom).property
    rcases exhaustive (generalCutOutputAtomEquiv data wf {F} false fixedAtom).val with first | second
    · exact False.elim (absent (Finset.mem_singleton.mpr first))
    · exact second
  have freeRead := actual_output_original_phasePairs data wf {F} bond uniqueBond p true finalState freeAtom
  have fixedRead := actual_output_original_phasePairs data wf {F} bond uniqueBond p false finalState fixedAtom
  dsimp only at freeRead fixedRead
  rw [atF] at freeRead
  rw [atG] at fixedRead
  have onlyFree (other : (generalCutOutputData data wf {F} true).incidence.Atom) : other = freeAtom := by
    apply (generalCutOutputAtomEquiv data wf {F} true).injective
    apply Subtype.ext
    exact (Finset.mem_singleton.mp (of_decide_eq_true
      (generalCutOutputAtomEquiv data wf {F} true other).property)).trans atF.symm
  have onlyFixed (other : (generalCutOutputData data wf {F} false).incidence.Atom) : other = fixedAtom := by
    apply (generalCutOutputAtomEquiv data wf {F} false).injective
    apply Subtype.ext
    have absent := of_decide_eq_false (generalCutOutputAtomEquiv data wf {F} false other).property
    rcases exhaustive (generalCutOutputAtomEquiv data wf {F} false other).val with first | second
    · exact False.elim (absent (Finset.mem_singleton.mpr first))
    · exact second.trans atG.symm
  apply Prod.ext
  · apply rawState_eq_of_singleAtom
      (generalCutOutputData_wellFormed data wf {F} true).linePathWellFormed freeP freeAtom onlyFree
    · exact freeRead.1.trans (reads.1.trans (Prod.ext seedFirst seedSecond))
    · exact freeRead.2.1.trans (congrArg Prod.fst reads.2.1)
    · exact freeRead.2.2.trans (congrArg Prod.snd reads.2.1)
    · intro edge _empty
      have bottomShape := actual_output_bottom_shape data wf F G exhaustive noEmpty true freeAtom (freeP freeAtom)
      have inputEq : (freeP freeAtom).incomingPhasePair
          (generalCutOutputState data wf {F} true
            (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic {F} finalState)).1 =
            (freeP freeAtom).incomingPhasePair freeState.1 :=
        freeRead.1.trans (reads.1.trans (Prod.ext seedFirst seedSecond))
      rcases (bottomShape edge.val).mp edge.property with first | second
      · rw [first]
        exact congrArg Prod.fst inputEq
      · rw [second]
        exact congrArg Prod.snd inputEq
  · apply singleton_seed_update fixedPath fixedP fixedAtom onlyFixed fixedBottom
    · exact fixedRead.1.trans (reads.2.2.2.1.trans (Prod.ext rfl seedLast))
    · exact Prod.ext (fixedRead.2.1.trans (congrArg Prod.fst reads.2.2.2.2.1))
        (fixedRead.2.2.trans (congrArg Prod.snd reads.2.2.2.2.1))

end
end Boltzmann.Molecule.Section14OutgoingMixedNativeSeam
