module

public import Boltzmann.Estimates.Section14OutgoingMixedNativeSeam
public import Boltzmann.Estimates.Prop1217ActualOutgoingMixedFixedTailBoundary
public import Boltzmann.Molecule.Definition93OrientedSharedFixedTupleReadback
public import Boltzmann.Molecule.Definition93OrientedOriginalFixedPairVolume

/-!
# The SAME outgoing mixed copied boundary

The standard actual fixed-output parameter reader takes its new bottom0
from the SAME free output and retains the original G.top1. An auxiliary
raw coordinate assignment proves this finite reader equality only; it
never defines a source or substitutes a contact in an integral.
Consumer: the actual mixed33A free/fixed native source in14.28/P6.1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14OutgoingMixedCopiedBoundary
open Classical HardSphere
open Section14OutgoingMixedNativeSeam OrientedSharedFixedTupleReadback
open OrientedTwoAtomCutCarriers OrientedOriginalFixedPairVolume
open ActualFullOneAtomSource
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors MoleculeData.GeneralCutOutputVolume
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchorFree
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open GeneralCutOutputKernelComposition TerminalCutTopCoordinates
noncomputable section

/-- The actual fixed output's bottom0 and top1 parameters are respectively
the SAME free top(slot) and original G.top1, with no independently sampled
copied tuple. The only cutoff is the actual free fixed-bottom readback. -/
theorem actual_outgoing_copied_pair
    {d : ℕ} (data : MoleculeData) (wf : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (slot : Fin 2) (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge, data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (p F).topEdgeAtSlot slot = bond)
    (secondBond : (p G).bottomEdgeAtSlot 0 = bond)
    (fixedShape : ∀ edge, edge ∈ data.incidence.fixedEndEdges ↔
      edge = (p F).bottomEdgeAtSlot 0 ∨ edge = (p G).topEdgeAtSlot 1)
    (noEmpty : ∀ edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (freeAtom : (generalCutOutputData data wf {F} true).incidence.Atom)
    (fixedAtom : (generalCutOutputData data wf {F} false).incidence.Atom) :
    let wholeP := generalCutOriginalBranchPresentationFamily wf.linePathWellFormed wf.parentAcyclic {F} p
    let freeP := generalCutOutputBranchPresentationFamily data wf {F} true wholeP
    let fixedP := generalCutOutputBranchPresentationFamily data wf {F} false wholeP
    let chart := fixedPairChart data wf F G p 1 fixedShape d
    ∃ (firstFixed : (fixedP fixedAtom).bottomEdgeAtSlot 0 ∈
        (generalCutOutputData data wf {F} false).incidence.fixedEndEdges)
      (secondFixed : (fixedP fixedAtom).topEdgeAtSlot 1 ∈
        (generalCutOutputData data wf {F} false).incidence.fixedEndEdges),
      ∀ (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
        (freeState : Definition73AllEdgeRealAssociatedVariables d
          (generalCutOutputData data wf {F} true).incidence),
        freeState.1 ((freeP freeAtom).bottomEdgeAtSlot 0) = (chart originalFixed).1 →
        let copied := generalCutOutputFixedParameters data wf {F} d false
          (generalCutFixedPhaseFromFree data wf {F} d originalFixed
            (definition73RestrictStarPhase d (generalCutOutputData data wf {F} true).incidence freeState.1))
        (copied ⟨(fixedP fixedAtom).bottomEdgeAtSlot 0, firstFixed⟩,
          copied ⟨(fixedP fixedAtom).topEdgeAtSlot 1, secondFixed⟩) =
          (definition73PhasePairAtSlot ((freeP freeAtom).outgoingPhasePair freeState.1) slot,
            (chart originalFixed).2) := by
  intro wholeP freeP fixedP chart
  have fixedShapeOutput := q1217_actual_outgoing_mixed_fixed_tail_boundary data wf F G
    different exhaustive p slot bond bondForm uniqueBond firstBond secondBond fixedShape fixedAtom
  let firstFixed := (fixedShapeOutput _).mpr (Or.inl rfl)
  let secondFixed := (fixedShapeOutput _).mpr (Or.inr rfl)
  refine ⟨firstFixed, secondFixed, ?_⟩
  intro originalFixed freeState cutoff copied
  let boundary := chart originalFixed
  let incoming : PhasePoint d × PhasePoint d :=
    (definition73PhasePairAtSlot ((freeP freeAtom).outgoingPhasePair freeState.1) slot, boundary.2)
  let middle := OutgoingOMixedOriginalMiddleLift.originalMiddleLift data wf F G different
    exhaustive p bond bondForm uniqueBond secondBond noEmpty (freeP freeAtom) boundary freeState
  let aux := (p G).updateAllEdgePhaseTimeState middle (incoming, 0)
  let path := (generalCutOutputData_wellFormed data wf {F} false).linePathWellFormed
  let bottomShape := actual_output_bottom_shape data wf F G exhaustive noEmpty false fixedAtom (fixedP fixedAtom)
  let nativeSeed := definition73BottomSeed ((bottomPairChart d path (fixedP fixedAtom) bottomShape).symm incoming)
  let native := (fixedP fixedAtom).updateAllEdgePhaseTimeState nativeSeed (incoming, 0)
  have decode := outgoing_mixed_joint_middle_update data wf F G different exhaustive p slot bond
    bondForm uniqueBond firstBond secondBond noEmpty freeAtom fixedAtom boundary freeState cutoff (incoming, 0)
  change generalCutJointOutputState data wf {F}
    (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic {F} aux) = (freeState, native) at decode
  have freeRead := congrArg Prod.fst decode
  have fixedRead := congrArg Prod.snd decode
  change generalCutOutputState data wf {F} true
    (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic {F} aux) = freeState at freeRead
  change generalCutOutputState data wf {F} false
    (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic {F} aux) = native at fixedRead
  have atF : (generalCutOutputAtomEquiv data wf {F} true freeAtom).val = F :=
    Finset.mem_singleton.mp (of_decide_eq_true (generalCutOutputAtomEquiv data wf {F} true freeAtom).property)
  have pairs := actual_output_original_phasePairs data wf {F} bond uniqueBond p true aux freeAtom
  dsimp only at pairs
  rw [atF] at pairs
  have freeInput : (freeP freeAtom).incomingPhasePair freeState.1 = (p F).incomingPhasePair aux.1 := by
    exact (congrArg (fun state : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf {F} true).incidence =>
        (freeP freeAtom).incomingPhasePair state.1) freeRead).symm.trans pairs.1
  have firstRead : aux.1 ((p F).bottomEdgeAtSlot 0) = boundary.1 :=
    (congrArg Prod.fst freeInput).symm.trans cutoff
  have lastRead : aux.1 ((p G).topEdgeAtSlot 1) = boundary.2 :=
    (p G).updateAllEdgePhaseTimeState_phase_apply_topEdgeAtSlot wf.linePathWellFormed middle (incoming, 0) 1
  have sourceFixed : definition73RestrictFixedPhase d data.incidence aux.1 = originalFixed := by
    funext edge
    rcases (fixedShape edge.val).mp edge.property with first | second
    · have same : edge = ⟨(p F).bottomEdgeAtSlot 0, (fixedShape _).mpr (Or.inl rfl)⟩ := Subtype.ext first
      rw [same]
      exact firstRead
    · have same : edge = ⟨(p G).topEdgeAtSlot 1, (fixedShape _).mpr (Or.inr rfl)⟩ := Subtype.ext second
      rw [same]
      exact lastRead
  have sourceFree : (generalCutOutputPhaseMeasurableEquiv data wf {F} d
      (definition73RestrictStarPhase d data.incidence aux.1)).1 =
      definition73RestrictStarPhase d (generalCutOutputData data wf {F} true).incidence freeState.1 := by
    exact (freeStarPhase_actualOutput data wf {F} aux).symm.trans
      (congrArg (fun state : Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wf {F} true).incidence =>
          definition73RestrictStarPhase d (generalCutOutputData data wf {F} true).incidence state.1) freeRead)
  have copiedRead (edge : Definition73FixedEdge (generalCutOutputData data wf {F} false).incidence) :
      copied edge = native.1 edge.val := by
    have read := anchored_output_fixedPhase_source data wf {F} aux false edge
    rw [sourceFixed, sourceFree] at read
    change copied edge =
      (generalCutOutputState data wf {F} false
        (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic {F} aux)).1 edge.val at read
    exact read.trans (congrArg (fun state : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf {F} false).incidence => state.1 edge.val) fixedRead)
  have nativeInput := bottomPairChart_symm_incoming d path (fixedP fixedAtom) bottomShape incoming
  apply Prod.ext
  · change copied ⟨(fixedP fixedAtom).bottomEdgeAtSlot 0, firstFixed⟩ = incoming.1
    exact (copiedRead _).trans (((fixedP fixedAtom).updateOutgoingAllEdgePhase_apply_bottomEnd path nativeSeed.1 incoming
      ((fixedP fixedAtom).bottomEdgeAtSlot 0) ((bottomShape _).mpr (Or.inl rfl))).trans
        (congrArg Prod.fst nativeInput))
  · change copied ⟨(fixedP fixedAtom).topEdgeAtSlot 1, secondFixed⟩ = incoming.2
    exact (copiedRead _).trans
      ((fixedP fixedAtom).updateAllEdgePhaseTimeState_phase_apply_topEdgeAtSlot path nativeSeed (incoming, 0) 1)

end
end Boltzmann.Molecule.Section14OutgoingMixedCopiedBoundary
