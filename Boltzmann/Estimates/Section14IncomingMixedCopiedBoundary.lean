module

public import Boltzmann.Estimates.Section14IncomingMixedNativeShapes
public import Boltzmann.Molecule.Definition93IncomingOMixedRawReadback
public import Boltzmann.Molecule.Definition93IncomingOMixedFixedPairVolume
public import Boltzmann.Molecule.Definition93OrientedSharedFixedTupleReadback
public import Boltzmann.Molecule.Definition73SingleAtomRawStateExt

/-!
# SAME standard copied tuple of the incoming mixed33A native word

New G.top0 is the SAME free F.bottom(slot) phase; inherited G.bottom1
remains the supplied original phase. An auxiliary complete raw assignment
proves only this coordinate identity and is never an integration source.
Consumer: EACH-input incoming33A native word in14.28/P6.1.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.Molecule.Section14IncomingMixedCopiedBoundary
open Classical
open Section14IncomingMixedNativeShapes IncomingOMixedRawReadback IncomingOMixedTopChart OrientedTwoAtomSchedule
open OrientedTwoAtomCutCarriers OrientedSharedFixedTupleReadback SingleAtomRawStateExt
open BackwardPrefixBase BackwardPrefixSuccessor TerminalFixedTopRawSurface
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors MoleculeData.GeneralCutOutputVolume
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchorFree
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open GeneralCutOutputKernelComposition TerminalCutTopCoordinates
noncomputable section

/-- Both actual mixed fixed parameters come from the same actual free state
and original supplied tuple on that free state's own fixed-top readback. -/
theorem actual_incoming_copied_pair
    {d : ℕ} (data : MoleculeData) (wf : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (slot : Fin 2) (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge, data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (p F).bottomEdgeAtSlot slot = bond)
    (secondBond : (p G).topEdgeAtSlot 0 = bond)
    (fixedShape : ∀ edge, edge ∈ data.incidence.fixedEndEdges ↔
      edge = (p F).topEdgeAtSlot 0 ∨ edge = (p G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (freeAtom : (generalCutOutputData data wf {F} true).incidence.Atom)
    (fixedAtom : (generalCutOutputData data wf {F} false).incidence.Atom) :
    let wholeP := generalCutOriginalBranchPresentationFamily wf.linePathWellFormed wf.parentAcyclic {F} p
    let freeP := generalCutOutputBranchPresentationFamily data wf {F} true wholeP
    let fixedP := generalCutOutputBranchPresentationFamily data wf {F} false wholeP
    let chart := IncomingOMixedFixedPairVolume.fixedPairChart data wf F G p fixedShape d
    ∃ (firstFixed : (fixedP fixedAtom).topEdgeAtSlot 0 ∈
        (generalCutOutputData data wf {F} false).incidence.fixedEndEdges)
      (secondFixed : (fixedP fixedAtom).bottomEdgeAtSlot 1 ∈
        (generalCutOutputData data wf {F} false).incidence.fixedEndEdges),
      ∀ (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
        (freeState : Definition73AllEdgeRealAssociatedVariables d
          (generalCutOutputData data wf {F} true).incidence),
        freeState.1 ((freeP freeAtom).topEdgeAtSlot 0) = (chart originalFixed).1 →
        let copied := generalCutOutputFixedParameters data wf {F} d false
          (generalCutFixedPhaseFromFree data wf {F} d originalFixed
            (definition73RestrictStarPhase d (generalCutOutputData data wf {F} true).incidence freeState.1))
        (copied ⟨(fixedP fixedAtom).topEdgeAtSlot 0, firstFixed⟩,
          copied ⟨(fixedP fixedAtom).bottomEdgeAtSlot 1, secondFixed⟩) =
          (definition73PhasePairAtSlot ((freeP freeAtom).incomingPhasePair freeState.1) slot,
            (chart originalFixed).2) := by
  intro wholeP freeP fixedP chart
  have shape := actual_incoming_fixed_tail_boundary data wf F G different exhaustive p slot bond
    bondForm uniqueBond firstBond secondBond fixedShape fixedAtom
  let firstFixed := (shape _).mpr (Or.inl rfl)
  let secondFixed := (shape _).mpr (Or.inr rfl)
  refine ⟨firstFixed, secondFixed, ?_⟩
  intro originalFixed freeState cutoff copied
  let boundary := chart originalFixed
  let bottomF := (freeP freeAtom).incomingPhasePair freeState.1
  let bottomG := (definition73PhasePairAtSlot bottomF slot, boundary.2)
  let phases := (boundary.1, (freeState.1 ((freeP freeAtom).topEdgeAtSlot 1), boundary.2))
  let two := atomCount_eq_two F G different exhaustive
  let first := Fin.cast two.symm (0 : Fin 2)
  let last := Fin.cast two.symm (1 : Fin 2)
  let firstOwners := actualBottomOwnerPair schedule p first
  let lastOwners := actualBottomOwnerPair schedule p last
  let top := (originalTopTripleChart data wf F G different exhaustive p
    bond bondForm uniqueBond secondBond noEmpty d).symm phases
  let previous := Function.update (Function.update top lastOwners.1 bottomF.1) lastOwners.2 bottomF.2
  let aux := terminalRawChart schedule wf.linePathWellFormed p last two.symm
    (definition73GrowingHistoryAppend 1
      (definition73GrowingHistoryAppend 0
        (backwardZeroHistory wf.linePathWellFormed
          (Function.update (Function.update previous firstOwners.1 bottomG.1) firstOwners.2 bottomG.2),
          (bottomG, 0)),
        ((phases.1, phases.2.1), freeState.2 freeAtom)))
  have reads := terminalRawChart_two_contact_readbacks data wf F G different exhaustive p slot bond
    bondForm uniqueBond firstBond secondBond noEmpty schedule phases bottomF bottomG (freeState.2 freeAtom) 0
  let actualFree := generalCutOutputState data wf {F} true
    (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic {F} aux)
  let actualFixed := generalCutOutputState data wf {F} false
    (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic {F} aux)
  have atF : (generalCutOutputAtomEquiv data wf {F} true freeAtom).val = F :=
    Finset.mem_singleton.mp (of_decide_eq_true
      (generalCutOutputAtomEquiv data wf {F} true freeAtom).property)
  have atG : (generalCutOutputAtomEquiv data wf {F} false fixedAtom).val = G := by
    have absent := of_decide_eq_false (generalCutOutputAtomEquiv data wf {F} false fixedAtom).property
    rcases exhaustive (generalCutOutputAtomEquiv data wf {F} false fixedAtom).val with one | other
    · exact False.elim (absent (Finset.mem_singleton.mpr one))
    · exact other
  have freePairs := actual_output_original_phasePairs data wf {F} bond uniqueBond p true aux freeAtom
  have fixedPairs := actual_output_original_phasePairs data wf {F} bond uniqueBond p false aux fixedAtom
  dsimp only at freePairs fixedPairs
  rw [atF] at freePairs
  rw [atG] at fixedPairs
  have onlyFree (other : (generalCutOutputData data wf {F} true).incidence.Atom) : other = freeAtom := by
    apply (generalCutOutputAtomEquiv data wf {F} true).injective
    apply Subtype.ext
    exact (Finset.mem_singleton.mp (of_decide_eq_true
      (generalCutOutputAtomEquiv data wf {F} true other).property)).trans atF.symm
  have freeInput : (freeP freeAtom).incomingPhasePair actualFree.1 =
      (freeP freeAtom).incomingPhasePair freeState.1 := freePairs.1.trans reads.1
  have freeRead : actualFree = freeState := by
    apply rawState_eq_of_singleAtom (generalCutOutputData_wellFormed data wf {F} true).linePathWellFormed
      freeP freeAtom onlyFree actualFree freeState freeInput
    · exact freePairs.2.1.trans (reads.2.1.trans (Prod.ext cutoff.symm rfl))
    · exact freePairs.2.2.trans reads.2.2.1
    · intro edge _empty
      rcases (actual_output_bottom_shape data wf F G exhaustive noEmpty true freeAtom
        (freeP freeAtom) edge.val).mp edge.property with one | second
      · rw [one]
        exact congrArg Prod.fst freeInput
      · rw [second]
        exact congrArg Prod.snd freeInput
  have sourceFixed : definition73RestrictFixedPhase d data.incidence aux.1 = originalFixed := by
    funext edge
    rcases (fixedShape edge.val).mp edge.property with one | second
    · have same : edge = ⟨(p F).topEdgeAtSlot 0, (fixedShape _).mpr (Or.inl rfl)⟩ := Subtype.ext one
      rw [same]
      exact congrArg Prod.fst reads.2.1
    · have same : edge = ⟨(p G).bottomEdgeAtSlot 1, (fixedShape _).mpr (Or.inr rfl)⟩ := Subtype.ext second
      rw [same]
      exact congrArg Prod.snd reads.2.2.2.1
  have sourceFree : (generalCutOutputPhaseMeasurableEquiv data wf {F} d
      (definition73RestrictStarPhase d data.incidence aux.1)).1 =
      definition73RestrictStarPhase d (generalCutOutputData data wf {F} true).incidence freeState.1 :=
    (freeStarPhase_actualOutput data wf {F} aux).symm.trans
      (congrArg (fun state : Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wf {F} true).incidence =>
          definition73RestrictStarPhase d (generalCutOutputData data wf {F} true).incidence state.1) freeRead)
  have copiedRead (edge : Definition73FixedEdge (generalCutOutputData data wf {F} false).incidence) :
      copied edge = actualFixed.1 edge.val := by
    have read := anchored_output_fixedPhase_source data wf {F} aux false edge
    rw [sourceFixed, sourceFree] at read
    exact read
  apply Prod.ext
  · exact (copiedRead _).trans (congrArg Prod.fst (fixedPairs.2.1.trans reads.2.2.2.2.1))
  · exact (copiedRead _).trans (congrArg Prod.snd (fixedPairs.1.trans reads.2.2.2.1))

end
end Boltzmann.Molecule.Section14IncomingMixedCopiedBoundary
