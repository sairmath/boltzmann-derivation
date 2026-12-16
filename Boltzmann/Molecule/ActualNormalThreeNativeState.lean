module

public import Boltzmann.Molecule.ActualComplementCopiedFixed
public import Boltzmann.Molecule.ActualNormalThreeFixedFamily
public import Boltzmann.Molecule.Definition91ActualOneFixedBottomSource
public import Boltzmann.Molecule.ActualOneFixedTopSource
public import Boltzmann.Molecule.Definition73SingleAtomRawStateExt
public import Boltzmann.Molecule.Definition73AtomOutputHistoryUpdate
public import Boltzmann.Molecule.Definition73TerminalRawAppendReadback

/-!
# The actual normal-O fixed child is its native local decoded state

The geometric witnesses are the SAME actual atom and fixed-first family
constructed by C2202 and its genuine original-family lift. On one event of
the OWN complement-free source, all genuine Extra phases and restored signed
times read back through the original cut. The resulting complete fixed state
is exactly the retained-bottom update or the retained-top backward decoder.
The latter keeps the O clock unchanged. No measure/source alignment is assumed.
This supplies the state argument of the next one-node source pairing, not
that kernel equality or a whole remaining-word identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNormalThreeNativeState

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors MoleculeData.GeneralCutOutputCarriers
open RawIncidence.OvSegment RawIncidence.OvSegment.AffectedSegmentPorts
open RawIncidence.OvSegment.GeneralCutRegularContactSupport
open RawIncidence.OvSegment.GeneralCutPhaseReader
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.Definition73AtomBranchPresentation
open ActualDeletedComplementSource ActualODeletionZeroExpansion
open ActualODeletionRetainedContact ActualODeletionReducedSource
open ReviewerP814MixedTwoFreeReadback ReviewerP814MixedTwoAnchorReadback
open ActualComplementCopiedFixed
open RetainedFixedBottomDisintegration RetainedFixedTopDisintegration
open BackwardPrefixBase BackwardPrefixSuccessor TerminalFixedTopRawSurface
open TerminalRawAppendReadback LiveLineJointReversal

noncomputable section
attribute [local instance] Classical.propDecidable

private theorem bottom_native_decode
    {M : RawIncidence} {d : ℕ} (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (atom : M.Atom) (onlyAtom : ∀ other : M.Atom, other = atom)
    (bottomShape : ∀ edge, M.IsBottomEnd edge ↔
      edge = (presentations atom).bottomEdgeAtSlot 0 ∨
        edge = (presentations atom).bottomEdgeAtSlot 1)
    (fixedShape : ∀ edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations atom).bottomEdgeAtSlot 0)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (overlap : (presentations atom).outgoingPhasePair state.1 =
      (presentations atom).incomingPhasePair state.1) :
    (presentations atom).updateAllEdgePhaseTimeState
      (definition73BottomSeed ((bottomSplit d M).symm
        (fixedBottomReader state,
          fun _ : ComplementBottomEdge M =>
            ((presentations atom).incomingPhasePair state.1).2)))
      ((presentations atom).incomingPhasePair state.1, state.2 atom) = state := by
  let p := presentations atom
  have bottomRead : (bottomSplit d M).symm
      (fixedBottomReader state,
        fun _ : ComplementBottomEdge M => (p.incomingPhasePair state.1).2) =
      definition73BottomEndPhaseRestriction state.1 := by
    apply (bottomSplit d M).injective
    rw [MeasurableEquiv.apply_symm_apply]
    apply Prod.ext
    · rfl
    · funext edge
      rcases (bottomShape edge.1.val).mp edge.1.property with first | second
      · exact False.elim (edge.property ((fixedShape _).mpr first))
      · change state.1 (p.bottomEdgeAtSlot 1) = state.1 edge.1.val
        exact congrArg state.1 second.symm
  rw [bottomRead]
  apply (definition73AtomOutputHistoryMeasurableEquiv path presentations).injective
  rw [definition73AtomOutputHistoryMeasurableEquiv_update,
    definition73AtomOutputHistoryMeasurableEquiv_apply]
  apply Prod.ext
  · exact definition73BottomEndPhaseRestriction_bottomSeed _
  · funext other
    rw [onlyAtom other]
    simp only [Function.update_self,
      definition73AtomOutputHistoryMeasurableEquiv_apply, kernelOutputCoordinates]
    exact Prod.ext overlap.symm rfl

private theorem top_native_decode
    {M : RawIncidence} {d : ℕ} (path : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1) (atom : M.Atom)
    (onlyAtom : ∀ other : M.Atom, other = atom)
    (noEmpty : ∀ edge : M.Edge, M.edgeForm edge ≠ .emptyEnd)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (overlap : (presentations atom).outgoingPhasePair state.1 =
      (presentations atom).incomingPhasePair state.1) :
    let index : Fin M.atomCount := ⟨0, by omega⟩
    let pair := (presentations atom).incomingPhasePair state.1
    let owners := actualBottomOwnerPair schedule presentations index
    let top := (topSplit path).symm
      ((fun edge : FixedTopEdge M => state.1 edge.1.val),
        fun _ : ComplementTopLine path => pair.2)
    terminalRawChart schedule path presentations index one.symm
      (definition73GrowingHistoryAppend 0
        (backwardZeroHistory path
          (Function.update (Function.update top owners.1 pair.1) owners.2 pair.2),
          (pair, state.2 atom))) = state := by
  intro index pair owners top
  let past := backwardZeroHistory path
    (Function.update (Function.update top owners.1 pair.1) owners.2 pair.2)
  let decoded := terminalRawChart schedule path presentations index one.symm
    (definition73GrowingHistoryAppend 0 (past, (pair, state.2 atom)))
  have selected : schedule.atomAt index = atom := onlyAtom _
  have output : ((presentations atom).outgoingPhasePair decoded.1,
      decoded.2 atom) = (pair, state.2 atom) := by
    have read := terminalRawChart_append_output schedule path presentations index one.symm
      past (pair, state.2 atom)
    rw [selected] at read
    exact read
  have incoming : (presentations atom).incomingPhasePair decoded.1 = pair := by
    have read := terminalRawChart_append_incoming schedule path presentations index one.symm
      past (pair, state.2 atom)
    change (presentations (schedule.atomAt index)).incomingPhasePair decoded.1 =
      (schedule.definition73GrowingLivePhaseReader path presentations 0 (by omega)
          past owners.1,
        schedule.definition73GrowingLivePhaseReader path presentations 0 (by omega)
          past owners.2) at read
    dsimp only [past] at read
    simp only [actualZeroLive_backwardZeroHistory] at read
    have pairRead := read.trans (update_pair owners.1 owners.2
      (actualBottomOwnerPair_distinct schedule path presentations index) top pair)
    rw [selected] at pairRead
    exact pairRead
  exact SingleAtomRawStateExt.rawState_eq_of_singleAtom path presentations atom onlyAtom
    decoded state incoming ((congrArg Prod.fst output).trans overlap.symm)
    (congrArg Prod.snd output) (fun edge empty => False.elim (noEmpty edge.val empty))

private theorem actual_fixed_pairs
    {source target : MoleculeData} {d : ℕ} (deletion : ODeletion source target)
    (atom : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.Atom)
    (pB : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.Definition73AtomBranchPresentationFamily)
    (pSource : source.incidence.Definition73AtomBranchPresentationFamily)
    (lift : generalCutOutputBranchPresentationFamily source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false
      (generalCutOriginalBranchPresentationFamily deletion.sourceWellFormed.linePathWellFormed
        deletion.sourceWellFormed.parentAcyclic (Finset.univ.erase deletion.site.atom) pSource)
      atom = pB atom)
    (pA : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) true).incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true).incidence)
    (extra : {edge : target.incidence.Edge //
      (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
        target.incidence.edgeForm edge = .emptyEnd} → PhasePoint d)
    (time : ℝ)
    (regular : ∀ a, state ∈ (pA a).definition73RegularContactStateSet epsilon) :
    let S := Finset.univ.erase deletion.site.atom
    let expanded := zeroExpansion deletion (deletedWholeStateEquiv deletion d (state, extra))
    let restored := (expanded.1, Function.update expanded.2 deletion.site.atom time)
    let fixedState := generalCutOutputState source deletion.sourceWellFormed S false
      (generalCutOriginalState deletion.sourceWellFormed.linePathWellFormed
        deletion.sourceWellFormed.parentAcyclic S restored)
    (pB atom).incomingPhasePair fixedState.1 =
        (pSource deletion.site.atom).incomingPhasePair expanded.1 ∧
      (pB atom).outgoingPhasePair fixedState.1 =
        (pSource deletion.site.atom).incomingPhasePair expanded.1 ∧
      fixedState.2 atom = time := by
  intro S expanded restored fixedState
  let pTarget := deletion.targetWellFormed.definition73AtomBranchPresentationFamily
  have targetRegular := target_regular_of_free_regular_extra deletion pA pTarget epsilon
    state extra regular
  have diagonal : OriginalAffectedBondDiagonal deletion.sourceWellFormed.linePathWellFormed
      S d expanded.1 := by
    intro edgeClass first second
    let segment := canonicalOriginalSegment deletion.sourceWellFormed.linePathWellFormed edgeClass.val
    have firstMember := (mem_bondsInSegment segment first.val).mp first.property
    have secondMember := (mem_bondsInSegment segment second.val).mp second.property
    exact deletion.targetWellFormed.linePathWellFormed.definition73EdgePhase_eq_of_regular_sameMaximalOvSegment
      pTarget epsilon (deletedWholeStateEquiv deletion d (state, extra)) targetRegular
      ((deletion.sameMaximalOvSegment_map_iff _ _).mpr
        (source.incidence.sameMaximalOvSegment_trans
          (source.incidence.sameMaximalOvSegment_symm
            (segment.sameMaximalOvSegment_firstEdge_of_mem firstMember))
          (segment.sameMaximalOvSegment_firstEdge_of_mem secondMember)))
  let wholeP := generalCutOriginalBranchPresentationFamily
    deletion.sourceWellFormed.linePathWellFormed deletion.sourceWellFormed.parentAcyclic S pSource
  let original := (generalCutOutputAtomEquiv source deletion.sourceWellFormed S false atom).val
  have site : original = deletion.site.atom := fixed_atom_is_deleted_site deletion atom
  have cutPairs := generalCutOriginalBranchPresentation_phasePairs
    deletion.sourceWellFormed.linePathWellFormed deletion.sourceWellFormed.parentAcyclic S
    (pSource original) expanded.1 diagonal
  have outputPairs := generalCutOutput_phasePairs source deletion.sourceWellFormed S false
    wholeP (generalCutOriginalState deletion.sourceWellFormed.linePathWellFormed
      deletion.sourceWellFormed.parentAcyclic S restored) atom
  have incoming : (pB atom).incomingPhasePair fixedState.1 =
      (pSource deletion.site.atom).incomingPhasePair expanded.1 := by
    rw [← lift]
    exact outputPairs.1.trans (cutPairs.1.trans (congrArg
      (fun a => (pSource a).incomingPhasePair expanded.1) site))
  have copies := zeroExpansion_copies_zeroClock deletion
    (deletedWholeStateEquiv deletion d (state, extra))
  have serial : (pSource deletion.site.atom).outgoingPhasePair expanded.1 =
      (pSource deletion.site.atom).incomingPhasePair expanded.1 :=
    (pairCopies_iff_siteCopies deletion (pSource deletion.site.atom) expanded.1).mpr
      ⟨copies.1, copies.2.1⟩
  refine ⟨incoming, ?_, ?_⟩
  · rw [← lift]
    exact outputPairs.2.trans (cutPairs.2.trans ((congrArg
      (fun a => (pSource a).outgoingPhasePair expanded.1) site).trans serial))
  · change Function.update expanded.2 deletion.site.atom time original = time
    rw [site, Function.update_self]

variable {source target : MoleculeData} (deletion : ODeletion source target)

local notation "S" => Finset.univ.erase deletion.site.atom
local notation "A" => MoleculeData.incidence
  (generalCutOutputData source deletion.sourceWellFormed S true)
local notation "B" => MoleculeData.incidence
  (generalCutOutputData source deletion.sourceWellFormed S false)
local notation "Extra" => {edge : target.incidence.Edge //
  (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
    target.incidence.edgeForm edge = EdgeForm.emptyEnd}

/-- Actual C2202 geometry and its constructed source-family lift supply the
native decoder identity. The caller obtains these finite witnesses ONCE;
there is no source, phase, fixed-parameter or clock-alignment hypothesis.
Both orientations use the SAME original incoming pair and signed time.
All Extra parameters share the same own-source AE event. -/
theorem ae_actual_fixed_state_native_decoders
    (atom : (B).Atom) (pB : (B).Definition73AtomBranchPresentationFamily)
    (one : (B).atomCount = 1) (onlyAtom : ∀ other : (B).Atom, other = atom)
    (bottomShape : ∀ edge : (B).Edge, (B).IsBottomEnd edge ↔
      edge = (pB atom).bottomEdgeAtSlot 0 ∨ edge = (pB atom).bottomEdgeAtSlot 1)
    (pSource : source.incidence.Definition73AtomBranchPresentationFamily)
    (lift : generalCutOutputBranchPresentationFamily source deletion.sourceWellFormed S false
      (generalCutOriginalBranchPresentationFamily deletion.sourceWellFormed.linePathWellFormed
        deletion.sourceWellFormed.parentAcyclic S pSource) atom = pB atom)
    {d : ℕ} (scheduleA : (A).Definition73AtomLinearization)
    (pA : (A).Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    ∀ᵐ state ∂scheduleA.definition73ScheduledRegularJointMeasure (d := d) pA epsilon,
      ∀ (extra : Extra → PhasePoint d) (time : ℝ),
      let expanded := zeroExpansion deletion (deletedWholeStateEquiv deletion d (state, extra))
      let restored := (expanded.1, Function.update expanded.2 deletion.site.atom time)
      let fixedState := generalCutOutputState source deletion.sourceWellFormed S false
        (generalCutOriginalState deletion.sourceWellFormed.linePathWellFormed
          deletion.sourceWellFormed.parentAcyclic S restored)
      let pair := (pSource deletion.site.atom).incomingPhasePair expanded.1
      let path := (generalCutOutputData_wellFormed source deletion.sourceWellFormed S false).linePathWellFormed
      let schedule := (generalCutOutputData_wellFormed source deletion.sourceWellFormed S false).parentAcyclic.definition73AtomLinearization
      let index : Fin (B).atomCount := ⟨0, by omega⟩
      let owners := actualBottomOwnerPair schedule pB index
      let top := (topSplit path).symm
        ((fun edge : FixedTopEdge B => fixedState.1 edge.1.val),
          fun _ : ComplementTopLine path => pair.2)
      (pB atom).incomingPhasePair fixedState.1 = pair ∧
      (pB atom).outgoingPhasePair fixedState.1 = pair ∧
      fixedState.2 atom = time ∧
      generalCutOutputState source deletion.sourceWellFormed S true
          (generalCutOriginalState deletion.sourceWellFormed.linePathWellFormed
            deletion.sourceWellFormed.parentAcyclic S restored) = state ∧
      ((∀ edge : (B).Edge, edge ∈ (B).fixedEndEdges ↔
          edge = (pB atom).bottomEdgeAtSlot 0) →
        (pB atom).updateAllEdgePhaseTimeState
          (definition73BottomSeed ((bottomSplit d B).symm
            (fixedBottomReader fixedState, fun _ : ComplementBottomEdge B => pair.2)))
          (pair, time) = fixedState) ∧
      terminalRawChart schedule path pB index one.symm
        (definition73GrowingHistoryAppend 0
          (backwardZeroHistory path
            (Function.update (Function.update top owners.1 pair.1) owners.2 pair.2),
            (pair, time))) = fixedState := by
  filter_upwards [scheduleA.ae_definition73ScheduledRegularJointMeasure_contact
    (generalCutOutputData_wellFormed source deletion.sourceWellFormed S true).linePathWellFormed
    pA epsilon] with state regular
  intro extra time expanded restored fixedState pair path schedule index owners top
  obtain ⟨incoming, outgoing, clock⟩ :=
    actual_fixed_pairs deletion atom pB pSource lift pA epsilon state extra time regular
  change (pB atom).incomingPhasePair fixedState.1 = pair at incoming
  change (pB atom).outgoingPhasePair fixedState.1 = pair at outgoing
  change fixedState.2 atom = time at clock
  have overlap : (pB atom).outgoingPhasePair fixedState.1 =
      (pB atom).incomingPhasePair fixedState.1 := outgoing.trans incoming.symm
  have freeRead := free_readback_of_regular_extra deletion pA epsilon state extra regular
  change generalCutOutputState source deletion.sourceWellFormed S true
    (generalCutOriginalState deletion.sourceWellFormed.linePathWellFormed
      deletion.sourceWellFormed.parentAcyclic S expanded) = state at freeRead
  have kept := free_reader_and_fixed_phase_update_deleted_clock deletion expanded time
  have noEmpty (edge : (B).Edge) : (B).edgeForm edge ≠ .emptyEnd := by
    intro empty
    let whole := generalCutOutputEdgeEquiv source deletion.sourceWellFormed S false edge
    have wholeEmpty : (generalCutData source deletion.sourceWellFormed S).incidence.edgeForm
        whole.val = .emptyEnd :=
      (generalCutOutputEdgeEquiv_edgeForm source deletion.sourceWellFormed S false edge).trans empty
    exact (of_decide_eq_false whole.property)
      (generalCutEdgeFree_of_emptyEnd source deletion.sourceWellFormed S whole.val wholeEmpty)
  refine ⟨incoming, outgoing, clock, kept.1.trans freeRead, ?_, ?_⟩
  · intro fixedShape
    have decoded := bottom_native_decode path pB atom onlyAtom bottomShape fixedShape fixedState overlap
    simpa only [incoming, clock] using decoded
  · have decoded := top_native_decode path schedule pB one atom onlyAtom noEmpty fixedState overlap
    simpa only [incoming, clock] using decoded

end

end Boltzmann.Molecule.ActualNormalThreeNativeState
