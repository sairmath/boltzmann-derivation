module

public import Boltzmann.Molecule.ActualNormalThreeNativeState
public import Boltzmann.Molecule.Definition91ActualTwoFixedBottomSource
public import Boltzmann.Molecule.Definition91ActualTwoFixedTopSource
public import Boltzmann.Molecule.Definition814GeneralCutRawStateRecovery
public import Boltzmann.Molecule.Definition73RegularConstructionChoiceIndependence

/-!
# Actual same-side elementary-two O source insertion

Paper Proposition 8.14, Remark 8.15 and Proposition 9.1(1), printed
pages 72--76. THIS co-singleton fixed output is elementary two, and its
fixed ends are exactly its bottom ends or exactly its top ends. The actual
orientation is retained. The original full source is the actual free source
followed by the independent retained-side native kernel at its copied tuple.
The complete original Q is evaluated by recoverOriginalCutPair.

No conditional source, alignment, kernel-mass or all-fixed-fiber premise is
supplied. The elementary-two producer removes Extra internally. All original
free empty components and all signed clocks remain. This is one actual node,
not an arbitrary mixed word.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSameSideTwoNativeSource

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchoredIntegral
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.Definition73AtomBranchPresentation
open ActualDeletedComplementSource ActualODeletionZeroExpansion
open ReviewerP814MixedTwoClockSource ReviewerP814MixedTwoNativeInsertion
open ReviewerP814MixedTwoAnchorReadback
open ActualNormalThreeNativeState ActualComplementCopiedFixed
open GeneralCutRawStateRecovery GeneralCutOutputKernelComposition
open RetainedFixedBottomDisintegration RetainedFixedTopDisintegration
open BackwardPrefixBase BackwardPrefixSuccessor TerminalFixedTopRawSurface
open LiveLineJointReversal OverlapClockKernel
open scoped ENNReal ProbabilityTheory

noncomputable section
attribute [local instance] Classical.propDecidable Fintype.ofFinite

private theorem bottom_decode {M : RawIncidence} {d : ℕ}
    (path : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) (atom : M.Atom)
    (onlyAtom : ∀ other : M.Atom, other = atom)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (serial : (p atom).outgoingPhasePair state.1 = (p atom).incomingPhasePair state.1) :
    (p atom).updateAllEdgePhaseTimeState
        (definition73BottomSeed (definition73BottomEndPhaseRestriction state.1))
        ((p atom).incomingPhasePair state.1, state.2 atom) = state := by
  apply (definition73AtomOutputHistoryMeasurableEquiv path p).injective
  rw [definition73AtomOutputHistoryMeasurableEquiv_update,
    definition73AtomOutputHistoryMeasurableEquiv_apply]
  apply Prod.ext
  · exact definition73BottomEndPhaseRestriction_bottomSeed _
  · funext other
    rw [onlyAtom other]
    simp only [Function.update_self,
      definition73AtomOutputHistoryMeasurableEquiv_apply, kernelOutputCoordinates]
    exact Prod.ext serial.symm rfl

private theorem regular_overlap_clock {d : ℕ} (epsilon : ℝ)
    (pair : PhasePoint d × PhasePoint d)
    {F : ℝ × (PhasePoint d × PhasePoint d) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ output, F output ∂definition73RegularContactKernel d .O (epsilon, pair)) =
      ∫⁻ time, F (time, pair) ∂overlapClockKernel d (epsilon, pair) := by
  have hClock : Measurable (fun time : ℝ => F (time, pair)) :=
    hF.comp (measurable_id.prodMk measurable_const)
  rw [lintegral_definition73RegularContactKernel .O epsilon pair hF,
    lintegral_overlapClockKernel epsilon pair hClock]
  apply lintegral_congr
  intro time
  rw [lintegral_definition73FluxVectorKernel]
  rfl

variable {source target : MoleculeData} (deletion : ODeletion source target)

local notation "S" => Finset.univ.erase deletion.site.atom
local notation "A" => MoleculeData.incidence
  (generalCutOutputData source deletion.sourceWellFormed S true)
local notation "B" => MoleculeData.incidence
  (generalCutOutputData source deletion.sourceWellFormed S false)

/-- THIS actual same-side elementary-two cut consumes its genuine original
source. The honest bottom/top geometric branch is the only orientation input;
the one-atom family, lift, O-kind and actual copied boundary are constructed.
All choices precede dimension, epsilon and the complete original measurable Q. -/
theorem exists_original_eq_free_native
    (full : source.IsFull) (shape : (B).PieceIsTwo Finset.univ Finset.univ)
    (sameSide : (∀ edge : (B).Edge, edge ∈ (B).fixedEndEdges ↔ (B).IsBottomEnd edge) ∨
      (∀ edge : (B).Edge, edge ∈ (B).fixedEndEdges ↔ (B).IsTopEnd edge))
    (schedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (scheduleA : (A).Definition73AtomLinearization)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (pA : (A).Definition73AtomBranchPresentationFamily) :
    ∃ (atom : (B).Atom) (pB : (B).Definition73AtomBranchPresentationFamily)
      (pSource : source.incidence.Definition73AtomBranchPresentationFamily) (side : Side),
      (B).atomCount = 1 ∧ (B).atomKind atom = .O ∧
      generalCutOutputBranchPresentationFamily source deletion.sourceWellFormed S false
        (generalCutOriginalBranchPresentationFamily deletion.sourceWellFormed.linePathWellFormed
          deletion.sourceWellFormed.parentAcyclic S pSource) atom = pB atom ∧
      (∀ edge : (B).Edge, edge ∈ (B).fixedEndEdges ↔
        match side with
        | .bottom => (B).IsBottomEnd edge
        | .top => (B).IsTopEnd edge) ∧
      ∀ (d : ℕ) (epsilon : ℝ)
        (Q : Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞),
        Measurable Q →
        let wfB := generalCutOutputData_wellFormed source deletion.sourceWellFormed S false
        let scheduleB := wfB.parentAcyclic.definition73AtomLinearization
        let copied := fun state : Definition73AllEdgeRealAssociatedVariables d A =>
          generalCutOutputFixedParameters source deletion.sourceWellFormed S d false
            (generalCutAnchoredParameters source deletion.sourceWellFormed S d
              (full_original_fixed source full d)
              (definition73RestrictStarPhase d A state.1, state.2))
        (∫⁻ state, Q state
          ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
          ∫⁻ state, ∫⁻ next,
            Q (recoverOriginalCutPair source deletion.sourceWellFormed S d (state, next))
            ∂(match side with
              | .bottom => retainedFixedBottomKernel scheduleB pB epsilon
                  (fun edge : FixedBottomEdge B => copied state ⟨edge.1.val, edge.property⟩)
              | .top => retainedFixedTopKernel scheduleB wfB.linePathWellFormed pB epsilon
                  (fun edge : FixedTopEdge B => copied state ⟨edge.1.val, edge.property⟩))
            ∂scheduleA.definition73ScheduledRegularJointMeasure pA epsilon := by
  let wf := generalCutOutputData_wellFormed source deletion.sourceWellFormed S false
  have shapeData := shape
  obtain ⟨atom, allAtoms, _atAtom⟩ := shapeData
  have onlyAtom (other : (B).Atom) : other = atom := by
    have member := Finset.mem_univ other
    rw [allAtoms] at member
    exact Finset.mem_singleton.mp member
  have cardinal : Fintype.card (B).Atom = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨atom, onlyAtom⟩
  have one : (B).atomCount = 1 := by
    simpa only [Identity.card] using cardinal
  have kind : (B).atomKind atom = .O := by
    have read := generalCutOutput_atomKind source deletion.sourceWellFormed S false atom
    change (B).atomKind atom = source.incidence.atomKind
      (generalCutOutputAtomEquiv source deletion.sourceWellFormed S false atom).val at read
    rw [fixed_atom_is_deleted_site deletion atom, deletion.site.isO] at read
    exact read
  let pB := wf.definition73AtomBranchPresentationFamily
  have noEmpty := fixed_output_no_empty source deletion.sourceWellFormed S
  have bottomShape (edge : (B).Edge) : (B).IsBottomEnd edge ↔
      edge = (pB atom).bottomEdgeAtSlot 0 ∨ edge = (pB atom).bottomEdgeAtSlot 1 :=
    OrientedTwoAtomCutCarriers.single_atom_bottom_shape wf.linePathWellFormed
      wf.parentAcyclic atom onlyAtom noEmpty (pB atom) edge
  obtain ⟨pSource, lift⟩ := exists_source_family_lifting_fixed_presentation
    source deletion.sourceWellFormed S atom (pB atom)
  obtain ⟨side, fixedSide⟩ : ∃ side : Side,
      ∀ edge : (B).Edge, edge ∈ (B).fixedEndEdges ↔
        match side with
        | .bottom => (B).IsBottomEnd edge
        | .top => (B).IsTopEnd edge := by
    rcases sameSide with bottom | top
    · exact ⟨.bottom, bottom⟩
    · exact ⟨.top, top⟩
  refine ⟨atom, pB, pSource, side, one, kind, lift, fixedSide, ?_⟩
  intro d epsilon Q hQ wfB scheduleB copied
  let expanded := fun state : Definition73AllEdgeRealAssociatedVariables d A =>
    zeroExpansion deletion (deletedWholeStateEquiv deletion d (state, fun _ => 0))
  let restored := fun (state : Definition73AllEdgeRealAssociatedVariables d A) (time : ℝ) =>
    ((expanded state).1, Function.update (expanded state).2 deletion.site.atom time)
  have sourceLaw : (∫⁻ state, Q state
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ state, ∫⁻ time, Q (restored state time)
        ∂overlapClockKernel d
          (epsilon, (pSource deletion.site.atom).incomingPhasePair (expanded state).1)
        ∂scheduleA.definition73ScheduledRegularJointMeasure pA epsilon := by
    rw [schedule.definition73ScheduledRegularJointMeasure_eq_of_choices schedule
      deletion.sourceWellFormed.linePathWellFormed presentations pSource epsilon]
    exact lintegral_original_eq_complement_time deletion shape schedule targetSchedule
      scheduleA pSource targetPresentations pA epsilon hQ
  apply sourceLaw.trans
  apply lintegral_congr_ae
  filter_upwards [ae_actual_fixed_state_native_decoders deletion atom pB one onlyAtom
      bottomShape pSource lift scheduleA pA epsilon,
    ae_copied_fixed_tuple_all_extra_restored_clock deletion full scheduleA pA epsilon]
    with state stateLaws copiedLaws
  let pair := (pSource deletion.site.atom).incomingPhasePair (expanded state).1
  let N := fun time : ℝ => generalCutOutputState source deletion.sourceWellFormed S false
    (generalCutOriginalState deletion.sourceWellFormed.linePathWellFormed
      deletion.sourceWellFormed.parentAcyclic S (restored state time))
  have incoming (time : ℝ) : (pB atom).incomingPhasePair (N time).1 = pair :=
    (stateLaws (fun _ => 0) time).1
  have outgoing (time : ℝ) : (pB atom).outgoingPhasePair (N time).1 = pair :=
    (stateLaws (fun _ => 0) time).2.1
  have clock (time : ℝ) : (N time).2 atom = time :=
    (stateLaws (fun _ => 0) time).2.2.1
  have fixedRead (time : ℝ) :
      copied state = definition73RestrictFixedPhase d B (N time).1 :=
    (copiedLaws (fun _ => 0) time).2
  have recovered (time : ℝ) :
      recoverOriginalCutPair source deletion.sourceWellFormed S d (state, N time) =
        restored state time := by
    have read := recoverOriginalCutPair_read source deletion.sourceWellFormed S d
      (restored state time)
    have freeRead := (stateLaws (fun _ => 0) time).2.2.2.1
    change recoverOriginalCutPair source deletion.sourceWellFormed S d
      (generalCutOutputState source deletion.sourceWellFormed S true
        (generalCutOriginalState deletion.sourceWellFormed.linePathWellFormed
          deletion.sourceWellFormed.parentAcyclic S (restored state time)), N time) =
      restored state time at read
    rw [freeRead] at read
    exact read
  let F := fun next : Definition73AllEdgeRealAssociatedVariables d B =>
    Q (recoverOriginalCutPair source deletion.sourceWellFormed S d (state, next))
  have hF : Measurable F := hQ.comp
    ((measurable_recoverOriginalCutPair source deletion.sourceWellFormed S d).comp
      (measurable_const.prodMk measurable_id))
  symm
  cases side with
  | bottom =>
      let index : Fin (B).atomCount := Fin.cast one.symm (0 : Fin 1)
      have atAtom : scheduleB.atomAt index = atom := onlyAtom _
      let boundary : FixedBottomPhase d B :=
        fun edge => copied state ⟨edge.1.val, edge.property⟩
      let bottom : Definition73BottomEndPhaseConfiguration d B :=
        fun edge => boundary ⟨edge, (fixedSide edge.val).mpr edge.property⟩
      let seed := definition73BottomSeed bottom
      have bottomRead (time : ℝ) : bottom = definition73BottomEndPhaseRestriction (N time).1 := by
        funext edge
        exact congrArg (fun parameters => parameters
          ⟨edge.val, (fixedSide edge.val).mpr edge.property⟩) (fixedRead time)
      have seedRead : (pB atom).incomingPhasePair seed.1 = pair := by
        calc
          _ = (pB atom).incomingPhasePair (N 0).1 := by
            dsimp only [seed]
            rw [bottomRead 0]
            apply Prod.ext
            · exact definition73BottomSeed_bottom _
                ⟨(pB atom).bottomEdgeAtSlot 0, (bottomShape _).mpr (Or.inl rfl)⟩
            · exact definition73BottomSeed_bottom _
                ⟨(pB atom).bottomEdgeAtSlot 1, (bottomShape _).mpr (Or.inr rfl)⟩
          _ = pair := incoming 0
      have native := ActualTwoFixedBottomSource.lintegral_retainedFixedBottomKernel_eq_local
        scheduleB pB one fixedSide epsilon boundary hF
      change (∫⁻ next, F next ∂retainedFixedBottomKernel scheduleB pB epsilon boundary) =
        ∫⁻ output, F ((pB (scheduleB.atomAt index)).updateAllEdgePhaseTimeState seed output)
          ∂definition73PhaseTimeRegularContactKernel d ((B).atomKind (scheduleB.atomAt index))
            (epsilon, (pB (scheduleB.atomAt index)).incomingPhasePair seed.1) at native
      rw [atAtom, kind, seedRead] at native
      apply native.trans
      have hUpdate : Measurable (fun output : Definition73LocalPhaseTimeOutput d =>
          F ((pB atom).updateAllEdgePhaseTimeState seed output)) :=
        hF.comp ((pB atom).measurable_updateAllEdgePhaseTimeState.comp
          (measurable_const.prodMk measurable_id))
      rw [phaseTimeRegularOverlap_eq_map_clock,
        lintegral_map hUpdate
          (show Measurable (fun time : ℝ => (pair, time)) from
            measurable_const.prodMk measurable_id)]
      apply lintegral_congr
      intro time
      have decoded := bottom_decode wfB.linePathWellFormed pB atom onlyAtom
        (N time) ((outgoing time).trans (incoming time).symm)
      rw [← bottomRead time, incoming time, clock time] at decoded
      exact congrArg Q ((congrArg
        (fun next => recoverOriginalCutPair source deletion.sourceWellFormed S d (state, next))
        decoded).trans (recovered time))
  | top =>
      let index : Fin (B).atomCount := ⟨0, by omega⟩
      have atAtom : scheduleB.atomAt index = atom := onlyAtom _
      have last : index.val + 1 = (B).atomCount := by dsimp only [index]; omega
      have kindAt : (B).atomKind (scheduleB.atomAt index) = .O :=
        (congrArg (B).atomKind atAtom).trans kind
      have allTop (edge : (B).TopEnd) : edge.val ∈ (B).fixedEndEdges :=
        (fixedSide edge.val).mpr edge.property
      let boundary : FixedTopPhase d B :=
        fun edge => copied state ⟨edge.1.val, edge.property⟩
      let top := ActualTwoFixedTopSource.originalTopFromFixed wfB.linePathWellFormed allTop boundary
      let owners := actualBottomOwnerPair scheduleB pB index
      have boundaryRead (time : ℝ) : boundary = fixedTopReader (N time) := by
        funext edge
        exact congrArg (fun parameters => parameters ⟨edge.1.val, edge.property⟩) (fixedRead time)
      have topRead (time : ℝ) :
          (topSplit wfB.linePathWellFormed).symm
            (fixedTopReader (N time), fun _ => pair.2) = top := by
        apply (topSplit wfB.linePathWellFormed).injective
        rw [MeasurableEquiv.apply_symm_apply, topSplit_apply]
        apply Prod.ext
        · funext edge
          change (N time).1 edge.1.val = boundary
            ⟨wfB.linePathWellFormed.lineEnds.topEndOf ((B).lineOfEdge edge.1.val), allTop _⟩
          rw [boundaryRead time]
          change (N time).1 edge.1.val = (N time).1
            (wfB.linePathWellFormed.lineEnds.topEndOf ((B).lineOfEdge edge.1.val)).val
          rw [wfB.linePathWellFormed.lineEnds.topEndOf_lineOfEdge edge.1]
        · funext line
          exact False.elim (line.property (allTop _))
      have topPair : actualTopOutputPair scheduleB pB index top = pair := by
        have first := terminal_topFirst_eq_originalTop scheduleB wfB.linePathWellFormed pB index last
        have second := terminal_topSecond_eq_originalTop scheduleB wfB.linePathWellFormed pB index last
        calc
          _ = (pB (scheduleB.atomAt index)).outgoingPhasePair (N 0).1 := by
            apply Prod.ext
            · change boundary ⟨wfB.linePathWellFormed.lineEnds.topEndOf owners.1, allTop _⟩ = _
              rw [boundaryRead 0]
              exact congrArg (N 0).1 first.symm
            · change boundary ⟨wfB.linePathWellFormed.lineEnds.topEndOf owners.2, allTop _⟩ = _
              rw [boundaryRead 0]
              exact congrArg (N 0).1 second.symm
          _ = pair := by rw [atAtom]; exact outgoing 0
      let decode := fun step : ℝ × Definition73LinePhaseConfiguration d B =>
        terminalRawChart scheduleB wfB.linePathWellFormed pB index one.symm
          (definition73GrowingHistoryAppend 0
            (backwardZeroHistory wfB.linePathWellFormed step.2, (pair, step.1)))
      have hDecode : Measurable decode :=
        (terminalRawChart scheduleB wfB.linePathWellFormed pB index one.symm).measurable.comp
          ((measurable_definition73GrowingHistoryAppend (d := d) (M := B) 0).comp
            (((measurable_backwardZeroHistory wfB.linePathWellFormed).comp measurable_snd).prodMk
              (measurable_const.prodMk measurable_fst)))
      have native := ActualTwoFixedTopSource.lintegral_retainedFixedTopKernel_eq_local
        scheduleB wfB.linePathWellFormed pB one allTop epsilon boundary hF
      dsimp only at native
      change (∫⁻ next, F next
          ∂retainedFixedTopKernel scheduleB wfB.linePathWellFormed pB epsilon boundary) =
        ∫⁻ step, F (terminalRawChart scheduleB wfB.linePathWellFormed pB index one.symm
          (definition73GrowingHistoryAppend 0
            (backwardZeroHistory wfB.linePathWellFormed step.2,
              (actualTopOutputPair scheduleB pB index top, step.1))))
          ∂actualReverseLiveKernel scheduleB wfB.linePathWellFormed pB index epsilon top at native
      rw [topPair] at native
      have hUpdate : Measurable (fun output : ℝ × (PhasePoint d × PhasePoint d) =>
          (output.1, Function.update (Function.update top owners.1 output.2.1)
            owners.2 output.2.2)) :=
        measurable_fst.prodMk (measurable_update'.comp
          ((measurable_update'.comp (measurable_const.prodMk measurable_snd.fst)).prodMk
            measurable_snd.snd))
      rw [actualReverseLiveKernel_of_O scheduleB wfB.linePathWellFormed pB index epsilon kindAt,
        forwardLiveLineKernel_apply] at native
      change (∫⁻ next, F next
          ∂retainedFixedTopKernel scheduleB wfB.linePathWellFormed pB epsilon boundary) =
        ∫⁻ step, (F ∘ decode) step
          ∂(definition73RegularContactKernel d .O
            (epsilon, actualTopOutputPair scheduleB pB index top)).map
            (fun output => (output.1,
              Function.update (Function.update top owners.1 output.2.1) owners.2 output.2.2))
        at native
      rw [lintegral_map (hF.comp hDecode) hUpdate] at native
      change (∫⁻ next, F next
          ∂retainedFixedTopKernel scheduleB wfB.linePathWellFormed pB epsilon boundary) =
        ∫⁻ output, F (decode (output.1,
          Function.update (Function.update top owners.1 output.2.1) owners.2 output.2.2))
          ∂definition73RegularContactKernel d .O
            (epsilon, actualTopOutputPair scheduleB pB index top) at native
      rw [topPair] at native
      apply native.trans
      have hRegularTest : Measurable (fun output : ℝ × (PhasePoint d × PhasePoint d) =>
          F (decode (output.1,
            Function.update (Function.update top owners.1 output.2.1) owners.2 output.2.2))) :=
        (hF.comp hDecode).comp hUpdate
      rw [regular_overlap_clock epsilon pair hRegularTest]
      apply lintegral_congr
      intro time
      have decoded := (stateLaws (fun _ => 0) time).2.2.2.2.2
      change terminalRawChart scheduleB wfB.linePathWellFormed pB index one.symm
        (definition73GrowingHistoryAppend 0
          (backwardZeroHistory wfB.linePathWellFormed
            (Function.update (Function.update
              ((topSplit wfB.linePathWellFormed).symm
                (fixedTopReader (N time), fun _ => pair.2)) owners.1 pair.1) owners.2 pair.2),
            (pair, time))) = N time at decoded
      rw [topRead time] at decoded
      exact congrArg Q ((congrArg
        (fun next => recoverOriginalCutPair source deletion.sourceWellFormed S d (state, next))
        decoded).trans (recovered time))

end

end Boltzmann.Molecule.ActualSameSideTwoNativeSource
