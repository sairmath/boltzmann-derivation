module

public import Boltzmann.Molecule.ActualNormalThreeNativeState
public import Boltzmann.Molecule.ActualNormalThreeFixedFirst
public import Boltzmann.Molecule.ActualNormalThreeClockSource
public import Boltzmann.Molecule.Definition814GeneralCutRawStateRecovery
public import Boltzmann.Molecule.Definition73RegularConstructionChoiceIndependence

/-!
# Actual normal-three source insertion into the native fixed child

Choose the genuine fixed-first family and its original lift once, before
dimension, epsilon and the complete original test. The actual free-source
law and literal partner phase/clock are identified with the independently
constructed retained-bottom or retained-top kernel, at the SAME copied-fixed
tuple. Complete state recovery is consumed here, not left as a matching
premise. The O top clock is unchanged; no fiber is normalized to mass one.
This is the co-singleton normal-three node, not an arbitrary remaining word.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNormalThreeNativeSource

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors MoleculeData.GeneralCutOutputCarriers
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchoredIntegral
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open ActualDeletedComplementSource ActualODeletionZeroExpansion
open ActualNormalThreeClockSource ActualNormalThreeFixedFamily
open ActualNormalThreeFixedFirst ActualNormalThreeNativeState ActualComplementCopiedFixed
open ReviewerP814MixedTwoAnchorReadback ReviewerP814MixedTwoNativeInsertion
open GeneralCutRawStateRecovery GeneralCutOutputKernelComposition
open RetainedFixedBottomDisintegration RetainedFixedTopDisintegration
open BackwardPrefixBase BackwardPrefixSuccessor TerminalFixedTopRawSurface
open OverlapClockKernel
open scoped ENNReal ProbabilityTheory

noncomputable section
attribute [local instance] Classical.propDecidable Fintype.ofFinite

private theorem lintegral_regular_overlap_clock {d : ℕ} (epsilon : ℝ)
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

private theorem phase_clock_swap {X : Type*} [MeasurableSpace X] {d : ℕ}
    (mu : Measure X) [SFinite mu] (epsilon : ℝ) (anchor : X → PhasePoint d)
    (ha : Measurable anchor) (F : (PhasePoint d × X) × ℝ → ℝ≥0∞)
    (hF : Measurable F) :
    (∫⁻ phase : PhasePoint d, ∫⁻ state, ∫⁻ time, F ((phase, state), time)
      ∂overlapClockKernel d (epsilon, (anchor state, phase)) ∂mu ∂volume) =
      ∫⁻ state, ∫⁻ phase : PhasePoint d, ∫⁻ time, F ((phase, state), time)
        ∂overlapClockKernel d (epsilon, (anchor state, phase)) ∂volume ∂mu := by
  let K : Kernel (PhasePoint d × X) ℝ := (overlapClockKernel d).comap
    (fun input => (epsilon, (anchor input.2, input.1)))
    (measurable_const.prodMk ((ha.comp measurable_snd).prodMk measurable_fst))
  letI := isSFiniteKernel_overlapClockKernel d
  letI : IsSFiniteKernel K := by dsimp only [K]; infer_instance
  have hi : Measurable (fun input : PhasePoint d × X =>
      ∫⁻ time, F (input, time)
        ∂overlapClockKernel d (epsilon, (anchor input.2, input.1))) := by
    simpa only [K, Kernel.comap_apply] using hF.lintegral_kernel_prod_right' (κ := K)
  exact lintegral_lintegral_swap hi.aemeasurable

private theorem measurable_restored {source target : MoleculeData} {d : ℕ}
    (deletion : ODeletion source target) :
    Measurable (fun input :
      (PhasePoint d × Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true).incidence) × ℝ =>
      let expanded := zeroExpansion deletion
        (deletedWholeStateEquiv deletion d (input.1.2, fun _ => input.1.1))
      (expanded.1, Function.update expanded.2 deletion.site.atom input.2)) := by
  have copies : Measurable (fun input :
      (PhasePoint d × Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true).incidence) × ℝ =>
      fun _ : {edge : target.incidence.Edge //
        (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
          target.incidence.edgeForm edge = .emptyEnd} => input.1.1) :=
    measurable_pi_lambda _ fun _ => measurable_fst.fst
  have expanded := (measurable_zeroExpansion (d := d) deletion).comp
    ((deletedWholeStateEquiv deletion d).measurable.comp
      (measurable_fst.snd.prodMk copies))
  exact expanded.fst.prodMk (measurable_update'.comp (expanded.snd.prodMk measurable_snd))

variable {source target : MoleculeData} (deletion : ODeletion source target)

local notation "S" => Finset.univ.erase deletion.site.atom
local notation "A" => MoleculeData.incidence
  (generalCutOutputData source deletion.sourceWellFormed S true)
local notation "B" => MoleculeData.incidence
  (generalCutOutputData source deletion.sourceWellFormed S false)

/-- The original full source equals its ACTUAL complement-free source followed
by the independently defined native normal-three fixed-child kernel. The
boundary is exactly the Definition 8.12 copied tuple, and the SAME complete
original Q is evaluated by the existing actual cut-pair recovery. Geometry is
chosen before all analytic parameters; no source or matching premise occurs. -/
theorem exists_original_eq_free_native
    (full : source.IsFull) (shape : (B).PieceIsThree Finset.univ Finset.univ)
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
      (∀ edge : (B).Edge, edge ∈ (B).fixedEndEdges ↔ edge =
        match side with
        | .bottom => (pB atom).bottomEdgeAtSlot 0
        | .top => (pB atom).topEdgeAtSlot 0) ∧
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
  obtain ⟨atom, _port, pB, one, onlyAtom, _original, kind, _atAtom,
    _fixedPort, _uniquePort, oriented, bottomShape, topShape⟩ :=
    exists_fixed_family_and_carriers deletion shape
  obtain ⟨pSource, lift⟩ := exists_source_family_lifting_fixed_presentation
    source deletion.sourceWellFormed S atom (pB atom)
  obtain ⟨side, fixedShape⟩ : ∃ side : Side,
      ∀ edge : (B).Edge, edge ∈ (B).fixedEndEdges ↔ edge =
        match side with
        | .bottom => (pB atom).bottomEdgeAtSlot 0
        | .top => (pB atom).topEdgeAtSlot 0 := by
    rcases oriented with top | bottom
    · exact ⟨.top, top.2.2⟩
    · exact ⟨.bottom, bottom.2.2⟩
  have fixedFirst : (B).edgeForm ((pB atom).bottomEdgeAtSlot 0) = .nonemptyEnd .fixed ∨
      (B).edgeForm ((pB atom).topEdgeAtSlot 0) = .nonemptyEnd .fixed := by
    cases side with
    | bottom => exact Or.inl (((B).mem_fixedEndEdges _).mp ((fixedShape _).mpr rfl))
    | top => exact Or.inr (((B).mem_fixedEndEdges _).mp ((fixedShape _).mpr rfl))
  obtain ⟨_anchor, _partner, old, _replacements, _empty, _nonempty,
    _oldRead, _firstMap, _secondMap, pairRead⟩ :=
    exists_fixed_first_incoming_pair deletion shape atom (pB atom) pSource lift fixedFirst
  refine ⟨atom, pB, pSource, side, one, kind, lift, fixedShape, ?_⟩
  intro d epsilon Q hQ wfB scheduleB copied
  let mu : Measure (Definition73AllEdgeRealAssociatedVariables d A) :=
    scheduleA.definition73ScheduledRegularJointMeasure pA epsilon
  letI : SFinite mu := scheduleA.sFinite_definition73ScheduledRegularJointMeasure pA epsilon
  let expanded := fun (phase : PhasePoint d)
      (state : Definition73AllEdgeRealAssociatedVariables d A) =>
    zeroExpansion deletion (deletedWholeStateEquiv deletion d (state, fun _ => phase))
  let restored := fun (phase : PhasePoint d)
      (state : Definition73AllEdgeRealAssociatedVariables d A) (time : ℝ) =>
    ((expanded phase state).1,
      Function.update (expanded phase state).2 deletion.site.atom time)
  have htest : Measurable (fun input :
      (PhasePoint d × Definition73AllEdgeRealAssociatedVariables d A) × ℝ =>
      Q (restored input.1.1 input.1.2 input.2)) :=
    hQ.comp (measurable_restored deletion)
  have sourceLaw :
      (∫⁻ state, Q state
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ state, ∫⁻ phase : PhasePoint d, ∫⁻ time, Q (restored phase state time)
        ∂overlapClockKernel d (epsilon, (state.1 old, phase)) ∂volume ∂mu := by
    rw [schedule.definition73ScheduledRegularJointMeasure_eq_of_choices schedule
      deletion.sourceWellFormed.linePathWellFormed presentations pSource epsilon]
    calc
      _ = ∫⁻ phase : PhasePoint d, ∫⁻ state, ∫⁻ time, Q (restored phase state time)
          ∂overlapClockKernel d (epsilon,
            (pSource deletion.site.atom).incomingPhasePair (expanded phase state).1)
          ∂mu ∂volume :=
        lintegral_original_eq_one_phase_time deletion shape schedule targetSchedule
          scheduleA pSource targetPresentations pA epsilon hQ
      _ = ∫⁻ phase : PhasePoint d, ∫⁻ state, ∫⁻ time, Q (restored phase state time)
          ∂overlapClockKernel d (epsilon, (state.1 old, phase)) ∂mu ∂volume := by
        apply lintegral_congr
        intro phase
        apply lintegral_congr
        intro state
        rw [pairRead d state phase]
      _ = _ := phase_clock_swap mu epsilon (fun state => state.1 old)
        ((measurable_pi_apply old).comp measurable_fst) _ htest
  apply sourceLaw.trans
  apply lintegral_congr_ae
  filter_upwards [ae_actual_fixed_state_native_decoders deletion atom pB one onlyAtom
      bottomShape pSource lift scheduleA pA epsilon,
    ae_copied_fixed_tuple_all_extra_restored_clock deletion full scheduleA pA epsilon]
    with state stateLaws copiedLaws
  let N := fun (phase : PhasePoint d) (time : ℝ) =>
    generalCutOutputState source deletion.sourceWellFormed S false
      (generalCutOriginalState deletion.sourceWellFormed.linePathWellFormed
        deletion.sourceWellFormed.parentAcyclic S (restored phase state time))
  have inRead (phase : PhasePoint d) (time : ℝ) :
      (pB atom).incomingPhasePair (N phase time).1 = (state.1 old, phase) :=
    (stateLaws (fun _ => phase) time).1.trans (pairRead d state phase)
  have outRead (phase : PhasePoint d) (time : ℝ) :
      (pB atom).outgoingPhasePair (N phase time).1 = (state.1 old, phase) :=
    (stateLaws (fun _ => phase) time).2.1.trans (pairRead d state phase)
  have fixedRead (phase : PhasePoint d) (time : ℝ) :
      copied state = definition73RestrictFixedPhase d B (N phase time).1 :=
    (copiedLaws (fun _ => phase) time).2
  have recovered (phase : PhasePoint d) (time : ℝ) :
      recoverOriginalCutPair source deletion.sourceWellFormed S d (state, N phase time) =
        restored phase state time := by
    have read := recoverOriginalCutPair_read source deletion.sourceWellFormed S d
      (restored phase state time)
    have freeRead := (stateLaws (fun _ => phase) time).2.2.2.1
    change recoverOriginalCutPair source deletion.sourceWellFormed S d
      (generalCutOutputState source deletion.sourceWellFormed S true
        (generalCutOriginalState deletion.sourceWellFormed.linePathWellFormed
          deletion.sourceWellFormed.parentAcyclic S (restored phase state time)),
        N phase time) = restored phase state time at read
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
      have bottom : ∀ edge : (B).Edge, (B).IsBottomEnd edge ↔
          edge = (pB (scheduleB.atomAt index)).bottomEdgeAtSlot 0 ∨
          edge = (pB (scheduleB.atomAt index)).bottomEdgeAtSlot 1 := by
        rw [atAtom]
        exact bottomShape
      have fixed : ∀ edge : (B).Edge, edge ∈ (B).fixedEndEdges ↔
          edge = (pB (scheduleB.atomAt index)).bottomEdgeAtSlot 0 := by
        rw [atAtom]
        exact fixedShape
      let boundary : FixedBottomPhase d B :=
        fun edge => copied state ⟨edge.1.val, edge.property⟩
      let first : FixedBottomEdge B :=
        ⟨⟨(pB atom).bottomEdgeAtSlot 0, (bottomShape _).mpr (Or.inl rfl)⟩,
          (fixedShape _).mpr rfl⟩
      have boundaryRead (phase : PhasePoint d) (time : ℝ) :
          boundary = fixedBottomReader (N phase time) := by
        funext edge
        exact congrArg (fun parameters => parameters ⟨edge.1.val, edge.property⟩)
          (fixedRead phase time)
      have firstRead : boundary first = state.1 old := by
        rw [boundaryRead (0 : PhasePoint d) 0]
        exact congrArg Prod.fst (inRead 0 0)
      let seed := fun phase : PhasePoint d =>
        definition73BottomSeed ((bottomSplit d B).symm
          (boundary, fun _ : ComplementBottomEdge B => phase))
      have nativeLaw := ActualOneFixedBottomSource.lintegral_retainedFixedBottomKernel_eq_local
        scheduleB wfB.linePathWellFormed pB one bottom fixed epsilon boundary hF
      let nativeFirst : FixedBottomEdge B :=
        ⟨⟨(pB (scheduleB.atomAt index)).bottomEdgeAtSlot 0,
          (bottom _).mpr (Or.inl rfl)⟩, (fixed _).mpr rfl⟩
      have nativeFirstEq : nativeFirst = first := by
        apply Subtype.ext
        apply Subtype.ext
        exact congrArg (fun a => (pB a).bottomEdgeAtSlot 0) atAtom
      have nativeFirstRead : boundary nativeFirst = state.1 old :=
        (congrArg boundary nativeFirstEq).trans firstRead
      change (∫⁻ next, F next
          ∂retainedFixedBottomKernel scheduleB pB epsilon boundary) =
        ∫⁻ phase : PhasePoint d, ∫⁻ output,
          F ((pB (scheduleB.atomAt index)).updateAllEdgePhaseTimeState (seed phase) output)
          ∂definition73PhaseTimeRegularContactKernel d ((B).atomKind (scheduleB.atomAt index))
            (epsilon, (boundary nativeFirst, phase)) ∂volume at nativeLaw
      rw [nativeFirstRead, atAtom, kind] at nativeLaw
      have normalizedLaw : (∫⁻ next, F next
          ∂retainedFixedBottomKernel scheduleB pB epsilon boundary) =
          ∫⁻ phase : PhasePoint d, ∫⁻ output,
            F ((pB atom).updateAllEdgePhaseTimeState (seed phase) output)
            ∂definition73PhaseTimeRegularContactKernel d .O
              (epsilon, (state.1 old, phase)) ∂volume := by
        exact nativeLaw
      apply normalizedLaw.trans
      apply lintegral_congr
      intro phase
      have hUpdate : Measurable (fun output : Definition73LocalPhaseTimeOutput d =>
          F ((pB atom).updateAllEdgePhaseTimeState (seed phase) output)) :=
        hF.comp ((pB atom).measurable_updateAllEdgePhaseTimeState.comp
          (measurable_const.prodMk measurable_id))
      rw [phaseTimeRegularOverlap_eq_map_clock,
        lintegral_map hUpdate
          (show Measurable (fun time : ℝ => ((state.1 old, phase), time)) from
            measurable_const.prodMk measurable_id)]
      apply lintegral_congr
      intro time
      have decoded := (stateLaws (fun _ => phase) time).2.2.2.2.1 fixedShape
      rw [← boundaryRead phase time, pairRead d state phase] at decoded
      exact congrArg Q ((congrArg
        (fun next => recoverOriginalCutPair source deletion.sourceWellFormed S d (state, next))
        decoded).trans (recovered phase time))
  | top =>
      let index : Fin (B).atomCount := ⟨0, by omega⟩
      have atAtom : scheduleB.atomAt index = atom := onlyAtom _
      have topShape' : ∀ edge : (B).Edge, (B).IsTopEnd edge ↔
          edge = (pB (scheduleB.atomAt index)).topEdgeAtSlot 0 ∨
          edge = (pB (scheduleB.atomAt index)).topEdgeAtSlot 1 := by
        rw [atAtom]
        exact topShape
      have fixed : ∀ edge : (B).Edge, edge ∈ (B).fixedEndEdges ↔
          edge = (pB (scheduleB.atomAt index)).topEdgeAtSlot 0 := by
        rw [atAtom]
        exact fixedShape
      let boundary : FixedTopPhase d B :=
        fun edge => copied state ⟨edge.1.val, edge.property⟩
      let first : FixedTopEdge B :=
        ⟨⟨(pB atom).topEdgeAtSlot 0, (topShape _).mpr (Or.inl rfl)⟩,
          (fixedShape _).mpr rfl⟩
      let owners := actualBottomOwnerPair scheduleB pB index
      let top := fun phase : PhasePoint d =>
        (topSplit wfB.linePathWellFormed).symm
          (boundary, fun _ : ComplementTopLine wfB.linePathWellFormed => phase)
      let decode := fun (phase : PhasePoint d)
          (output : ℝ × (PhasePoint d × PhasePoint d)) =>
        terminalRawChart scheduleB wfB.linePathWellFormed pB index one.symm
          (definition73GrowingHistoryAppend 0
            (backwardZeroHistory wfB.linePathWellFormed
              (Function.update (Function.update (top phase)
                owners.1 output.2.1) owners.2 output.2.2),
              ((state.1 old, phase), output.1)))
      have boundaryRead (phase : PhasePoint d) (time : ℝ) :
          boundary = fixedTopReader (N phase time) := by
        funext edge
        exact congrArg (fun parameters => parameters ⟨edge.1.val, edge.property⟩)
          (fixedRead phase time)
      have firstRead : boundary first = state.1 old := by
        rw [boundaryRead (0 : PhasePoint d) 0]
        exact congrArg Prod.fst (outRead 0 0)
      have nativeLaw := ActualOneFixedTopSource.lintegral_retainedFixedTopKernel_eq_local
        scheduleB wfB.linePathWellFormed pB one topShape' fixed epsilon boundary hF
      let nativeFirst : FixedTopEdge B :=
        ⟨⟨(pB (scheduleB.atomAt index)).topEdgeAtSlot 0,
          (topShape' _).mpr (Or.inl rfl)⟩, (fixed _).mpr rfl⟩
      have nativeFirstEq : nativeFirst = first := by
        apply Subtype.ext
        apply Subtype.ext
        exact congrArg (fun a => (pB a).topEdgeAtSlot 0) atAtom
      have nativeFirstRead : boundary nativeFirst = state.1 old :=
        (congrArg boundary nativeFirstEq).trans firstRead
      have nativeFirstRead' : boundary
          ⟨⟨(pB (scheduleB.atomAt index)).topEdgeAtSlot 0,
            (topShape' _).mpr (Or.inl rfl)⟩, (fixed _).mpr rfl⟩ = state.1 old := nativeFirstRead
      dsimp only at nativeLaw
      rw [nativeFirstRead'] at nativeLaw
      have kindAt (j : Fin (B).atomCount) : (B).atomKind (scheduleB.atomAt j) = .O :=
        (congrArg (B).atomKind (onlyAtom _)).trans kind
      have normalizedLaw : (∫⁻ next, F next
          ∂retainedFixedTopKernel scheduleB wfB.linePathWellFormed pB epsilon boundary) =
          ∫⁻ phase : PhasePoint d, ∫⁻ output, F (decode phase output)
            ∂definition73RegularContactKernel d .O (epsilon, (state.1 old, phase)) ∂volume := by
        simpa only [kindAt, Kernel.comap_apply] using nativeLaw
      apply normalizedLaw.trans
      apply lintegral_congr
      intro phase
      have hLines : Measurable (fun output : ℝ × (PhasePoint d × PhasePoint d) =>
          Function.update (Function.update (top phase) owners.1 output.2.1)
            owners.2 output.2.2) := by
        exact measurable_update'.comp
          ((measurable_update'.comp (measurable_const.prodMk measurable_snd.fst)).prodMk
            measurable_snd.snd)
      have hDecode : Measurable (decode phase) :=
        (terminalRawChart scheduleB wfB.linePathWellFormed pB index one.symm).measurable.comp
          ((measurable_definition73GrowingHistoryAppend (d := d) (M := B) 0).comp
            (((measurable_backwardZeroHistory wfB.linePathWellFormed).comp hLines).prodMk
              (measurable_const.prodMk measurable_fst)))
      rw [lintegral_regular_overlap_clock epsilon (state.1 old, phase)
        (show Measurable (fun output => F (decode phase output)) from hF.comp hDecode)]
      apply lintegral_congr
      intro time
      have decoded := (stateLaws (fun _ => phase) time).2.2.2.2.2
      change terminalRawChart scheduleB wfB.linePathWellFormed pB index one.symm
        (definition73GrowingHistoryAppend 0
          (backwardZeroHistory wfB.linePathWellFormed
            (Function.update (Function.update
              ((topSplit wfB.linePathWellFormed).symm
                (fixedTopReader (N phase time), fun _ =>
                  ((pSource deletion.site.atom).incomingPhasePair (expanded phase state).1).2))
              owners.1 ((pSource deletion.site.atom).incomingPhasePair (expanded phase state).1).1)
              owners.2 ((pSource deletion.site.atom).incomingPhasePair (expanded phase state).1).2),
            ((pSource deletion.site.atom).incomingPhasePair (expanded phase state).1, time))) =
          N phase time at decoded
      rw [← boundaryRead phase time, pairRead d state phase] at decoded
      exact congrArg Q ((congrArg
        (fun next => recoverOriginalCutPair source deletion.sourceWellFormed S d (state, next))
        decoded).trans (recovered phase time))

end

end Boltzmann.Molecule.ActualNormalThreeNativeSource
