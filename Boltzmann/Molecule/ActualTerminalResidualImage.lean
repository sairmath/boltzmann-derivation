module

public import Boltzmann.Molecule.ActualTerminalScheduleCoordinates
public import Boltzmann.Molecule.ActualMaskHistoryPacking
public import Boltzmann.Molecule.ActualComplementResidualEmbedding

/-!
# Exact residual image for the actual complete cutting-tree mask

For the whole-tree common-profile consumer of Proposition 8.18, use the
EXISTING original causal decoder on precisely the tree-consumed O slots.
The complement keeps every original bottom phase and signed clock.
The reduced strict image is exactly the original full strict residual
image pulled back by zero insertion. Its inverse and measurable event
images follow from the existing full residual inverse, not a new assumed
source, slice, Jacobian, or compatibility law.

This adapts the verified original two-mask proof only at its finite mask:
C1956 supplies the actual tree's proved O provenance. No additional atom
selection, coloring, general Delta theory or discontinuous-test limit is
introduced. Source-volume transport and the common profile limit are
separate actual consumers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalResidualImage

open Classical MeasureTheory Set
open ActualProfileCutTree ActualTreeConsumedMasks ActualTerminalSourceRecovery
open ActualTerminalScheduleCoordinates
open ActualMaskPrefixCoordinates MaskedOverlapLocalDisintegration
open TerminalOriginalPhaseReadback
open RawIncidence.OvSegment.OriginalChainBranchResidual

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} {d : ℕ}
variable (tree : CutTree data wf) (schedule : data.incidence.Definition73AtomLinearization)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)

local notation "U" => TreeResidual tree presentations d
local notation "mask" => treeBranchesAtIndex tree schedule presentations
local notation "marked" => treeConsumedMask tree presentations
local notation "chart" => scheduleMeasurableEquiv tree schedule presentations d

/-- Read precisely the original unconsumed ordered vectors and ALL scalars.
This same coordinate projection applies to outputs or literal residuals. -/
def projectResidual (outputs : data.incidence.Atom → Definition73LocalPhaseTimeOutput d) : U :=
  (fun coordinate => pairCoordinates d (outputs coordinate.val.1).1 coordinate.val.2,
    fun atom => (outputs atom).2)

/-- Insert zero only at the tree's literal consumed vector coordinates.
Every complementary coordinate and every real scalar is unchanged. -/
def insertConsumedZero (residual : U) : data.incidence.Atom → Definition73LocalPhaseTimeOutput d :=
  fun atom =>
    ((if member : (atom, false) ∈ marked then 0 else residual.1 ⟨(atom, false), member⟩,
      if member : (atom, true) ∈ marked then 0 else residual.1 ⟨(atom, true), member⟩),
      residual.2 atom)

private theorem insert_branch (residual : U) (coordinate : data.incidence.Atom × Bool) :
    pairCoordinates d
        (insertConsumedZero tree presentations residual coordinate.1).1 coordinate.2 =
      if member : coordinate ∈ marked then 0 else residual.1 ⟨coordinate, member⟩ := by
  rcases coordinate with ⟨atom, branch⟩
  cases branch <;> rfl

theorem projectResidual_insertConsumedZero (residual : U) :
    projectResidual tree presentations
      (insertConsumedZero tree presentations residual) = residual := by
  apply Prod.ext
  · funext coordinate
    change pairCoordinates d
      (insertConsumedZero tree presentations residual coordinate.val.1).1
        coordinate.val.2 = residual.1 coordinate
    rw [insert_branch, dite_eq_right coordinate.property]
  · rfl

theorem insertConsumedZero_zero :
    insertConsumedZero (d := d) tree presentations 0 = 0 := by
  funext atom
  apply Prod.ext
  · apply Prod.ext <;> simp only [insertConsumedZero, Pi.zero_apply, Prod.fst_zero,
      Prod.snd_zero] <;> split_ifs <;> rfl
  · rfl

/-- These are literal finite coordinate maps, continuous on the full
native spaces, not only on the strict residual image. -/
theorem continuous_projectResidual :
    Continuous (projectResidual (d := d) tree presentations) := by
  refine Continuous.prodMk (continuous_pi fun coordinate => ?_) (continuous_pi fun atom => ?_)
  · rcases coordinate with ⟨⟨atom, branch⟩, remaining⟩
    cases branch
    · exact continuous_fst.comp (continuous_fst.comp (continuous_apply atom))
    · exact continuous_snd.comp (continuous_fst.comp (continuous_apply atom))
  · exact continuous_snd.comp (continuous_apply atom)

theorem continuous_insertConsumedZero :
    Continuous (insertConsumedZero (d := d) tree presentations) := by
  apply continuous_pi
  intro atom
  change Continuous (fun residual : U =>
    ((if member : (atom, false) ∈ marked then 0 else residual.1 ⟨(atom, false), member⟩,
      if member : (atom, true) ∈ marked then 0 else residual.1 ⟨(atom, true), member⟩),
      residual.2 atom))
  apply Continuous.prodMk
  · apply Continuous.prodMk
    · by_cases member : (atom, false) ∈ marked
      · simpa only [dite_eq_left member] using
          (continuous_const : Continuous (fun _ : U => (0 : PhasePoint d)))
      · simpa only [dite_eq_right member, Function.comp_def] using
          ((continuous_apply ⟨(atom, false), member⟩).comp
            (continuous_fst : Continuous (fun residual : U => residual.1)))
    · by_cases member : (atom, true) ∈ marked
      · simpa only [dite_eq_left member] using
          (continuous_const : Continuous (fun _ : U => (0 : PhasePoint d)))
      · simpa only [dite_eq_right member, Function.comp_def] using
          ((continuous_apply ⟨(atom, true), member⟩).comp
            (continuous_fst : Continuous (fun residual : U => residual.1)))
  · exact (continuous_apply atom).comp continuous_snd

private theorem reconstruct_iff_zero
    (outputs : data.incidence.Atom → Definition73LocalPhaseTimeOutput d) :
    insertConsumedZero tree presentations
      (projectResidual tree presentations outputs) = outputs ↔
    ∀ coordinate ∈ marked, pairCoordinates d (outputs coordinate.1).1 coordinate.2 = 0 := by
  constructor
  · intro same coordinate member
    have equal := congrArg (fun current : data.incidence.Atom → Definition73LocalPhaseTimeOutput d =>
      pairCoordinates d (current coordinate.1).1 coordinate.2) same
    rw [insert_branch, dite_eq_left member] at equal
    exact equal.symm
  · intro zero
    funext atom
    apply Prod.ext
    · apply (pairCoordinates d).injective
      funext branch
      rw [insert_branch tree presentations _ (atom, branch)]
      by_cases member : (atom, branch) ∈ marked
      · rw [dite_eq_left member]
        exact (zero (atom, branch) member).symm
      · rw [dite_eq_right member]
        rfl
    · rfl

theorem measurable_projectResidual :
    Measurable (projectResidual (d := d) tree presentations) := by
  exact (continuous_projectResidual tree presentations).measurable

/-- Existing actual causal decode, with its literal original tree schedule. -/
def decodedOutputs (bottom : Definition73BottomEndPhaseConfiguration d data.incidence) (coordinates : U) :
    data.incidence.Atom → Definition73LocalPhaseTimeOutput d :=
  ActualMaskHistoryPacking.decodedOutputs schedule wf.linePathWellFormed presentations mask bottom (chart coordinates)

theorem measurable_decodedOutputs :
    Measurable (fun input : Definition73BottomEndPhaseConfiguration d data.incidence × U =>
      decodedOutputs tree schedule presentations input.1 input.2) := by
  exact Measurable.comp
    (g := fun input : Definition73BottomEndPhaseConfiguration d data.incidence ×
      (∀ index : Fin data.incidence.atomCount, ConsumedBranchLocalCompression.CompressedOutput d (mask index)) =>
        ActualMaskHistoryPacking.decodedOutputs schedule wf.linePathWellFormed presentations mask input.1 input.2)
    (f := fun input : Definition73BottomEndPhaseConfiguration d data.incidence × U =>
      (input.1, chart input.2))
    (ActualMaskHistoryPacking.measurable_decodedOutputs schedule wf.linePathWellFormed presentations mask d)
    (measurable_fst.prodMk ((chart).measurable.comp measurable_snd))

/-- Projection recovers every supplied coordinate, not merely a volume class. -/
theorem project_decodedOutputs (bottom : Definition73BottomEndPhaseConfiguration d data.incidence)
    (coordinates : U) :
    projectResidual tree presentations
      (decodedOutputs tree schedule presentations bottom coordinates) = coordinates := by
  apply (chart).injective
  funext index
  apply Prod.ext
  · funext branch
    change pairCoordinates d
      (ActualMaskHistoryPacking.decodedOutputs schedule wf.linePathWellFormed presentations mask bottom
        (chart coordinates) (schedule.atomAt index)).1 branch.val =
          (chart coordinates index).1 branch
    exact ActualMaskHistoryPacking.decodedOutputs_remaining schedule wf.linePathWellFormed presentations mask
      bottom (chart coordinates) index branch
  · exact ActualMaskHistoryPacking.decodedOutputs_time schedule wf.linePathWellFormed presentations mask
      bottom (chart coordinates) index

private theorem branch_zero_iff_pair_eq
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (coordinate : data.incidence.Atom × Bool) (overlap : data.incidence.atomKind coordinate.1 = .O) :
    branchPrintedResidual presentations epsilon state coordinate = 0 ↔
      pairCoordinates d ((presentations coordinate.1).outgoingPhasePair state.1) coordinate.2 =
        pairCoordinates d ((presentations coordinate.1).incomingPhasePair state.1) coordinate.2 := by
  rw [branchPrintedResidual_of_overlap presentations epsilon state coordinate overlap, sub_eq_zero]
  rcases coordinate with ⟨atom, branch⟩
  cases branch <;> rfl

private theorem allEdgeResidual_history (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d data.incidence)
    (outputs : data.incidence.Atom → Definition73LocalPhaseTimeOutput d) :
    definition73AllEdgeLiteralPrintedResidual presentations epsilon
        ((definition73AtomOutputHistoryMeasurableEquiv wf.linePathWellFormed presentations).symm (bottom, outputs)) =
      definition73FixedBottomLiteralPrintedResidual wf.linePathWellFormed presentations epsilon bottom outputs := by
  have same := definition73FixedBottomLiteralPrintedResidual_history_eq wf.linePathWellFormed presentations epsilon
    ((definition73AtomOutputHistoryMeasurableEquiv wf.linePathWellFormed presentations).symm (bottom, outputs))
  simpa only [MeasurableEquiv.apply_symm_apply] using same.symm

private theorem decoded_zero (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d data.incidence) (coordinates : U) :
    ∀ coordinate ∈ marked,
      branchPrintedResidual presentations epsilon
        ((definition73AtomOutputHistoryMeasurableEquiv wf.linePathWellFormed presentations).symm
          (bottom, decodedOutputs tree schedule presentations bottom coordinates))
        coordinate = 0 := by
  let packed := ActualMaskHistoryPacking.prefixMeasurableEquiv
    schedule wf.linePathWellFormed presentations mask d data.incidence.atomCount (Nat.le_refl _) (bottom, chart coordinates)
  let history := decodeCompressedPrefix schedule wf.linePathWellFormed presentations mask data.incidence.atomCount
    (Nat.le_refl _) packed
  have historyPair :
      ActualMaskHistoryPacking.decodedHistory schedule wf.linePathWellFormed presentations mask bottom
        (chart coordinates) =
      (bottom, decodedOutputs tree schedule presentations bottom coordinates) :=
    Prod.ext (ActualMaskHistoryPacking.decodedHistory_bottom schedule wf.linePathWellFormed presentations mask
      bottom (chart coordinates)) rfl
  have stateEq : terminalOriginalState schedule wf.linePathWellFormed presentations history =
      (definition73AtomOutputHistoryMeasurableEquiv wf.linePathWellFormed presentations).symm
        (bottom, decodedOutputs tree schedule presentations bottom coordinates) := by
    change (definition73AtomOutputHistoryMeasurableEquiv wf.linePathWellFormed presentations).symm
      (ActualMaskHistoryPacking.decodedHistory schedule wf.linePathWellFormed presentations mask bottom
        (chart coordinates)) = _
    rw [historyPair]
  intro coordinate member
  let index := schedule.indexOf coordinate.1
  have consumed : coordinate.2 ∈ mask index := by
    apply (mem_treeBranchesAtIndex tree schedule presentations index coordinate.2).mpr
    simpa only [index, schedule.atomAt_indexOf] using member
  have overlap : data.incidence.atomKind coordinate.1 = .O := by
    simpa only [index, schedule.atomAt_indexOf] using
      atomKind_overlap_of_mem tree schedule presentations index coordinate.2 consumed
  apply (branch_zero_iff_pair_eq presentations epsilon _ coordinate overlap).mpr
  have copied := decodeCompressedPrefix_consumed schedule wf.linePathWellFormed presentations mask
    data.incidence.atomCount (Nat.le_refl _) packed index coordinate.2 consumed
  change pairCoordinates d (history.2 index).1 coordinate.2 =
    pairCoordinates d
      (schedule.definition73CausalHistoryIncomingPhasePair wf.linePathWellFormed presentations index
        (definition73GrowingHistoryPhaseProjection index.val
          (definition73GrowingHistoryTruncation (Nat.le_of_lt index.isLt) history))) coordinate.2
    at copied
  have outgoing := terminalOriginalState_outgoing schedule wf.linePathWellFormed presentations index history
  have incoming := terminalOriginalState_incoming schedule wf.linePathWellFormed presentations index history
  have equal := (congrArg (fun pair : PhasePoint d × PhasePoint d =>
    pairCoordinates d pair coordinate.2) outgoing).trans
      (copied.trans (congrArg (fun pair : PhasePoint d × PhasePoint d =>
        pairCoordinates d pair coordinate.2) incoming.symm))
  rw [stateEq] at equal
  change pairCoordinates d ((presentations (schedule.atomAt (schedule.indexOf coordinate.1))).outgoingPhasePair
      ((definition73AtomOutputHistoryMeasurableEquiv wf.linePathWellFormed presentations).symm
        (bottom, decodedOutputs tree schedule presentations bottom coordinates)).1) coordinate.2 =
    pairCoordinates d ((presentations (schedule.atomAt (schedule.indexOf coordinate.1))).incomingPhasePair
      ((definition73AtomOutputHistoryMeasurableEquiv wf.linePathWellFormed presentations).symm
        (bottom, decodedOutputs tree schedule presentations bottom coordinates)).1) coordinate.2 at equal
  rw [schedule.atomAt_indexOf] at equal
  exact equal

private theorem exists_decoded_of_zero (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d data.incidence)
    (outputs : data.incidence.Atom → Definition73LocalPhaseTimeOutput d)
    (zero : ∀ coordinate ∈ marked,
      branchPrintedResidual presentations epsilon
        ((definition73AtomOutputHistoryMeasurableEquiv wf.linePathWellFormed presentations).symm (bottom, outputs))
        coordinate = 0) :
    ∃ coordinates : U,
      decodedOutputs tree schedule presentations bottom coordinates = outputs := by
  let history := schedule.definition73GrowingHistoryTerminalMeasurableEquiv (bottom, outputs)
  let state := (definition73AtomOutputHistoryMeasurableEquiv wf.linePathWellFormed presentations).symm (bottom, outputs)
  have stateEq : terminalOriginalState schedule wf.linePathWellFormed presentations history = state := by
    simp only [terminalOriginalState, history, MeasurableEquiv.symm_apply_apply, state]
  have recovered : decodeCompressedPrefix schedule wf.linePathWellFormed presentations mask data.incidence.atomCount le_rfl
      (compressPrefix schedule wf.linePathWellFormed presentations mask data.incidence.atomCount le_rfl history) = history := by
    apply decodeCompressedPrefix_compressPrefix_of_consumed_agree
    intro position branch consumed
    change branch ∈ mask position at consumed
    have member := (mem_treeBranchesAtIndex tree schedule presentations
      position branch).mp consumed
    have overlap := atomKind_overlap_of_mem tree schedule presentations
      position branch consumed
    have equal := (branch_zero_iff_pair_eq presentations epsilon state
      (schedule.atomAt position, branch) overlap).mp (zero _ member)
    rw [← stateEq, terminalOriginalState_outgoing, terminalOriginalState_incoming] at equal
    exact equal
  let packing := ActualMaskHistoryPacking.prefixMeasurableEquiv schedule wf.linePathWellFormed presentations mask
    d data.incidence.atomCount (Nat.le_refl _)
  let packed := compressPrefix schedule wf.linePathWellFormed presentations mask data.incidence.atomCount le_rfl history
  let original := packing.symm packed
  have decoded : ActualMaskHistoryPacking.decodedHistory schedule wf.linePathWellFormed presentations mask
      original.1 original.2 = (bottom, outputs) := by
    change schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm
      (decodeCompressedPrefix schedule wf.linePathWellFormed presentations mask data.incidence.atomCount le_rfl
        (packing (packing.symm packed))) = (bottom, outputs)
    rw [packing.apply_symm_apply]
    change schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm
      (decodeCompressedPrefix schedule wf.linePathWellFormed presentations mask data.incidence.atomCount le_rfl
        (compressPrefix schedule wf.linePathWellFormed presentations mask data.incidence.atomCount le_rfl history)) = _
    rw [recovered]
    exact schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm_apply_apply (bottom, outputs)
  have sameBottom : original.1 = bottom :=
    (ActualMaskHistoryPacking.decodedHistory_bottom schedule wf.linePathWellFormed presentations mask
      original.1 original.2).symm.trans (congrArg Prod.fst decoded)
  refine ⟨(chart).symm original.2, ?_⟩
  change ActualMaskHistoryPacking.decodedOutputs schedule wf.linePathWellFormed presentations mask bottom
    (chart ((chart).symm original.2)) = outputs
  rw [(chart).apply_symm_apply, ← sameBottom]
  exact congrArg Prod.snd decoded

/-- Project the original full literal residual AFTER actual causal decode. -/
def reducedResidual (epsilon : ℝ) (bottom : Definition73BottomEndPhaseConfiguration d data.incidence)
    (coordinates : U) : U :=
  projectResidual tree presentations
    (definition73FixedBottomLiteralPrintedResidual wf.linePathWellFormed presentations epsilon bottom
      (decodedOutputs tree schedule presentations bottom coordinates))

/-- Exact decoded preimage of the original full strict incoming domain. -/
def strictStratum (bottom : Definition73BottomEndPhaseConfiguration d data.incidence) : Set U :=
  decodedOutputs tree schedule presentations bottom ⁻¹'
    definition73FixedBottomPrintedStrictStratum wf.linePathWellFormed presentations bottom

theorem fullResidual_eq_insertReduced (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d data.incidence) (coordinates : U) :
    definition73FixedBottomLiteralPrintedResidual wf.linePathWellFormed presentations epsilon bottom
        (decodedOutputs tree schedule presentations bottom coordinates) =
      insertConsumedZero tree presentations
        (reducedResidual tree schedule presentations epsilon bottom coordinates) := by
  apply ((reconstruct_iff_zero tree presentations _).mpr ?_).symm
  intro coordinate member
  have zero := decoded_zero tree schedule presentations epsilon bottom coordinates
    coordinate member
  unfold branchPrintedResidual at zero
  rw [allEdgeResidual_history (wf := wf)] at zero
  rcases coordinate with ⟨atom, branch⟩
  cases branch <;> exact zero

theorem image_strictStratum (epsilon : ℝ) (bottom : Definition73BottomEndPhaseConfiguration d data.incidence) :
    reducedResidual tree schedule presentations epsilon bottom ''
        strictStratum tree schedule presentations bottom =
      insertConsumedZero tree presentations ⁻¹'
        (definition73FixedBottomLiteralPrintedResidual wf.linePathWellFormed presentations epsilon bottom ''
          definition73FixedBottomPrintedStrictStratum wf.linePathWellFormed presentations bottom) := by
  ext residual
  constructor
  · rintro ⟨coordinates, strict, rfl⟩
    exact ⟨decodedOutputs tree schedule presentations bottom coordinates, strict,
      fullResidual_eq_insertReduced tree schedule presentations epsilon bottom coordinates⟩
  · rintro ⟨outputs, strict, same⟩
    have reconstructed : insertConsumedZero tree presentations
        (projectResidual tree presentations
          (definition73FixedBottomLiteralPrintedResidual wf.linePathWellFormed presentations epsilon bottom outputs)) =
        definition73FixedBottomLiteralPrintedResidual wf.linePathWellFormed presentations epsilon bottom outputs := by
      rw [same, projectResidual_insertConsumedZero]
    have zero : ∀ coordinate ∈ marked,
        branchPrintedResidual presentations epsilon
          ((definition73AtomOutputHistoryMeasurableEquiv wf.linePathWellFormed presentations).symm (bottom, outputs))
          coordinate = 0 := by
      intro coordinate member
      have equal := (reconstruct_iff_zero tree presentations _).mp reconstructed
        coordinate member
      unfold branchPrintedResidual
      rw [allEdgeResidual_history (wf := wf)]
      rcases coordinate with ⟨atom, branch⟩
      cases branch <;> exact equal
    obtain ⟨coordinates, decoded⟩ := exists_decoded_of_zero
      tree schedule presentations epsilon bottom outputs zero
    refine ⟨coordinates, ?_, ?_⟩
    · change decodedOutputs tree schedule presentations bottom coordinates ∈
        definition73FixedBottomPrintedStrictStratum wf.linePathWellFormed presentations bottom
      rw [decoded]
      exact strict
    · change projectResidual tree presentations
        (definition73FixedBottomLiteralPrintedResidual wf.linePathWellFormed presentations epsilon bottom
          (decodedOutputs tree schedule presentations bottom coordinates)) = residual
      rw [decoded, same, projectResidual_insertConsumedZero]

theorem fullInverse_insert_reduced (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d data.incidence) (coordinates : U)
    (strict : coordinates ∈ strictStratum tree schedule presentations bottom) :
    (definition73FixedBottomLiteralPrintedResidualOpenPartialHomeomorph
      schedule wf.linePathWellFormed presentations epsilon bottom).symm
        (insertConsumedZero tree presentations
          (reducedResidual tree schedule presentations epsilon bottom coordinates)) =
      decodedOutputs tree schedule presentations bottom coordinates := by
  let full := definition73FixedBottomLiteralPrintedResidualOpenPartialHomeomorph
    schedule wf.linePathWellFormed presentations epsilon bottom
  have readers := definition73FixedBottomLiteralPrintedResidualOpenPartialHomeomorph_coordinates
    schedule wf.linePathWellFormed presentations epsilon bottom
  have source : decodedOutputs tree schedule presentations bottom coordinates ∈ full.source := by
    rw [readers.2.1]
    exact strict
  have inverse := full.left_inv source
  rw [readers.1, fullResidual_eq_insertReduced] at inverse
  exact inverse

theorem inverse_on_image (epsilon : ℝ) (bottom : Definition73BottomEndPhaseConfiguration d data.incidence)
    (residual : U)
    (target : insertConsumedZero tree presentations residual ∈
      definition73FixedBottomLiteralPrintedResidual wf.linePathWellFormed presentations epsilon bottom ''
        definition73FixedBottomPrintedStrictStratum wf.linePathWellFormed presentations bottom) :
    let outputs := (definition73FixedBottomLiteralPrintedResidualOpenPartialHomeomorph
      schedule wf.linePathWellFormed presentations epsilon bottom).symm
        (insertConsumedZero tree presentations residual)
    let coordinates := projectResidual tree presentations outputs
    coordinates ∈ strictStratum tree schedule presentations bottom ∧
      decodedOutputs tree schedule presentations bottom coordinates = outputs ∧
      reducedResidual tree schedule presentations epsilon bottom coordinates = residual := by
  have member : residual ∈ reducedResidual tree schedule presentations epsilon bottom ''
      strictStratum tree schedule presentations bottom := by
    rw [image_strictStratum]
    exact target
  obtain ⟨coordinates, strict, same⟩ := member
  have inverse := fullInverse_insert_reduced
    tree schedule presentations epsilon bottom coordinates strict
  rw [same] at inverse
  dsimp only
  rw [inverse, project_decodedOutputs]
  exact ⟨strict, rfl, same⟩

private instance tree_standardBorel : StandardBorelSpace U := by
  letI : StandardBorelSpace (PhasePoint d) := by infer_instance
  change StandardBorelSpace
    ((RemainingCoordinate tree presentations → PhasePoint d) × (data.incidence.Atom → ℝ))
  infer_instance

theorem measurable_reducedResidual_joint (epsilon : ℝ) :
    Measurable (fun input : Definition73BottomEndPhaseConfiguration d data.incidence × U =>
      reducedResidual tree schedule presentations epsilon input.1 input.2) := by
  have history : Measurable (fun input : Definition73BottomEndPhaseConfiguration d data.incidence × U =>
      (input.1, decodedOutputs tree schedule presentations input.1 input.2)) :=
    measurable_fst.prodMk (measurable_decodedOutputs tree schedule presentations)
  have printed := Measurable.comp
    (g := definition73PrintedHistoryResidual wf.linePathWellFormed presentations epsilon)
    (f := fun input : Definition73BottomEndPhaseConfiguration d data.incidence × U =>
      (input.1, decodedOutputs tree schedule presentations input.1 input.2))
    (measurable_definition73PrintedHistoryResidual wf.linePathWellFormed presentations epsilon) history
  have literal : Measurable (fun input : Definition73BottomEndPhaseConfiguration d data.incidence × U =>
      definition73FixedBottomLiteralPrintedResidual wf.linePathWellFormed presentations epsilon input.1
        (decodedOutputs tree schedule presentations input.1 input.2)) :=
    (definition73PrintedHistoryRadiusResidualMeasurableEquiv
      (M := data.incidence) (d := d) epsilon).measurable.comp printed.snd
  exact (measurable_projectResidual tree presentations).comp literal

theorem measurableSet_strictStratum (bottom : Definition73BottomEndPhaseConfiguration d data.incidence) :
    MeasurableSet (strictStratum tree schedule presentations bottom) := by
  exact (measurableSet_definition73PrintedHistoryStrictStratum wf.linePathWellFormed presentations).preimage
    (f := fun coordinates : U =>
      (bottom, decodedOutputs tree schedule presentations bottom coordinates))
    (measurable_const.prodMk
      ((measurable_decodedOutputs tree schedule presentations).comp
        (g := fun input : Definition73BottomEndPhaseConfiguration d data.incidence × U =>
          decodedOutputs tree schedule presentations input.1 input.2)
        (f := fun coordinates : U => (bottom, coordinates))
        (measurable_const.prodMk measurable_id)))

theorem injOn_reducedResidual (epsilon : ℝ) (bottom : Definition73BottomEndPhaseConfiguration d data.incidence) :
    Set.InjOn (reducedResidual tree schedule presentations epsilon bottom)
      (strictStratum tree schedule presentations bottom) := by
  intro left leftStrict right rightStrict equal
  have leftInverse := fullInverse_insert_reduced
    tree schedule presentations epsilon bottom left leftStrict
  have rightInverse := fullInverse_insert_reduced
    tree schedule presentations epsilon bottom right rightStrict
  rw [equal] at leftInverse
  have decoded := leftInverse.symm.trans rightInverse
  have projected := congrArg (projectResidual tree presentations) decoded
  simpa only [project_decodedOutputs] using projected

/-- Any measurable event in the actual strict domain has a measurable
EXACT residual image. The event may couple every complementary coordinate. -/
theorem measurableSet_reducedResidual_image (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d data.incidence) (event : Set U)
    (measurable : MeasurableSet event)
    (strict : event ⊆ strictStratum tree schedule presentations bottom) :
    MeasurableSet (reducedResidual tree schedule presentations epsilon bottom '' event) := by
  exact measurable.image_of_measurable_injOn
    ((measurable_reducedResidual_joint tree schedule presentations epsilon).comp
      (g := fun input : Definition73BottomEndPhaseConfiguration d data.incidence × U =>
        reducedResidual tree schedule presentations epsilon input.1 input.2)
      (f := fun coordinates : U => (bottom, coordinates))
      (measurable_const.prodMk measurable_id))
    ((injOn_reducedResidual tree schedule presentations epsilon bottom).mono strict)

end

end Boltzmann.Molecule.ActualTerminalResidualImage
