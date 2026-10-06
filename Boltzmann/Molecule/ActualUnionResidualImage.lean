module

public import Boltzmann.Molecule.UnionScheduleCoordinates
public import Boltzmann.Molecule.ActualMaskHistoryPacking
public import Boltzmann.Molecule.ActualComplementResidualEmbedding

/-!
# The exact strict residual image for two original consumed masks


Locked paper: Definition 7.3 / Proposition 7.5, printed pp.64--67,
and Proposition 8.14 / Remark 8.15, pp.72--74. The two selections name
ORIGINAL atoms. Their consumed masks are united as atom/Bool coordinates;
this is not the consumed mask of their union of atoms.

The decoder is the existing actual mask-prefix decoder, packed by C1868
and reindexed by C1870. Only union-consumed vector coordinates are omitted.
Their original O provenance is proved by C1869, so the full literal
residual is zero there for every decoded tuple. Conversely those exact
zero equations imply the existing causal-prefix recovery condition.

The reduced strict image is therefore exactly zero insertion's preimage
of the original FULL strict residual image. Its inverse uses the EXISTING
full residual inverse after zero insertion, followed by the SAME original
complement projection. Every original bottom, retained branch and signed
clock remains, including fixed/empty ends, empty atom carriers and strata.

Measurable strict subevents have exact measurable images. No source,
compatibility, diagonal, inverse, image or transport premise is supplied.
No Jacobian, volume/source identity, radial transport or profile limit is
asserted; in particular no ambient measure is restricted to a zero slice.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualUnionResidualImage

open Classical MeasureTheory Set
open ActualMaskedBranchRemainder ActualUnionSourcePrefixRecovery
open UnionComplementVectorCoordinates UnionScheduleCoordinates
open ActualMaskPrefixCoordinates MaskedOverlapLocalDisintegration
open TerminalOriginalPhaseReadback
open RawIncidence.OvSegment.OriginalChainBranchResidual

noncomputable section

variable {M : RawIncidence} {d : ℕ}
variable (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily) (first second : Finset M.Atom)

local notation "U" => UnionResidual hpath presentations first second d
local notation "mask" => unionBranchesAtIndex schedule hpath presentations first second
local notation "marked" => actualConsumedMask hpath presentations first ∪
  actualConsumedMask hpath presentations second
local notation "chart" => scheduleMeasurableEquiv schedule hpath presentations first second d

/-- Read precisely the original unconsumed ordered vectors and ALL scalars.
This same coordinate projection applies to outputs or literal residuals. -/
def projectResidual (outputs : M.Atom → Definition73LocalPhaseTimeOutput d) : U :=
  (fun coordinate => pairCoordinates d (outputs coordinate.val.1).1 coordinate.val.2,
    fun atom => (outputs atom).2)

/-- Insert zero only at the union's literal consumed vector coordinates.
Every complementary coordinate and every real scalar is unchanged. -/
def insertConsumedZero (residual : U) : M.Atom → Definition73LocalPhaseTimeOutput d :=
  fun atom =>
    ((if member : (atom, false) ∈ marked then 0 else residual.1 ⟨(atom, false), member⟩,
      if member : (atom, true) ∈ marked then 0 else residual.1 ⟨(atom, true), member⟩),
      residual.2 atom)

private theorem insert_branch (residual : U) (coordinate : M.Atom × Bool) :
    pairCoordinates d
        (insertConsumedZero hpath presentations first second residual coordinate.1).1 coordinate.2 =
      if member : coordinate ∈ marked then 0 else residual.1 ⟨coordinate, member⟩ := by
  rcases coordinate with ⟨atom, branch⟩
  cases branch <;> rfl

theorem projectResidual_insertConsumedZero (residual : U) :
    projectResidual hpath presentations first second
      (insertConsumedZero hpath presentations first second residual) = residual := by
  apply Prod.ext
  · funext coordinate
    change pairCoordinates d
      (insertConsumedZero hpath presentations first second residual coordinate.val.1).1
        coordinate.val.2 = residual.1 coordinate
    rw [insert_branch, dite_eq_right coordinate.property]
  · rfl

theorem insertConsumedZero_zero :
    insertConsumedZero (d := d) hpath presentations first second 0 = 0 := by
  funext atom
  apply Prod.ext
  · apply Prod.ext <;> simp only [insertConsumedZero, Pi.zero_apply, Prod.fst_zero,
      Prod.snd_zero] <;> split_ifs <;> rfl
  · rfl

/-- These are literal finite coordinate maps, continuous on the full
native spaces, not only on the strict residual image. -/
theorem continuous_projectResidual :
    Continuous (projectResidual (d := d) hpath presentations first second) := by
  refine Continuous.prodMk (continuous_pi fun coordinate => ?_) (continuous_pi fun atom => ?_)
  · rcases coordinate with ⟨⟨atom, branch⟩, remaining⟩
    cases branch
    · exact continuous_fst.comp (continuous_fst.comp (continuous_apply atom))
    · exact continuous_snd.comp (continuous_fst.comp (continuous_apply atom))
  · exact continuous_snd.comp (continuous_apply atom)

theorem continuous_insertConsumedZero :
    Continuous (insertConsumedZero (d := d) hpath presentations first second) := by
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
    (outputs : M.Atom → Definition73LocalPhaseTimeOutput d) :
    insertConsumedZero hpath presentations first second
      (projectResidual hpath presentations first second outputs) = outputs ↔
    ∀ coordinate ∈ marked, pairCoordinates d (outputs coordinate.1).1 coordinate.2 = 0 := by
  constructor
  · intro same coordinate member
    have equal := congrArg (fun current : M.Atom → Definition73LocalPhaseTimeOutput d =>
      pairCoordinates d (current coordinate.1).1 coordinate.2) same
    rw [insert_branch, dite_eq_left member] at equal
    exact equal.symm
  · intro zero
    funext atom
    apply Prod.ext
    · apply (pairCoordinates d).injective
      funext branch
      rw [insert_branch hpath presentations first second _ (atom, branch)]
      by_cases member : (atom, branch) ∈ marked
      · rw [dite_eq_left member]
        exact (zero (atom, branch) member).symm
      · rw [dite_eq_right member]
        rfl
    · rfl

theorem measurable_projectResidual :
    Measurable (projectResidual (d := d) hpath presentations first second) := by
  exact (continuous_projectResidual hpath presentations first second).measurable

/-- Existing actual causal decode, with its literal original union schedule. -/
def decodedOutputs (bottom : Definition73BottomEndPhaseConfiguration d M) (coordinates : U) :
    M.Atom → Definition73LocalPhaseTimeOutput d :=
  ActualMaskHistoryPacking.decodedOutputs schedule hpath presentations mask bottom (chart coordinates)

theorem measurable_decodedOutputs :
    Measurable (fun input : Definition73BottomEndPhaseConfiguration d M × U =>
      decodedOutputs schedule hpath presentations first second input.1 input.2) := by
  exact Measurable.comp
    (g := fun input : Definition73BottomEndPhaseConfiguration d M ×
      (∀ index : Fin M.atomCount, ConsumedBranchLocalCompression.CompressedOutput d (mask index)) =>
        ActualMaskHistoryPacking.decodedOutputs schedule hpath presentations mask input.1 input.2)
    (f := fun input : Definition73BottomEndPhaseConfiguration d M × U =>
      (input.1, chart input.2))
    (ActualMaskHistoryPacking.measurable_decodedOutputs schedule hpath presentations mask d)
    (measurable_fst.prodMk ((chart).measurable.comp measurable_snd))

/-- Projection recovers every supplied coordinate, not merely a volume class. -/
theorem project_decodedOutputs (bottom : Definition73BottomEndPhaseConfiguration d M)
    (coordinates : U) :
    projectResidual hpath presentations first second
      (decodedOutputs schedule hpath presentations first second bottom coordinates) = coordinates := by
  apply (chart).injective
  funext index
  apply Prod.ext
  · funext branch
    change pairCoordinates d
      (ActualMaskHistoryPacking.decodedOutputs schedule hpath presentations mask bottom
        (chart coordinates) (schedule.atomAt index)).1 branch.val =
          (chart coordinates index).1 branch
    exact ActualMaskHistoryPacking.decodedOutputs_remaining schedule hpath presentations mask
      bottom (chart coordinates) index branch
  · exact ActualMaskHistoryPacking.decodedOutputs_time schedule hpath presentations mask
      bottom (chart coordinates) index

private theorem branch_zero_iff_pair_eq
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M)
    (coordinate : M.Atom × Bool) (overlap : M.atomKind coordinate.1 = .O) :
    branchPrintedResidual presentations epsilon state coordinate = 0 ↔
      pairCoordinates d ((presentations coordinate.1).outgoingPhasePair state.1) coordinate.2 =
        pairCoordinates d ((presentations coordinate.1).incomingPhasePair state.1) coordinate.2 := by
  rw [branchPrintedResidual_of_overlap presentations epsilon state coordinate overlap, sub_eq_zero]
  rcases coordinate with ⟨atom, branch⟩
  cases branch <;> rfl

private theorem allEdgeResidual_history (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (outputs : M.Atom → Definition73LocalPhaseTimeOutput d) :
    definition73AllEdgeLiteralPrintedResidual presentations epsilon
        ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm (bottom, outputs)) =
      definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon bottom outputs := by
  have same := definition73FixedBottomLiteralPrintedResidual_history_eq hpath presentations epsilon
    ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm (bottom, outputs))
  simpa only [MeasurableEquiv.apply_symm_apply] using same.symm

private theorem decoded_zero (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M) (coordinates : U) :
    ∀ coordinate ∈ marked,
      branchPrintedResidual presentations epsilon
        ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
          (bottom, decodedOutputs schedule hpath presentations first second bottom coordinates))
        coordinate = 0 := by
  let packed := ActualMaskHistoryPacking.prefixMeasurableEquiv
    schedule hpath presentations mask d M.atomCount (Nat.le_refl _) (bottom, chart coordinates)
  let history := decodeCompressedPrefix schedule hpath presentations mask M.atomCount
    (Nat.le_refl _) packed
  have historyPair :
      ActualMaskHistoryPacking.decodedHistory schedule hpath presentations mask bottom
        (chart coordinates) =
      (bottom, decodedOutputs schedule hpath presentations first second bottom coordinates) :=
    Prod.ext (ActualMaskHistoryPacking.decodedHistory_bottom schedule hpath presentations mask
      bottom (chart coordinates)) rfl
  have stateEq : terminalOriginalState schedule hpath presentations history =
      (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
        (bottom, decodedOutputs schedule hpath presentations first second bottom coordinates) := by
    change (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
      (ActualMaskHistoryPacking.decodedHistory schedule hpath presentations mask bottom
        (chart coordinates)) = _
    rw [historyPair]
  intro coordinate member
  let index := schedule.indexOf coordinate.1
  have consumed : coordinate.2 ∈ mask index := by
    apply (mem_unionBranchesAtIndex schedule hpath presentations first second index coordinate.2).mpr
    simpa only [index, schedule.atomAt_indexOf] using member
  have overlap : M.atomKind coordinate.1 = .O := by
    simpa only [index, schedule.atomAt_indexOf] using
      atomKind_eq_overlap_of_mem schedule hpath presentations first second index coordinate.2 consumed
  apply (branch_zero_iff_pair_eq presentations epsilon _ coordinate overlap).mpr
  have copied := decodeCompressedPrefix_consumed schedule hpath presentations mask
    M.atomCount (Nat.le_refl _) packed index coordinate.2 consumed
  change pairCoordinates d (history.2 index).1 coordinate.2 =
    pairCoordinates d
      (schedule.definition73CausalHistoryIncomingPhasePair hpath presentations index
        (definition73GrowingHistoryPhaseProjection index.val
          (definition73GrowingHistoryTruncation (Nat.le_of_lt index.isLt) history))) coordinate.2
    at copied
  have outgoing := terminalOriginalState_outgoing schedule hpath presentations index history
  have incoming := terminalOriginalState_incoming schedule hpath presentations index history
  have equal := (congrArg (fun pair : PhasePoint d × PhasePoint d =>
    pairCoordinates d pair coordinate.2) outgoing).trans
      (copied.trans (congrArg (fun pair : PhasePoint d × PhasePoint d =>
        pairCoordinates d pair coordinate.2) incoming.symm))
  rw [stateEq] at equal
  change pairCoordinates d ((presentations (schedule.atomAt (schedule.indexOf coordinate.1))).outgoingPhasePair
      ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
        (bottom, decodedOutputs schedule hpath presentations first second bottom coordinates)).1) coordinate.2 =
    pairCoordinates d ((presentations (schedule.atomAt (schedule.indexOf coordinate.1))).incomingPhasePair
      ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
        (bottom, decodedOutputs schedule hpath presentations first second bottom coordinates)).1) coordinate.2 at equal
  rw [schedule.atomAt_indexOf] at equal
  exact equal

private theorem exists_decoded_of_zero (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (outputs : M.Atom → Definition73LocalPhaseTimeOutput d)
    (zero : ∀ coordinate ∈ marked,
      branchPrintedResidual presentations epsilon
        ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm (bottom, outputs))
        coordinate = 0) :
    ∃ coordinates : U,
      decodedOutputs schedule hpath presentations first second bottom coordinates = outputs := by
  let history := schedule.definition73GrowingHistoryTerminalMeasurableEquiv (bottom, outputs)
  let state := (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm (bottom, outputs)
  have stateEq : terminalOriginalState schedule hpath presentations history = state := by
    simp only [terminalOriginalState, history, MeasurableEquiv.symm_apply_apply, state]
  have recovered : decodeCompressedPrefix schedule hpath presentations mask M.atomCount le_rfl
      (compressPrefix schedule hpath presentations mask M.atomCount le_rfl history) = history := by
    apply decodeCompressedPrefix_compressPrefix_of_consumed_agree
    intro position branch consumed
    change branch ∈ mask position at consumed
    have member := (mem_unionBranchesAtIndex schedule hpath presentations
      first second position branch).mp consumed
    have overlap := atomKind_eq_overlap_of_mem schedule hpath presentations
      first second position branch consumed
    have equal := (branch_zero_iff_pair_eq presentations epsilon state
      (schedule.atomAt position, branch) overlap).mp (zero _ member)
    rw [← stateEq, terminalOriginalState_outgoing, terminalOriginalState_incoming] at equal
    exact equal
  let packing := ActualMaskHistoryPacking.prefixMeasurableEquiv schedule hpath presentations mask
    d M.atomCount (Nat.le_refl _)
  let packed := compressPrefix schedule hpath presentations mask M.atomCount le_rfl history
  let original := packing.symm packed
  have decoded : ActualMaskHistoryPacking.decodedHistory schedule hpath presentations mask
      original.1 original.2 = (bottom, outputs) := by
    change schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm
      (decodeCompressedPrefix schedule hpath presentations mask M.atomCount le_rfl
        (packing (packing.symm packed))) = (bottom, outputs)
    rw [packing.apply_symm_apply]
    change schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm
      (decodeCompressedPrefix schedule hpath presentations mask M.atomCount le_rfl
        (compressPrefix schedule hpath presentations mask M.atomCount le_rfl history)) = _
    rw [recovered]
    exact schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm_apply_apply (bottom, outputs)
  have sameBottom : original.1 = bottom :=
    (ActualMaskHistoryPacking.decodedHistory_bottom schedule hpath presentations mask
      original.1 original.2).symm.trans (congrArg Prod.fst decoded)
  refine ⟨(chart).symm original.2, ?_⟩
  change ActualMaskHistoryPacking.decodedOutputs schedule hpath presentations mask bottom
    (chart ((chart).symm original.2)) = outputs
  rw [(chart).apply_symm_apply, ← sameBottom]
  exact congrArg Prod.snd decoded

/-- Project the original full literal residual AFTER actual causal decode. -/
def reducedResidual (epsilon : ℝ) (bottom : Definition73BottomEndPhaseConfiguration d M)
    (coordinates : U) : U :=
  projectResidual hpath presentations first second
    (definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon bottom
      (decodedOutputs schedule hpath presentations first second bottom coordinates))

/-- Exact decoded preimage of the original full strict incoming domain. -/
def strictStratum (bottom : Definition73BottomEndPhaseConfiguration d M) : Set U :=
  decodedOutputs schedule hpath presentations first second bottom ⁻¹'
    definition73FixedBottomPrintedStrictStratum hpath presentations bottom

theorem fullResidual_eq_insertReduced (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M) (coordinates : U) :
    definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon bottom
        (decodedOutputs schedule hpath presentations first second bottom coordinates) =
      insertConsumedZero hpath presentations first second
        (reducedResidual schedule hpath presentations first second epsilon bottom coordinates) := by
  apply ((reconstruct_iff_zero hpath presentations first second _).mpr ?_).symm
  intro coordinate member
  have zero := decoded_zero schedule hpath presentations first second epsilon bottom coordinates
    coordinate member
  unfold branchPrintedResidual at zero
  rw [allEdgeResidual_history] at zero
  rcases coordinate with ⟨atom, branch⟩
  cases branch <;> exact zero

theorem image_strictStratum (epsilon : ℝ) (bottom : Definition73BottomEndPhaseConfiguration d M) :
    reducedResidual schedule hpath presentations first second epsilon bottom ''
        strictStratum schedule hpath presentations first second bottom =
      insertConsumedZero hpath presentations first second ⁻¹'
        (definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon bottom ''
          definition73FixedBottomPrintedStrictStratum hpath presentations bottom) := by
  ext residual
  constructor
  · rintro ⟨coordinates, strict, rfl⟩
    exact ⟨decodedOutputs schedule hpath presentations first second bottom coordinates, strict,
      fullResidual_eq_insertReduced schedule hpath presentations first second epsilon bottom coordinates⟩
  · rintro ⟨outputs, strict, same⟩
    have reconstructed : insertConsumedZero hpath presentations first second
        (projectResidual hpath presentations first second
          (definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon bottom outputs)) =
        definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon bottom outputs := by
      rw [same, projectResidual_insertConsumedZero]
    have zero : ∀ coordinate ∈ marked,
        branchPrintedResidual presentations epsilon
          ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm (bottom, outputs))
          coordinate = 0 := by
      intro coordinate member
      have equal := (reconstruct_iff_zero hpath presentations first second _).mp reconstructed
        coordinate member
      unfold branchPrintedResidual
      rw [allEdgeResidual_history]
      rcases coordinate with ⟨atom, branch⟩
      cases branch <;> exact equal
    obtain ⟨coordinates, decoded⟩ := exists_decoded_of_zero
      schedule hpath presentations first second epsilon bottom outputs zero
    refine ⟨coordinates, ?_, ?_⟩
    · change decodedOutputs schedule hpath presentations first second bottom coordinates ∈
        definition73FixedBottomPrintedStrictStratum hpath presentations bottom
      rw [decoded]
      exact strict
    · change projectResidual hpath presentations first second
        (definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon bottom
          (decodedOutputs schedule hpath presentations first second bottom coordinates)) = residual
      rw [decoded, same, projectResidual_insertConsumedZero]

theorem fullInverse_insert_reduced (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M) (coordinates : U)
    (strict : coordinates ∈ strictStratum schedule hpath presentations first second bottom) :
    (definition73FixedBottomLiteralPrintedResidualOpenPartialHomeomorph
      schedule hpath presentations epsilon bottom).symm
        (insertConsumedZero hpath presentations first second
          (reducedResidual schedule hpath presentations first second epsilon bottom coordinates)) =
      decodedOutputs schedule hpath presentations first second bottom coordinates := by
  let full := definition73FixedBottomLiteralPrintedResidualOpenPartialHomeomorph
    schedule hpath presentations epsilon bottom
  have readers := definition73FixedBottomLiteralPrintedResidualOpenPartialHomeomorph_coordinates
    schedule hpath presentations epsilon bottom
  have source : decodedOutputs schedule hpath presentations first second bottom coordinates ∈ full.source := by
    rw [readers.2.1]
    exact strict
  have inverse := full.left_inv source
  rw [readers.1, fullResidual_eq_insertReduced] at inverse
  exact inverse

theorem inverse_on_image (epsilon : ℝ) (bottom : Definition73BottomEndPhaseConfiguration d M)
    (residual : U)
    (target : insertConsumedZero hpath presentations first second residual ∈
      definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon bottom ''
        definition73FixedBottomPrintedStrictStratum hpath presentations bottom) :
    let outputs := (definition73FixedBottomLiteralPrintedResidualOpenPartialHomeomorph
      schedule hpath presentations epsilon bottom).symm
        (insertConsumedZero hpath presentations first second residual)
    let coordinates := projectResidual hpath presentations first second outputs
    coordinates ∈ strictStratum schedule hpath presentations first second bottom ∧
      decodedOutputs schedule hpath presentations first second bottom coordinates = outputs ∧
      reducedResidual schedule hpath presentations first second epsilon bottom coordinates = residual := by
  have member : residual ∈ reducedResidual schedule hpath presentations first second epsilon bottom ''
      strictStratum schedule hpath presentations first second bottom := by
    rw [image_strictStratum]
    exact target
  obtain ⟨coordinates, strict, same⟩ := member
  have inverse := fullInverse_insert_reduced
    schedule hpath presentations first second epsilon bottom coordinates strict
  rw [same] at inverse
  dsimp only
  rw [inverse, project_decodedOutputs]
  exact ⟨strict, rfl, same⟩

private instance union_standardBorel : StandardBorelSpace U := by
  letI : StandardBorelSpace (PhasePoint d) := by infer_instance
  change StandardBorelSpace
    ((ComplementVectorCoordinate hpath presentations first second → PhasePoint d) × (M.Atom → ℝ))
  infer_instance

theorem measurable_reducedResidual_joint (epsilon : ℝ) :
    Measurable (fun input : Definition73BottomEndPhaseConfiguration d M × U =>
      reducedResidual schedule hpath presentations first second epsilon input.1 input.2) := by
  have history : Measurable (fun input : Definition73BottomEndPhaseConfiguration d M × U =>
      (input.1, decodedOutputs schedule hpath presentations first second input.1 input.2)) :=
    measurable_fst.prodMk (measurable_decodedOutputs schedule hpath presentations first second)
  have printed := Measurable.comp
    (g := definition73PrintedHistoryResidual hpath presentations epsilon)
    (f := fun input : Definition73BottomEndPhaseConfiguration d M × U =>
      (input.1, decodedOutputs schedule hpath presentations first second input.1 input.2))
    (measurable_definition73PrintedHistoryResidual hpath presentations epsilon) history
  have literal : Measurable (fun input : Definition73BottomEndPhaseConfiguration d M × U =>
      definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon input.1
        (decodedOutputs schedule hpath presentations first second input.1 input.2)) :=
    (definition73PrintedHistoryRadiusResidualMeasurableEquiv
      (M := M) (d := d) epsilon).measurable.comp printed.snd
  exact (measurable_projectResidual hpath presentations first second).comp literal

theorem measurableSet_strictStratum (bottom : Definition73BottomEndPhaseConfiguration d M) :
    MeasurableSet (strictStratum schedule hpath presentations first second bottom) := by
  exact (measurableSet_definition73PrintedHistoryStrictStratum hpath presentations).preimage
    (f := fun coordinates : U =>
      (bottom, decodedOutputs schedule hpath presentations first second bottom coordinates))
    (measurable_const.prodMk
      ((measurable_decodedOutputs schedule hpath presentations first second).comp
        (g := fun input : Definition73BottomEndPhaseConfiguration d M × U =>
          decodedOutputs schedule hpath presentations first second input.1 input.2)
        (f := fun coordinates : U => (bottom, coordinates))
        (measurable_const.prodMk measurable_id)))

theorem injOn_reducedResidual (epsilon : ℝ) (bottom : Definition73BottomEndPhaseConfiguration d M) :
    Set.InjOn (reducedResidual schedule hpath presentations first second epsilon bottom)
      (strictStratum schedule hpath presentations first second bottom) := by
  intro left leftStrict right rightStrict equal
  have leftInverse := fullInverse_insert_reduced
    schedule hpath presentations first second epsilon bottom left leftStrict
  have rightInverse := fullInverse_insert_reduced
    schedule hpath presentations first second epsilon bottom right rightStrict
  rw [equal] at leftInverse
  have decoded := leftInverse.symm.trans rightInverse
  have projected := congrArg (projectResidual hpath presentations first second) decoded
  simpa only [project_decodedOutputs] using projected

/-- Any measurable event in the actual strict domain has a measurable
EXACT residual image. The event may couple every complementary coordinate. -/
theorem measurableSet_reducedResidual_image (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M) (event : Set U)
    (measurable : MeasurableSet event)
    (strict : event ⊆ strictStratum schedule hpath presentations first second bottom) :
    MeasurableSet (reducedResidual schedule hpath presentations first second epsilon bottom '' event) := by
  exact measurable.image_of_measurable_injOn
    ((measurable_reducedResidual_joint schedule hpath presentations first second epsilon).comp
      (g := fun input : Definition73BottomEndPhaseConfiguration d M × U =>
        reducedResidual schedule hpath presentations first second epsilon input.1 input.2)
      (f := fun coordinates : U => (bottom, coordinates))
      (measurable_const.prodMk measurable_id))
    ((injOn_reducedResidual schedule hpath presentations first second epsilon bottom).mono strict)

end

end Boltzmann.Molecule.ActualUnionResidualImage
