module

public import Boltzmann.HardSphere.LayerCutOccurrenceFibers
public import Boltzmann.HardSphere.LayerCutCandidateLinkRecovery

/-!
# Exact original lifespans of actual cut-sequence candidate lines

Every stored original start and last physical layer is supplied as a real
occurrence by the original all-line lifespan condition. The complete owner
occurrence equivalence and actual interval bounds then identify the true
minimum and maximum occurrence indices. Finally the original physical
finish and root sentinel cases are kept separate when evaluating the last
cut's finish data. The bounds-independent exact code preserves the complete
finish constructor, not merely its numerical endpoint or support set.

Source: Definition 3.1(5), pages 25--27; Definition 3.18, pages 31--32;
and the original lifespan recovery in (5.87)--(5.88), pages 57--58. All
atom-free lines are retained by the supplied source ExactF lifespan field.
No edge recovery, target incidence isomorphism or class equality is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable (parameters : Proposition325Parameters)
variable (ell : PositiveCumulantLayerIndex parameters.L)
variable (M : LabeledMolecule)
variable (representative : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M)

private def cutOwnerIndexOfOccurrence
    (owner : Equation588PushoutLine (layerCutExactRegularSequence parameters ell M representative))
    (layer : AtomLayer M.data.layers.bounds)
    (occurs : M.data.layers.LineOccursAt
      (layerCutPushoutLineEquivOriginalLine parameters ell M representative owner) layer) :
    Equation588PushoutLineOccurrenceIndex
      (layerCutExactRegularSequence parameters ell M representative) owner :=
  equation588PushoutLineOccurrenceEquivIndex _ owner
    ((layerCutOwnerOccurrenceEquiv parameters ell M representative owner).symm
      ⟨⟨layer, ⟨_, (M.data.layers.mem_linesOccurringAt layer _).mpr occurs⟩⟩, rfl⟩)

private theorem cutOwnerIndexOfOccurrence_value
    (owner : Equation588PushoutLine (layerCutExactRegularSequence parameters ell M representative))
    (layer : AtomLayer M.data.layers.bounds)
    (occurs : M.data.layers.LineOccursAt
      (layerCutPushoutLineEquivOriginalLine parameters ell M representative owner) layer) :
    (cutOwnerIndexOfOccurrence parameters ell M representative owner layer occurs).1.1 =
      layer.1 :=
  layerCutOwnerOccurrenceEquiv_symm_layer parameters ell M representative owner _

private theorem cutOwnerIndex_bounds
    (owner : Equation588PushoutLine (layerCutExactRegularSequence parameters ell M representative))
    (index : Equation588PushoutLineOccurrenceIndex
      (layerCutExactRegularSequence parameters ell M representative) owner) :
    (M.data.layers.startLayer
        (layerCutPushoutLineEquivOriginalLine parameters ell M representative owner)).1 ≤ index.1.1 ∧
      index.1.1 ≤ (M.data.layers.finishLayer
        (layerCutPushoutLineEquivOriginalLine parameters ell M representative owner)).endpointIndex ∧
      index.1.1 ≤ M.data.layers.bounds.ellHi := by
  let occurrence := (equation588PushoutLineOccurrenceEquivIndex
    (layerCutExactRegularSequence parameters ell M representative) owner).symm index
  let original := layerCutOwnerOccurrenceEquiv parameters ell M representative owner occurrence
  have occurs := (M.data.layers.lineOccursAt_iff_endpointIndex original.1.2.1 original.1.1).mp
    ((M.data.layers.mem_linesOccurringAt original.1.1 original.1.2.1).mp original.1.2.2)
  have sameOwner := original.2
  rw [sameOwner] at occurs
  have sameIndex : original.1.1.1 = index.1.1 :=
    (layerCutOwnerOccurrenceEquiv_layer parameters ell M representative owner occurrence).trans
      (congrArg Subtype.val (equation588PushoutLineOccurrenceEquivIndex_symm_piece _ owner index))
  have physicalBound := AtomLayer.le_upper original.1.1
  rw [sameIndex] at occurs physicalBound
  exact ⟨occurs.1, occurs.2, physicalBound⟩

/-- The minimum of the COMPLETE owner occurrence carrier is the actual
stored original start, witnessed even when the line carries no atom. -/
theorem layerCutFirstOccurrenceIndex_eq_start
    (owner : Equation588PushoutLine (layerCutExactRegularSequence parameters ell M representative)) :
    (equation588FirstOccurrenceIndex
      (layerCutExactRegularSequence parameters ell M representative) owner).1.1 =
      (M.data.layers.startLayer
        (layerCutPushoutLineEquivOriginalLine parameters ell M representative owner)).1 := by
  let line := layerCutPushoutLineEquivOriginalLine parameters ell M representative owner
  have occurs : M.data.layers.LineOccursAt line (M.data.layers.startLayer line) :=
    ⟨le_rfl, representative.allParticleLinesHaveNonemptyLifespan line⟩
  let index := cutOwnerIndexOfOccurrence parameters ell M representative owner
    (M.data.layers.startLayer line) occurs
  apply Nat.le_antisymm
  · have bound := equation588FirstOccurrenceIndex_le
      (layerCutExactRegularSequence parameters ell M representative) owner index
    change (equation588FirstOccurrenceIndex _ owner).1.1 ≤ index.1.1 at bound
    exact bound.trans_eq (cutOwnerIndexOfOccurrence_value
      parameters ell M representative owner (M.data.layers.startLayer line) occurs)
  · exact (cutOwnerIndex_bounds parameters ell M representative owner _).1

/-- The maximum literal occurrence is the original physical finish, or
the original highest physical layer when the finish is the root sentinel. -/
theorem layerCutLastOccurrenceIndex_eq_lastPhysical
    (owner : Equation588PushoutLine (layerCutExactRegularSequence parameters ell M representative)) :
    (equation588LastOccurrenceIndex
      (layerCutExactRegularSequence parameters ell M representative) owner).1.1 =
      match M.data.layers.finishLayer
          (layerCutPushoutLineEquivOriginalLine parameters ell M representative owner) with
      | .physical last => last.1
      | .rootSentinel => M.data.layers.bounds.ellHi := by
  let line := layerCutPushoutLineEquivOriginalLine parameters ell M representative owner
  have bounds := cutOwnerIndex_bounds parameters ell M representative owner
    (equation588LastOccurrenceIndex
      (layerCutExactRegularSequence parameters ell M representative) owner)
  cases finish : M.data.layers.finishLayer line with
  | physical last =>
      have span := representative.allParticleLinesHaveNonemptyLifespan line
      rw [finish] at span
      have occurs : M.data.layers.LineOccursAt line last := ⟨span, by simp [finish, FinishLayer.Contains]⟩
      let index := cutOwnerIndexOfOccurrence parameters ell M representative owner last occurs
      have bound := equation588LastOccurrenceIndex_ge
        (layerCutExactRegularSequence parameters ell M representative) owner index
      change index.1.1 ≤ (equation588LastOccurrenceIndex _ owner).1.1 at bound
      have indexValue := cutOwnerIndexOfOccurrence_value parameters ell M representative owner last occurs
      change (M.data.layers.startLayer line).1 ≤ _ ∧
        _ ≤ (M.data.layers.finishLayer line).endpointIndex ∧ _ at bounds
      rw [finish] at bounds
      change (equation588LastOccurrenceIndex _ owner).1.1 = last.1
      exact Nat.le_antisymm bounds.2.1 (indexValue.symm.trans_le bound)
  | rootSentinel =>
      have occurs : M.data.layers.LineOccursAt line M.data.layers.bounds.top :=
        ⟨AtomLayer.le_upper (M.data.layers.startLayer line), by simp [finish, FinishLayer.Contains]⟩
      let index := cutOwnerIndexOfOccurrence parameters ell M representative owner
        M.data.layers.bounds.top occurs
      have bound := equation588LastOccurrenceIndex_ge
        (layerCutExactRegularSequence parameters ell M representative) owner index
      change index.1.1 ≤ (equation588LastOccurrenceIndex _ owner).1.1 at bound
      have indexValue := cutOwnerIndexOfOccurrence_value parameters ell M representative owner
        M.data.layers.bounds.top occurs
      change (equation588LastOccurrenceIndex _ owner).1.1 = M.data.layers.bounds.ellHi
      exact Nat.le_antisymm bounds.2.2 (indexValue.symm.trans_le bound)

/-- Actual raw-line recovery preserves the exact original start-layer index. -/
theorem layerCutCandidate_startLayer
    (line : (equation588CandidateRawIncidence
      (layerCutExactRegularSequence parameters ell M representative)).Line) :
    ((equation588CandidateMoleculeData
      (layerCutExactRegularSequence parameters ell M representative)).layers.startLayer line).1 =
      (M.data.layers.startLayer
        (layerCutCandidateRawLineEquiv parameters ell M representative line)).1 :=
  layerCutFirstOccurrenceIndex_eq_start parameters ell M representative
    ((equation588PushoutLineEquivIdentity
      (layerCutExactRegularSequence parameters ell M representative)).symm line)

/-- Actual raw-line recovery preserves the FULL original finish constructor
and physical index, distinguishing the root sentinel from every physical layer. -/
theorem layerCutCandidate_finishLayer
    (line : (equation588CandidateRawIncidence
      (layerCutExactRegularSequence parameters ell M representative)).Line) :
    FinishLayer.exactCode ((equation588CandidateMoleculeData
      (layerCutExactRegularSequence parameters ell M representative)).layers.finishLayer line) =
      FinishLayer.exactCode (M.data.layers.finishLayer
        (layerCutCandidateRawLineEquiv parameters ell M representative line)) := by
  let sequence := layerCutExactRegularSequence parameters ell M representative
  let owner := (equation588PushoutLineEquivIdentity sequence).symm line
  let originalLine := layerCutPushoutLineEquivOriginalLine parameters ell M representative owner
  let occurrence := equation588CandidateLastOccurrence sequence line
  let physical := layerCutSourcePhysicalLayer parameters ell M representative occurrence.1.1
  have sameOwner : ((M.data.layerCutLineEquivIdentity physical).symm occurrence.1.2).1 =
      originalLine :=
    layerCutOwnerOccurrenceEquiv_rawLine parameters ell M representative owner occurrence
  have sameIndex : occurrence.1.1.1 = (equation588LastOccurrenceIndex sequence owner).1.1 :=
    congrArg Subtype.val (equation588PushoutLineOccurrenceEquivIndex_symm_piece sequence owner _)
  have lastIndex := layerCutLastOccurrenceIndex_eq_lastPhysical parameters ell M representative owner
  have sourceFinish : (sequence.pieces occurrence.1.1).1.data.layers.finishLayer occurrence.1.2 =
      if M.data.layers.LineCrossesAt originalLine physical then .rootSentinel
      else .physical (M.data.layerCutSoleLayer physical) := by
    change (if M.data.layers.LineCrossesAt
      ((M.data.layerCutLineEquivIdentity physical).symm occurrence.1.2).1 physical then _ else _) = _
    rw [sameOwner]
    rfl
  change FinishLayer.exactCode (equation588CandidateFinishLayer sequence line) =
    FinishLayer.exactCode (M.data.layers.finishLayer originalLine)
  unfold equation588CandidateFinishLayer Section15StructuralEngine.equation588CandidateFinishLayer
  dsimp only
  erw [sourceFinish]
  change (equation588LastOccurrenceIndex sequence owner).1.1 =
    (match M.data.layers.finishLayer originalLine with
      | .physical last => last.1
      | .rootSentinel => M.data.layers.bounds.ellHi) at lastIndex
  cases finish : M.data.layers.finishLayer originalLine with
  | physical last =>
      rw [finish] at lastIndex
      have currentIndex : physical.1 = last.1 := sameIndex.trans lastIndex
      have notCrossing : ¬ M.data.layers.LineCrossesAt originalLine physical := by
        intro crossing
        have bound := ((M.data.layers.lineCrossesAt_iff_endpointIndex originalLine physical).mp crossing).2
        rw [finish] at bound
        change physical.1 + 1 ≤ last.1 at bound
        omega
      rw [ite_eq_right notCrossing]
      exact congrArg some (sameIndex.trans lastIndex)
  | rootSentinel =>
      rw [finish] at lastIndex
      have currentIndex : physical.1 = M.data.layers.bounds.ellHi := sameIndex.trans lastIndex
      have crossing : M.data.layers.LineCrossesAt originalLine physical := by
        refine ⟨?_, ?_⟩
        · rw [currentIndex]
          exact AtomLayer.le_upper (M.data.layers.startLayer originalLine)
        · simp [finish, FinishLayer.StrictlyAfter]
      rw [ite_eq_left crossing]
      rfl

end

end Boltzmann.HardSphere
