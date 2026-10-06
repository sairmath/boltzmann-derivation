module

public import Boltzmann.HardSphere.Equation588OrderedRawTraversalFold
public import Boltzmann.HardSphere.Equation588CandidateMixedEndpointForms

/-!
# Equation (5.88): ordered raw traversal fold endpoints

This module aligns the head and last elements of the attached ordered
nonempty-occurrence list with the established first and last occurrence
indices.  It then identifies the chosen endpoint source-segment targets and
presents the complete right-associated splice fold with the candidate raw
line-end selectors as its dependent bottom and top endpoints.

The attached-list endpoint proofs use the exact map-value equality, while the
literal source occurrences are recovered only through the explicit
occurrence/index equivalence.  Endpoint target equalities retain their
pointwise first/last source survival witnesses; no list length, cardinality,
or aggregate identity is used to infer a termwise fact.  The final dependent
sigma retains the implementation start atom and the fully typed raw
`LineTraversal`.

This module does not prove global owned-edge coverage, edge or atom nodup for
the full fold, `FormsOrientedLinePath`, `LinePathWellFormed`, layer or
molecule data, or equation (5.88).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
namespace Section15StructuralEngine

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
variable
  (sequence : Section15StructuralSequence parameters ell H)
variable (owner : Equation588PushoutLine sequence)

/-- The first attached pointwise-nonempty occurrence index. -/
abbrev Equation588FirstAttachedNonemptyIndex
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    Equation588NonemptyOccurrenceIndex sequence owner :=
  (equation588OrderedNonemptyOccurrenceIndicesAttached sequence owner).head
    ((equation588OrderedNonemptyOccurrenceIndicesAttached_ne_nil_iff
      sequence owner).mpr hasNonempty)

/-- The last attached pointwise-nonempty occurrence index. -/
abbrev Equation588LastAttachedNonemptyIndex
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    Equation588NonemptyOccurrenceIndex sequence owner :=
  (equation588OrderedNonemptyOccurrenceIndicesAttached sequence owner).getLast
    ((equation588OrderedNonemptyOccurrenceIndicesAttached_ne_nil_iff
      sequence owner).mpr hasNonempty)

/-- The first attached index forgets to the existing least nonempty index. -/
theorem equation588FirstAttachedNonemptyIndex_val
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    (Equation588FirstAttachedNonemptyIndex sequence owner hasNonempty).1 =
      equation588FirstNonemptyOccurrenceIndex
        sequence owner hasNonempty := by
  let attached :=
    equation588OrderedNonemptyOccurrenceIndicesAttached sequence owner
  have attachedNe : attached ≠ [] :=
    (equation588OrderedNonemptyOccurrenceIndicesAttached_ne_nil_iff
      sequence owner).mpr hasNonempty
  have mappedNe : attached.map Subtype.val ≠ [] := by
    simpa using attachedNe
  calc
    (attached.head attachedNe).1 =
        (attached.map Subtype.val).head mappedNe :=
      (List.head_map mappedNe).symm
    _ = (equation588OrderedNonemptyOccurrenceIndices sequence owner).head
          ((equation588OrderedNonemptyOccurrenceIndices_ne_nil_iff
            sequence owner).mpr hasNonempty) := by
      simp only [attached,
        equation588OrderedNonemptyOccurrenceIndicesAttached_map_val]
    _ = equation588FirstNonemptyOccurrenceIndex
          sequence owner hasNonempty :=
      (equation588FirstNonemptyOccurrenceIndex_eq_head_ordered
        sequence owner hasNonempty).symm

/-- The last attached index forgets to the existing greatest nonempty index. -/
theorem equation588LastAttachedNonemptyIndex_val
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    (Equation588LastAttachedNonemptyIndex sequence owner hasNonempty).1 =
      equation588LastNonemptyOccurrenceIndex sequence owner hasNonempty := by
  let attached :=
    equation588OrderedNonemptyOccurrenceIndicesAttached sequence owner
  have attachedNe : attached ≠ [] :=
    (equation588OrderedNonemptyOccurrenceIndicesAttached_ne_nil_iff
      sequence owner).mpr hasNonempty
  have mappedNe : attached.map Subtype.val ≠ [] := by
    simpa using attachedNe
  calc
    (attached.getLast attachedNe).1 =
        (attached.map Subtype.val).getLast mappedNe :=
      (List.getLast_map mappedNe).symm
    _ = (equation588OrderedNonemptyOccurrenceIndices sequence owner).getLast
          ((equation588OrderedNonemptyOccurrenceIndices_ne_nil_iff
            sequence owner).mpr hasNonempty) := by
      simp only [attached,
        equation588OrderedNonemptyOccurrenceIndicesAttached_map_val]
    _ = equation588LastNonemptyOccurrenceIndex
          sequence owner hasNonempty :=
      (equation588LastNonemptyOccurrenceIndex_eq_getLast_ordered
        sequence owner hasNonempty).symm

/-- The occurrence decoded from the first attached index is exactly the
existing first nonempty occurrence, through the explicit equivalence. -/
theorem equation588FirstAttachedOccurrence_eq_firstNonemptyOccurrence
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    Equation588OccurrenceOfNonemptyIndex sequence owner
        (Equation588FirstAttachedNonemptyIndex sequence owner hasNonempty) =
      equation588FirstNonemptyOccurrence sequence owner hasNonempty := by
  apply (equation588PushoutLineOccurrenceEquivIndex sequence owner).injective
  rw [equation588OccurrenceOfIndex_index,
    equation588FirstNonemptyOccurrence_equivIndex,
    equation588FirstAttachedNonemptyIndex_val]

/-- The occurrence decoded from the last attached index is exactly the
existing last nonempty occurrence, through the explicit equivalence. -/
theorem equation588LastAttachedOccurrence_eq_lastNonemptyOccurrence
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    Equation588OccurrenceOfNonemptyIndex sequence owner
        (Equation588LastAttachedNonemptyIndex sequence owner hasNonempty) =
      equation588LastNonemptyOccurrence sequence owner hasNonempty := by
  apply (equation588PushoutLineOccurrenceEquivIndex sequence owner).injective
  rw [equation588OccurrenceOfIndex_index,
    equation588LastNonemptyOccurrence_equivIndex,
    equation588LastAttachedNonemptyIndex_val]

/-- The recursive last-of-cons selector is the literal last element of its
nonempty cons list. -/
theorem equation588LastOfCons_eq_getLast {alpha : Type*}
    (head : alpha) (tail : List alpha) :
    equation588LastOfCons head tail =
      (head :: tail).getLast (by simp) := by
  induction tail generalizing head with
  | nil => rfl
  | cons next rest ih =>
      simpa [equation588LastOfCons] using ih next

/-- The last index used by the complete attached-list fold is exactly the
attached list's last element. -/
theorem equation588FullFoldLastIndex_eq_lastAttached
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    equation588LastOfCons
        (Equation588FirstAttachedNonemptyIndex sequence owner hasNonempty)
        (equation588OrderedNonemptyOccurrenceIndicesAttached
          sequence owner).tail =
      Equation588LastAttachedNonemptyIndex sequence owner hasNonempty := by
  let attached :=
    equation588OrderedNonemptyOccurrenceIndicesAttached sequence owner
  have attachedNe : attached ≠ [] :=
    (equation588OrderedNonemptyOccurrenceIndicesAttached_ne_nil_iff
      sequence owner).mpr hasNonempty
  have lastEq := equation588LastOfCons_eq_getLast
    (attached.head attachedNe) attached.tail
  simpa only [List.cons_head_tail attachedNe] using lastEq

/-- The chosen segment at the head of the full attached list starts on the
exact candidate raw first-bottom source slot. -/
theorem equation588ChosenFirstSegmentIncoming_eq_candidateFirstBottom
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    Equation588ChosenSourceSegmentIncoming sequence owner
        (Equation588FirstAttachedNonemptyIndex
          sequence owner hasNonempty) =
      equation588CandidateRawFirstBottomEdge owner hasNonempty := by
  let firstIndex :=
    Equation588FirstAttachedNonemptyIndex sequence owner hasNonempty
  let occurrence :=
    Equation588OccurrenceOfNonemptyIndex sequence owner firstIndex
  let data := equation588ChosenSourceSegmentData sequence owner firstIndex
  have occurrenceNonempty :
      ¬ Equation588PushoutLineOccurrenceIsEmpty occurrence :=
    equation588OccurrenceOfIndex_nonempty
      sequence owner firstIndex.1 firstIndex.2
  have noEarlier :
      ¬ ∃ lower : Equation588PushoutLineOccurrenceIndex sequence owner,
        Equation588PushoutLineOccurrenceIndexIsNonempty
            sequence owner lower ∧
          lower < equation588PushoutLineOccurrenceEquivIndex
            sequence owner occurrence := by
    rintro ⟨lower, lowerNonempty, lowerLt⟩
    have lowerLtFirst : lower < firstIndex.1 := by
      simpa only [occurrence, Equation588OccurrenceOfNonemptyIndex,
        equation588OccurrenceOfIndex_index] using lowerLt
    change lower <
      (Equation588FirstAttachedNonemptyIndex sequence owner hasNonempty).1
        at lowerLtFirst
    rw [equation588FirstAttachedNonemptyIndex_val] at lowerLtFirst
    exact (equation588_no_nonemptyOccurrenceIndex_before_first
      sequence owner hasNonempty lower lowerLtFirst) lowerNonempty
  rcases
      Equation588CandidateRawTraversalSegment.incoming_target_eq_source_of_no_earlier
        occurrence occurrenceNonempty data.rawSegment noEarlier with
    ⟨survives, targetEq⟩
  have occurrenceEq : occurrence =
      equation588FirstNonemptyOccurrence sequence owner hasNonempty := by
    exact equation588FirstAttachedOccurrence_eq_firstNonemptyOccurrence
      sequence owner hasNonempty
  change Equation588ChosenSourceSegmentIncoming sequence owner firstIndex =
      equation588GlobalEdgeSlotEquivIdentity sequence
        (Sum.inl ⟨equation588PushoutLineOccurrenceBottomEdge occurrence,
          survives⟩) at targetEq
  have slotEq :
      equation588GlobalEdgeSlotEquivIdentity sequence
          (Sum.inl ⟨equation588PushoutLineOccurrenceBottomEdge occurrence,
            survives⟩) =
        equation588CandidateRawFirstBottomEdge owner hasNonempty := by
    rw [equation588CandidateRawFirstBottomEdge]
    apply congrArg (equation588GlobalEdgeSlotEquivIdentity sequence)
    apply congrArg Sum.inl
    apply Subtype.ext
    change equation588PushoutLineOccurrenceBottomEdge occurrence =
      equation588PushoutLineOccurrenceBottomEdge
        (equation588FirstNonemptyOccurrence sequence owner hasNonempty)
    exact congrArg equation588PushoutLineOccurrenceBottomEdge occurrenceEq
  exact targetEq.trans slotEq

/-- The chosen segment at the last element of the full attached list ends on
the exact candidate raw last-top source slot. -/
theorem equation588ChosenLastSegmentTop_eq_candidateLastTop
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    Equation588ChosenSourceSegmentTop sequence owner
        (Equation588LastAttachedNonemptyIndex sequence owner hasNonempty) =
      equation588CandidateRawLastTopEdge owner hasNonempty := by
  let lastIndex :=
    Equation588LastAttachedNonemptyIndex sequence owner hasNonempty
  let occurrence :=
    Equation588OccurrenceOfNonemptyIndex sequence owner lastIndex
  let data := equation588ChosenSourceSegmentData sequence owner lastIndex
  have occurrenceNonempty :
      ¬ Equation588PushoutLineOccurrenceIsEmpty occurrence :=
    equation588OccurrenceOfIndex_nonempty
      sequence owner lastIndex.1 lastIndex.2
  have noLater :
      ¬ ∃ upper : Equation588PushoutLineOccurrenceIndex sequence owner,
        Equation588PushoutLineOccurrenceIndexIsNonempty
            sequence owner upper ∧
          equation588PushoutLineOccurrenceEquivIndex
              sequence owner occurrence < upper := by
    rintro ⟨upper, upperNonempty, lastLt⟩
    have lastLtUpper : lastIndex.1 < upper := by
      simpa only [occurrence, Equation588OccurrenceOfNonemptyIndex,
        equation588OccurrenceOfIndex_index] using lastLt
    change
      (Equation588LastAttachedNonemptyIndex sequence owner hasNonempty).1 <
        upper at lastLtUpper
    rw [equation588LastAttachedNonemptyIndex_val] at lastLtUpper
    exact (equation588_no_nonemptyOccurrenceIndex_after_last
      sequence owner hasNonempty upper lastLtUpper) upperNonempty
  rcases
      Equation588CandidateRawTraversalSegment.top_target_eq_source_of_no_later
        occurrence occurrenceNonempty data.rawSegment noLater with
    ⟨survives, targetEq⟩
  have occurrenceEq : occurrence =
      equation588LastNonemptyOccurrence sequence owner hasNonempty := by
    exact equation588LastAttachedOccurrence_eq_lastNonemptyOccurrence
      sequence owner hasNonempty
  change Equation588ChosenSourceSegmentTop sequence owner lastIndex =
      equation588GlobalEdgeSlotEquivIdentity sequence
        (Sum.inl ⟨equation588PushoutLineOccurrenceTopEdge occurrence,
          survives⟩) at targetEq
  have slotEq :
      equation588GlobalEdgeSlotEquivIdentity sequence
          (Sum.inl ⟨equation588PushoutLineOccurrenceTopEdge occurrence,
            survives⟩) =
        equation588CandidateRawLastTopEdge owner hasNonempty := by
    rw [equation588CandidateRawLastTopEdge]
    apply congrArg (equation588GlobalEdgeSlotEquivIdentity sequence)
    apply congrArg Sum.inl
    apply Subtype.ext
    change equation588PushoutLineOccurrenceTopEdge occurrence =
      equation588PushoutLineOccurrenceTopEdge
        (equation588LastNonemptyOccurrence sequence owner hasNonempty)
    exact congrArg equation588PushoutLineOccurrenceTopEdge occurrenceEq
  exact targetEq.trans slotEq

/-- The full attached list is its selected first element followed by its
literal tail. -/
theorem equation588Attached_eq_first_cons_tail
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    equation588OrderedNonemptyOccurrenceIndicesAttached sequence owner =
      Equation588FirstAttachedNonemptyIndex sequence owner hasNonempty ::
        (equation588OrderedNonemptyOccurrenceIndicesAttached
          sequence owner).tail := by
  exact (List.cons_head_tail
    ((equation588OrderedNonemptyOccurrenceIndicesAttached_ne_nil_iff
      sequence owner).mpr hasNonempty)).symm

/-- The complete right-associated splice fold over every attached nonempty
occurrence, with its chosen dependent source-segment endpoints exposed. -/
def equation588OrderedRawTraversalFull
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    (equation588CandidateRawIncidence sequence).LineTraversal
      (Equation588ChosenSourceSegmentIncoming sequence owner
        (Equation588FirstAttachedNonemptyIndex sequence owner hasNonempty))
      (Equation588ChosenSourceSegmentStartAtom sequence owner
        (Equation588FirstAttachedNonemptyIndex sequence owner hasNonempty))
      (Equation588ChosenSourceSegmentTop sequence owner
        (equation588LastOfCons
          (Equation588FirstAttachedNonemptyIndex sequence owner hasNonempty)
          (equation588OrderedNonemptyOccurrenceIndicesAttached
            sequence owner).tail)) :=
  equation588OrderedRawTraversalFold sequence owner []
    (Equation588FirstAttachedNonemptyIndex sequence owner hasNonempty)
    (equation588OrderedNonemptyOccurrenceIndicesAttached sequence owner).tail
    (equation588Attached_eq_first_cons_tail sequence owner hasNonempty)

/-- The top endpoint index of the complete fold is the chosen last attached
segment, hence its target is the exact candidate raw last-top slot. -/
theorem equation588ChosenFullFoldTop_eq_candidateLastTop
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    Equation588ChosenSourceSegmentTop sequence owner
        (equation588LastOfCons
          (Equation588FirstAttachedNonemptyIndex sequence owner hasNonempty)
          (equation588OrderedNonemptyOccurrenceIndicesAttached
            sequence owner).tail) =
      equation588CandidateRawLastTopEdge owner hasNonempty := by
  rw [equation588FullFoldLastIndex_eq_lastAttached]
  exact equation588ChosenLastSegmentTop_eq_candidateLastTop
    sequence owner hasNonempty

/-- The complete attached-list fold is a candidate raw traversal from the
selected candidate bottom end to the selected candidate top end.  The start
atom remains explicit because it is the chosen first source segment's atom. -/
theorem equation588OrderedRawTraversalFull_selectedEndpoints
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    Nonempty (Σ startAtom : (equation588CandidateRawIncidence sequence).Atom,
      (equation588CandidateRawIncidence sequence).LineTraversal
        (equation588CandidateRawIncidence_lineEndWellFormed sequence
          |>.bottomEndOf
            (equation588PushoutLineEquivIdentity sequence owner)).1
        startAtom
        (equation588CandidateRawIncidence_lineEndWellFormed sequence
          |>.topEndOf
            (equation588PushoutLineEquivIdentity sequence owner)).1) := by
  refine ⟨⟨Equation588ChosenSourceSegmentStartAtom sequence owner
    (Equation588FirstAttachedNonemptyIndex sequence owner hasNonempty), ?_⟩⟩
  rw [equation588CandidateRaw_mixed_bottomEndOf_eq_firstBottom
      owner hasNonempty,
    equation588CandidateRaw_mixed_topEndOf_eq_lastTop owner hasNonempty,
    ← equation588ChosenFirstSegmentIncoming_eq_candidateFirstBottom
      sequence owner hasNonempty,
    ← equation588ChosenFullFoldTop_eq_candidateLastTop
      sequence owner hasNonempty]
  exact equation588OrderedRawTraversalFull sequence owner hasNonempty

end

end Section15StructuralEngine

/-! Compatibility API: original regular types and computational entry points
are retained; their proofs and implementation reuse the structural engine. -/

open Boltzmann.Molecule

noncomputable abbrev Equation588FirstAttachedNonemptyIndex :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          (owner :
              @Equation588PushoutLine parameters ell H
                sequence) →
            @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
                sequence owner →
              @Equation588NonemptyOccurrenceIndex parameters ell H
                sequence owner :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.Equation588FirstAttachedNonemptyIndex parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588Attached_eq_first_cons_tail :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (hasNonempty :
      @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner),
    Eq.{1}
      (@equation588OrderedNonemptyOccurrenceIndicesAttached parameters ell H
        sequence owner)
      (List.cons.{0}
        (@Equation588FirstAttachedNonemptyIndex parameters ell H
          sequence owner hasNonempty)
        (List.tail.{0}
          (@equation588OrderedNonemptyOccurrenceIndicesAttached parameters ell H
            sequence owner))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588Attached_eq_first_cons_tail parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588ChosenFirstSegmentIncoming_eq_candidateFirstBottom :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (hasNonempty :
      @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner),
    Eq.{1}
      (@Equation588ChosenSourceSegmentIncoming parameters ell H
        sequence owner
        (@Equation588FirstAttachedNonemptyIndex parameters ell H
          sequence owner hasNonempty))
      (@equation588CandidateRawFirstBottomEdge parameters ell H
        sequence owner hasNonempty) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588ChosenFirstSegmentIncoming_eq_candidateFirstBottom parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588ChosenFullFoldTop_eq_candidateLastTop :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (hasNonempty :
      @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner),
    Eq.{1}
      (@Equation588ChosenSourceSegmentTop parameters ell H
        sequence owner
        (@equation588LastOfCons.{0}
          (@Equation588NonemptyOccurrenceIndex parameters ell H
            sequence owner)
          (@Equation588FirstAttachedNonemptyIndex parameters ell H
            sequence owner hasNonempty)
          (List.tail.{0}
            (@equation588OrderedNonemptyOccurrenceIndicesAttached parameters ell H
              sequence owner))))
      (@equation588CandidateRawLastTopEdge parameters ell H
        sequence owner hasNonempty) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588ChosenFullFoldTop_eq_candidateLastTop parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588FirstAttachedNonemptyIndex_val :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (hasNonempty :
      @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner),
    Eq.{1}
      (Subtype.val.{1}
        (@Equation588FirstAttachedNonemptyIndex parameters ell H
          sequence owner hasNonempty))
      (@equation588FirstNonemptyOccurrenceIndex parameters ell H
        sequence owner hasNonempty) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588FirstAttachedNonemptyIndex_val parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588FirstAttachedOccurrence_eq_firstNonemptyOccurrence :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (hasNonempty :
      @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner),
    Eq.{1}
      (@Equation588OccurrenceOfNonemptyIndex parameters ell H
        sequence owner
        (@Equation588FirstAttachedNonemptyIndex parameters ell H
          sequence owner hasNonempty))
      (@equation588FirstNonemptyOccurrence parameters ell H
        sequence owner hasNonempty) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588FirstAttachedOccurrence_eq_firstNonemptyOccurrence parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588LastAttachedNonemptyIndex :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          (owner :
              @Equation588PushoutLine parameters ell H
                sequence) →
            @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
                sequence owner →
              @Equation588NonemptyOccurrenceIndex parameters ell H
                sequence owner :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.Equation588LastAttachedNonemptyIndex parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588ChosenLastSegmentTop_eq_candidateLastTop :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (hasNonempty :
      @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner),
    Eq.{1}
      (@Equation588ChosenSourceSegmentTop parameters ell H
        sequence owner
        (@Equation588LastAttachedNonemptyIndex parameters ell H
          sequence owner hasNonempty))
      (@equation588CandidateRawLastTopEdge parameters ell H
        sequence owner hasNonempty) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588ChosenLastSegmentTop_eq_candidateLastTop parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588FullFoldLastIndex_eq_lastAttached :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (hasNonempty :
      @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner),
    Eq.{1}
      (@equation588LastOfCons.{0}
        (@Equation588NonemptyOccurrenceIndex parameters ell H
          sequence owner)
        (@Equation588FirstAttachedNonemptyIndex parameters ell H
          sequence owner hasNonempty)
        (List.tail.{0}
          (@equation588OrderedNonemptyOccurrenceIndicesAttached parameters ell H
            sequence owner)))
      (@Equation588LastAttachedNonemptyIndex parameters ell H
        sequence owner hasNonempty) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588FullFoldLastIndex_eq_lastAttached parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588LastAttachedNonemptyIndex_val :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (hasNonempty :
      @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner),
    Eq.{1}
      (Subtype.val.{1}
        (@Equation588LastAttachedNonemptyIndex parameters ell H
          sequence owner hasNonempty))
      (@equation588LastNonemptyOccurrenceIndex parameters ell H
        sequence owner hasNonempty) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588LastAttachedNonemptyIndex_val parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588LastAttachedOccurrence_eq_lastNonemptyOccurrence :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (hasNonempty :
      @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner),
    Eq.{1}
      (@Equation588OccurrenceOfNonemptyIndex parameters ell H
        sequence owner
        (@Equation588LastAttachedNonemptyIndex parameters ell H
          sequence owner hasNonempty))
      (@equation588LastNonemptyOccurrence parameters ell H
        sequence owner hasNonempty) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588LastAttachedOccurrence_eq_lastNonemptyOccurrence parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588LastOfCons_eq_getLast.{u_1} :
  ∀ {alpha : Type u_1} (head : alpha) (tail : List.{u_1} alpha),
    Eq.{u_1 + 1} (@equation588LastOfCons.{u_1} alpha head tail)
      (List.getLast.{u_1} (List.cons.{u_1} head tail)
        (of_eq_true
          (Eq.trans.{1}
            (congrArg.{1, 1} Not
              (eq_false' fun (h : Eq.{u_1 + 1} (List.cons.{u_1} head tail) List.nil.{u_1}) =>
                False.elim.{0} (noConfusion_of_Nat.{u_1 + 1} List.ctorIdx.{u_1} h)))
            not_false_eq_true))) :=
  @Section15StructuralEngine.equation588LastOfCons_eq_getLast.{u_1}

noncomputable abbrev equation588OrderedRawTraversalFull :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          (owner :
              @Equation588PushoutLine parameters ell H
                sequence) →
            (hasNonempty :
                @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
                  sequence owner) →
              RawIncidence.LineTraversal
                (@equation588CandidateRawIncidence parameters ell H
                  sequence)
                (@Equation588ChosenSourceSegmentIncoming parameters ell H
                  sequence owner
                  (@Equation588FirstAttachedNonemptyIndex parameters ell H
                    sequence owner
                    hasNonempty))
                (@Equation588ChosenSourceSegmentStartAtom parameters ell H
                  sequence owner
                  (@Equation588FirstAttachedNonemptyIndex parameters ell H
                    sequence owner
                    hasNonempty))
                (@Equation588ChosenSourceSegmentTop parameters ell H
                  sequence owner
                  (@equation588LastOfCons.{0}
                    (@Equation588NonemptyOccurrenceIndex parameters ell H
                      sequence owner)
                    (@Equation588FirstAttachedNonemptyIndex parameters ell H
                      sequence owner
                      hasNonempty)
                    (List.tail.{0}
                      (@equation588OrderedNonemptyOccurrenceIndicesAttached parameters ell H
                        sequence owner)))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedRawTraversalFull parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OrderedRawTraversalFull_selectedEndpoints :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence),
    @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner →
      Nonempty.{1}
        (Sigma.{0, 0}
          fun
            (startAtom :
              RawIncidence.Atom
                (@equation588CandidateRawIncidence parameters ell H
                  sequence)) =>
          RawIncidence.LineTraversal
            (@equation588CandidateRawIncidence parameters ell H
              sequence)
            (Subtype.val.{1}
              (RawIncidence.LineEndWellFormed.bottomEndOf
                (@equation588CandidateRawIncidence_lineEndWellFormed parameters ell H
                  sequence)
                (DFunLike.coe.{1, 1, 1}
                  (@equation588PushoutLineEquivIdentity parameters ell H
                    sequence)
                  owner)))
            startAtom
            (Subtype.val.{1}
              (RawIncidence.LineEndWellFormed.topEndOf
                (@equation588CandidateRawIncidence_lineEndWellFormed parameters ell H
                  sequence)
                (DFunLike.coe.{1, 1, 1}
                  (@equation588PushoutLineEquivIdentity parameters ell H
                    sequence)
                  owner)))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedRawTraversalFull_selectedEndpoints parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

end Boltzmann.HardSphere
