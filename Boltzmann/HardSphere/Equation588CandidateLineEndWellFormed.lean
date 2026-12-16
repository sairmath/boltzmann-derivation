module

public import Boltzmann.HardSphere.Equation588CandidateRawEndTransport
public import Boltzmann.HardSphere.Equation588GlobalLineEndpointOccurrence
public import Boltzmann.HardSphere.Equation588SourceEndConsumption

/-!
# Equation (5.88): candidate raw line-end well-formedness

This module selects the surviving bottom edge of the first nonempty occurrence
and the surviving top edge of the last nonempty occurrence on every mixed
pushout line.  It proves their raw endpoint and owner laws, then classifies
every candidate raw endpoint pointwise through the exact line-edge-fiber
equivalence.  Compression bonds are excluded by their edge form, and source
survival is discharged through the exact first/last extremality and endpoint
consumption theorems.  No endpoint uniqueness is inferred from an aggregate
cardinality identity.

For an all-empty pushout line, the established singleton raw edge is both the
bottom and top end.  These mixed and all-empty classifications give exact
singleton finset formulas and the complete candidate
`RawIncidence.LineEndWellFormed` certificate.  Arbitrary implementation
lines are decoded only through the inverse of the explicit pushout-line
equivalence.

This module does not prove `LinePathWellFormed`, construct layer or link data,
package a molecule or representative, or assert equation (5.88).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
namespace Section15StructuralEngine

open Boltzmann.Molecule

noncomputable section

/-! ## Explicit first-bottom and last-top source slots -/

/-- The surviving tagged bottom edge of the first nonempty occurrence. -/
def equation588FirstNonemptyBottomSurvivingEdge
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (owner : Equation588PushoutLine sequence)
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    Equation588SurvivingTaggedEdge sequence := by
  let occurrence :=
    equation588FirstNonemptyOccurrence sequence owner hasNonempty
  refine ⟨equation588PushoutLineOccurrenceBottomEdge occurrence,
    equation588FirstNonemptyOccurrence_bottomEdge_survives occurrence
      (equation588FirstNonemptyOccurrence_nonempty
        sequence owner hasNonempty) ?_⟩
  rintro ⟨earlier, earlierNonempty, earlierLt⟩
  have earlierNotNonempty :=
    equation588_no_nonemptyOccurrenceIndex_before_first
      sequence owner hasNonempty earlier (by
        simpa [occurrence] using earlierLt)
  exact earlierNotNonempty earlierNonempty

/-- The surviving tagged top edge of the last nonempty occurrence. -/
def equation588LastNonemptyTopSurvivingEdge
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (owner : Equation588PushoutLine sequence)
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    Equation588SurvivingTaggedEdge sequence := by
  let occurrence :=
    equation588LastNonemptyOccurrence sequence owner hasNonempty
  refine ⟨equation588PushoutLineOccurrenceTopEdge occurrence,
    equation588LastNonemptyOccurrence_topEdge_survives occurrence
      (equation588LastNonemptyOccurrence_nonempty
        sequence owner hasNonempty) ?_⟩
  rintro ⟨later, laterNonempty, laterLt⟩
  have laterNotNonempty :=
    equation588_no_nonemptyOccurrenceIndex_after_last
      sequence owner hasNonempty later (by
        simpa [occurrence] using laterLt)
  exact laterNotNonempty laterNonempty

/-- Implemented candidate raw bottom edge selected from the first nonempty
occurrence. -/
def equation588CandidateRawFirstBottomEdge
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (owner : Equation588PushoutLine sequence)
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    (equation588CandidateRawIncidence sequence).Edge :=
  equation588GlobalEdgeSlotEquivIdentity sequence
    (Sum.inl
      (equation588FirstNonemptyBottomSurvivingEdge owner hasNonempty))

/-- Implemented candidate raw top edge selected from the last nonempty
occurrence. -/
def equation588CandidateRawLastTopEdge
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (owner : Equation588PushoutLine sequence)
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    (equation588CandidateRawIncidence sequence).Edge :=
  equation588GlobalEdgeSlotEquivIdentity sequence
    (Sum.inl (equation588LastNonemptyTopSurvivingEdge owner hasNonempty))

@[simp] theorem equation588CandidateRawFirstBottomEdge_owner
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (owner : Equation588PushoutLine sequence)
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    (equation588CandidateRawIncidence sequence).lineOfEdge
        (equation588CandidateRawFirstBottomEdge owner hasNonempty) =
      equation588PushoutLineEquivIdentity sequence owner := by
  rw [equation588CandidateRawFirstBottomEdge,
    equation588CandidateRawIncidence_lineOfEdge_naming,
    equation588GlobalEdgeSlotOwner_source]
  apply congrArg (equation588PushoutLineEquivIdentity sequence)
  change equation588PushoutLineMk sequence
      (equation588TaggedEdgeOwner sequence
        (equation588PushoutLineOccurrenceBottomEdge
          (equation588FirstNonemptyOccurrence
            sequence owner hasNonempty))) = owner
  rw [equation588TaggedEdgeOwner_occurrenceBottomEdge]
  exact (equation588FirstNonemptyOccurrence
    sequence owner hasNonempty).2

@[simp] theorem equation588CandidateRawLastTopEdge_owner
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (owner : Equation588PushoutLine sequence)
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    (equation588CandidateRawIncidence sequence).lineOfEdge
        (equation588CandidateRawLastTopEdge owner hasNonempty) =
      equation588PushoutLineEquivIdentity sequence owner := by
  rw [equation588CandidateRawLastTopEdge,
    equation588CandidateRawIncidence_lineOfEdge_naming,
    equation588GlobalEdgeSlotOwner_source]
  apply congrArg (equation588PushoutLineEquivIdentity sequence)
  change equation588PushoutLineMk sequence
      (equation588TaggedEdgeOwner sequence
        (equation588PushoutLineOccurrenceTopEdge
          (equation588LastNonemptyOccurrence
            sequence owner hasNonempty))) = owner
  rw [equation588TaggedEdgeOwner_occurrenceTopEdge]
  exact (equation588LastNonemptyOccurrence
    sequence owner hasNonempty).2

theorem equation588CandidateRawFirstBottomEdge_isBottomEnd
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (owner : Equation588PushoutLine sequence)
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    (equation588CandidateRawIncidence sequence).IsBottomEnd
      (equation588CandidateRawFirstBottomEdge owner hasNonempty) := by
  rw [equation588CandidateRawFirstBottomEdge,
    equation588CandidateRaw_source_isBottomEnd_iff]
  exact ((sequence.pieces
      (equation588FirstNonemptyOccurrence
        sequence owner hasNonempty).1.1).1.wellFormed.lineEndWellFormed
      |>.bottomEndOf
        (equation588FirstNonemptyOccurrence
          sequence owner hasNonempty).1.2).2

theorem equation588CandidateRawLastTopEdge_isTopEnd
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (owner : Equation588PushoutLine sequence)
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    (equation588CandidateRawIncidence sequence).IsTopEnd
      (equation588CandidateRawLastTopEdge owner hasNonempty) := by
  rw [equation588CandidateRawLastTopEdge,
    equation588CandidateRaw_source_isTopEnd_iff]
  exact ((sequence.pieces
      (equation588LastNonemptyOccurrence
        sequence owner hasNonempty).1.1).1.wellFormed.lineEndWellFormed
      |>.topEndOf
        (equation588LastNonemptyOccurrence
          sequence owner hasNonempty).1.2).2

/-! ## Pointwise uniqueness in the surviving-source branch -/

/-- The literal top edge depends only on the tagged source line, not on the
proof that the line has a specified pushout owner. -/
theorem equation588OccurrenceTopEdge_eq_of_line_eq
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    {firstOwner secondOwner : Equation588PushoutLine sequence}
    (first : Equation588PushoutLineOccurrence sequence firstOwner)
    (second : Equation588PushoutLineOccurrence sequence secondOwner)
    (lineEqual : first.1 = second.1) :
    equation588PushoutLineOccurrenceTopEdge first =
      equation588PushoutLineOccurrenceTopEdge second := by
  rcases first with ⟨firstLine, firstProof⟩
  rcases second with ⟨secondLine, secondProof⟩
  change firstLine = secondLine at lineEqual
  subst secondLine
  rfl

/-- Any surviving source slot of the fixed owner that is a raw bottom end is
the explicitly selected first-occurrence bottom slot. -/
theorem equation588SurvivingSource_eq_firstBottom_of_isBottomEnd
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (owner : Equation588PushoutLine sequence)
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner)
    (source : Equation588SurvivingTaggedEdge sequence)
    (sourceOwner : equation588PushoutLineMk sequence
      (equation588TaggedEdgeOwner sequence source.1) = owner)
    (rawBottom :
      (equation588CandidateRawIncidence sequence).IsBottomEnd
        (equation588GlobalEdgeSlotEquivIdentity sequence (Sum.inl source))) :
    source = equation588FirstNonemptyBottomSurvivingEdge owner hasNonempty := by
  let occurrence : Equation588PushoutLineOccurrence sequence owner :=
    ⟨equation588TaggedEdgeOwner sequence source.1, sourceOwner⟩
  have sourceEqNaturalBottom :
      source.1 = equation588PushoutLineOccurrenceBottomEdge
        (equation588TaggedEdgeOccurrence sequence source.1) :=
    (equation588CandidateRaw_source_isBottomEnd_iff_eq_occurrenceBottom
      source).mp rawBottom
  have naturalBottomEqOccurrence :
      equation588PushoutLineOccurrenceBottomEdge
          (equation588TaggedEdgeOccurrence sequence source.1) =
        equation588PushoutLineOccurrenceBottomEdge occurrence :=
    equation588OccurrenceBottomEdge_eq_of_line_eq _ occurrence rfl
  have sourceEqOccurrenceBottom :
      source.1 = equation588PushoutLineOccurrenceBottomEdge occurrence :=
    sourceEqNaturalBottom.trans naturalBottomEqOccurrence
  have occurrenceNonempty :
      ¬ Equation588PushoutLineOccurrenceIsEmpty occurrence := by
    have sourceNonempty := source.2.1
    unfold Equation588PushoutLineOccurrenceIsEmpty at sourceNonempty ⊢
    rw [← naturalBottomEqOccurrence]
    exact sourceNonempty
  have occurrenceBottomSurvives :
      Equation588TaggedEdgeSurvives
        (equation588PushoutLineOccurrenceBottomEdge occurrence) := by
    rw [← sourceEqOccurrenceBottom]
    exact source.2
  have noEarlier :
      ¬ ∃ lower : Equation588PushoutLineOccurrenceIndex sequence owner,
        Equation588PushoutLineOccurrenceIndexIsNonempty
            sequence owner lower ∧
          lower < equation588PushoutLineOccurrenceEquivIndex
            sequence owner occurrence :=
    (equation588OccurrenceBottomEdge_survives_iff_no_earlier_nonempty
      occurrence occurrenceNonempty).mp occurrenceBottomSurvives
  have occurrenceIndexNonempty :
      Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner
        (equation588PushoutLineOccurrenceEquivIndex
          sequence owner occurrence) := by
    unfold Equation588PushoutLineOccurrenceIndexIsNonempty
    simpa using occurrenceNonempty
  have firstIndexEq :
      equation588FirstNonemptyOccurrenceIndex sequence owner hasNonempty =
        equation588PushoutLineOccurrenceEquivIndex sequence owner occurrence :=
    (equation588FirstNonemptyOccurrenceIndex_eq_iff
      sequence owner hasNonempty _).mpr ⟨occurrenceIndexNonempty, by
        intro other otherNonempty
        by_contra notLe
        exact noEarlier ⟨other, otherNonempty, lt_of_not_ge notLe⟩⟩
  have occurrenceEqFirst : occurrence =
      equation588FirstNonemptyOccurrence sequence owner hasNonempty := by
    apply (equation588PushoutLineOccurrenceEquivIndex
      sequence owner).injective
    rw [equation588FirstNonemptyOccurrence_equivIndex]
    exact firstIndexEq.symm
  apply Subtype.ext
  change source.1 = equation588PushoutLineOccurrenceBottomEdge
    (equation588FirstNonemptyOccurrence sequence owner hasNonempty)
  exact sourceEqOccurrenceBottom.trans
    (congrArg equation588PushoutLineOccurrenceBottomEdge occurrenceEqFirst)

/-- Any surviving source slot of the fixed owner that is a raw top end is the
explicitly selected last-occurrence top slot. -/
theorem equation588SurvivingSource_eq_lastTop_of_isTopEnd
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (owner : Equation588PushoutLine sequence)
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner)
    (source : Equation588SurvivingTaggedEdge sequence)
    (sourceOwner : equation588PushoutLineMk sequence
      (equation588TaggedEdgeOwner sequence source.1) = owner)
    (rawTop :
      (equation588CandidateRawIncidence sequence).IsTopEnd
        (equation588GlobalEdgeSlotEquivIdentity sequence (Sum.inl source))) :
    source = equation588LastNonemptyTopSurvivingEdge owner hasNonempty := by
  let occurrence : Equation588PushoutLineOccurrence sequence owner :=
    ⟨equation588TaggedEdgeOwner sequence source.1, sourceOwner⟩
  have sourceEqNaturalTop :
      source.1 = equation588PushoutLineOccurrenceTopEdge
        (equation588TaggedEdgeOccurrence sequence source.1) :=
    (equation588CandidateRaw_source_isTopEnd_iff_eq_occurrenceTop
      source).mp rawTop
  have naturalTopEqOccurrence :
      equation588PushoutLineOccurrenceTopEdge
          (equation588TaggedEdgeOccurrence sequence source.1) =
        equation588PushoutLineOccurrenceTopEdge occurrence := by
    exact equation588OccurrenceTopEdge_eq_of_line_eq _ occurrence rfl
  have sourceEqOccurrenceTop :
      source.1 = equation588PushoutLineOccurrenceTopEdge occurrence :=
    sourceEqNaturalTop.trans naturalTopEqOccurrence
  have occurrenceNonempty :
      ¬ Equation588PushoutLineOccurrenceIsEmpty occurrence := by
    have naturalBottomEqOccurrence :
        equation588PushoutLineOccurrenceBottomEdge
            (equation588TaggedEdgeOccurrence sequence source.1) =
          equation588PushoutLineOccurrenceBottomEdge occurrence :=
      equation588OccurrenceBottomEdge_eq_of_line_eq _ occurrence rfl
    have sourceNonempty := source.2.1
    unfold Equation588PushoutLineOccurrenceIsEmpty at sourceNonempty ⊢
    rw [← naturalBottomEqOccurrence]
    exact sourceNonempty
  have occurrenceTopSurvives :
      Equation588TaggedEdgeSurvives
        (equation588PushoutLineOccurrenceTopEdge occurrence) := by
    rw [← sourceEqOccurrenceTop]
    exact source.2
  have noLater :
      ¬ ∃ upper : Equation588PushoutLineOccurrenceIndex sequence owner,
        Equation588PushoutLineOccurrenceIndexIsNonempty
            sequence owner upper ∧
          equation588PushoutLineOccurrenceEquivIndex
              sequence owner occurrence < upper :=
    (equation588OccurrenceTopEdge_survives_iff_no_later_nonempty
      occurrence occurrenceNonempty).mp occurrenceTopSurvives
  have occurrenceIndexNonempty :
      Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner
        (equation588PushoutLineOccurrenceEquivIndex
          sequence owner occurrence) := by
    unfold Equation588PushoutLineOccurrenceIndexIsNonempty
    simpa using occurrenceNonempty
  have lastIndexEq :
      equation588LastNonemptyOccurrenceIndex sequence owner hasNonempty =
        equation588PushoutLineOccurrenceEquivIndex sequence owner occurrence :=
    (equation588LastNonemptyOccurrenceIndex_eq_iff
      sequence owner hasNonempty _).mpr ⟨occurrenceIndexNonempty, by
        intro other otherNonempty
        by_contra notLe
        exact noLater ⟨other, otherNonempty, lt_of_not_ge notLe⟩⟩
  have occurrenceEqLast : occurrence =
      equation588LastNonemptyOccurrence sequence owner hasNonempty := by
    apply (equation588PushoutLineOccurrenceEquivIndex
      sequence owner).injective
    rw [equation588LastNonemptyOccurrence_equivIndex]
    exact lastIndexEq.symm
  apply Subtype.ext
  change source.1 = equation588PushoutLineOccurrenceTopEdge
    (equation588LastNonemptyOccurrence sequence owner hasNonempty)
  exact sourceEqOccurrenceTop.trans
    (congrArg equation588PushoutLineOccurrenceTopEdge occurrenceEqLast)

/-! ## Pointwise uniqueness across the exact mixed line-edge fiber -/

/-- Every raw bottom end owned by a mixed pushout line is the explicitly
selected first-occurrence bottom edge. -/
theorem equation588CandidateRaw_bottomEnd_eq_firstBottom
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (owner : Equation588PushoutLine sequence)
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner)
    (edge : (equation588CandidateRawIncidence sequence).Edge)
    (isBottom :
      (equation588CandidateRawIncidence sequence).IsBottomEnd edge)
    (edgeOwner :
      (equation588CandidateRawIncidence sequence).lineOfEdge edge =
        equation588PushoutLineEquivIdentity sequence owner) :
    edge = equation588CandidateRawFirstBottomEdge owner hasNonempty := by
  have member : edge ∈
      (equation588CandidateRawIncidence sequence).edgesOfLine
        (equation588PushoutLineEquivIdentity sequence owner) :=
    ((equation588CandidateRawIncidence sequence).mem_edgesOfLine _ edge).mpr
      edgeOwner
  let raw : Equation588CandidateRawLineEdgeFiber owner := ⟨edge, member⟩
  let decoded :=
    equation588CandidateRawHasNonemptyLineEdgeFiberEquivSourceOrBond
      owner hasNonempty raw
  have rawEq : equation588OwnerSourceOrBondRawEdge hasNonempty decoded = edge :=
    congrArg Subtype.val
      ((equation588CandidateRawHasNonemptyLineEdgeFiberEquivSourceOrBond
        owner hasNonempty).symm_apply_apply raw)
  rcases decoded with source | bond
  · change equation588GlobalEdgeSlotEquivIdentity sequence
        (Sum.inl source.1) = edge at rawEq
    have sourceBottom :
        (equation588CandidateRawIncidence sequence).IsBottomEnd
          (equation588GlobalEdgeSlotEquivIdentity sequence
            (Sum.inl source.1)) := by
      rw [rawEq]
      exact isBottom
    have sourceEq :=
      equation588SurvivingSource_eq_firstBottom_of_isBottomEnd
        owner hasNonempty source.1 source.2 sourceBottom
    change edge = equation588GlobalEdgeSlotEquivIdentity sequence
      (Sum.inl
        (equation588FirstNonemptyBottomSurvivingEdge owner hasNonempty))
    exact rawEq.symm.trans (congrArg (fun surviving =>
      equation588GlobalEdgeSlotEquivIdentity sequence
        (Sum.inl surviving)) sourceEq)
  · change equation588GlobalEdgeSlotEquivIdentity sequence
        (Sum.inr (Sum.inl bond.1)) = edge at rawEq
    have bondBottom :
        (equation588CandidateRawIncidence sequence).IsBottomEnd
          (equation588GlobalEdgeSlotEquivIdentity sequence
            (Sum.inr (Sum.inl bond.1))) := by
      rw [rawEq]
      exact isBottom
    exact False.elim
      (equation588CandidateRaw_compression_not_isBottomEnd bond.1 bondBottom)

/-- Every raw top end owned by a mixed pushout line is the explicitly
selected last-occurrence top edge. -/
theorem equation588CandidateRaw_topEnd_eq_lastTop
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (owner : Equation588PushoutLine sequence)
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner)
    (edge : (equation588CandidateRawIncidence sequence).Edge)
    (isTop : (equation588CandidateRawIncidence sequence).IsTopEnd edge)
    (edgeOwner :
      (equation588CandidateRawIncidence sequence).lineOfEdge edge =
        equation588PushoutLineEquivIdentity sequence owner) :
    edge = equation588CandidateRawLastTopEdge owner hasNonempty := by
  have member : edge ∈
      (equation588CandidateRawIncidence sequence).edgesOfLine
        (equation588PushoutLineEquivIdentity sequence owner) :=
    ((equation588CandidateRawIncidence sequence).mem_edgesOfLine _ edge).mpr
      edgeOwner
  let raw : Equation588CandidateRawLineEdgeFiber owner := ⟨edge, member⟩
  let decoded :=
    equation588CandidateRawHasNonemptyLineEdgeFiberEquivSourceOrBond
      owner hasNonempty raw
  have rawEq : equation588OwnerSourceOrBondRawEdge hasNonempty decoded = edge :=
    congrArg Subtype.val
      ((equation588CandidateRawHasNonemptyLineEdgeFiberEquivSourceOrBond
        owner hasNonempty).symm_apply_apply raw)
  rcases decoded with source | bond
  · change equation588GlobalEdgeSlotEquivIdentity sequence
        (Sum.inl source.1) = edge at rawEq
    have sourceTop :
        (equation588CandidateRawIncidence sequence).IsTopEnd
          (equation588GlobalEdgeSlotEquivIdentity sequence
            (Sum.inl source.1)) := by
      rw [rawEq]
      exact isTop
    have sourceEq :=
      equation588SurvivingSource_eq_lastTop_of_isTopEnd
        owner hasNonempty source.1 source.2 sourceTop
    change edge = equation588GlobalEdgeSlotEquivIdentity sequence
      (Sum.inl (equation588LastNonemptyTopSurvivingEdge owner hasNonempty))
    exact rawEq.symm.trans (congrArg (fun surviving =>
      equation588GlobalEdgeSlotEquivIdentity sequence
        (Sum.inl surviving)) sourceEq)
  · change equation588GlobalEdgeSlotEquivIdentity sequence
        (Sum.inr (Sum.inl bond.1)) = edge at rawEq
    have bondTop :
        (equation588CandidateRawIncidence sequence).IsTopEnd
          (equation588GlobalEdgeSlotEquivIdentity sequence
            (Sum.inr (Sum.inl bond.1))) := by
      rw [rawEq]
      exact isTop
    exact False.elim
      (equation588CandidateRaw_compression_not_isTopEnd bond.1 bondTop)

/-! ## Exact singleton endpoint finsets -/

/-- The bottom-end fiber of a mixed owner is exactly the selected first
nonempty occurrence's bottom edge. -/
theorem equation588CandidateRaw_bottomEndsOfLine_hasNonempty
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (owner : Equation588PushoutLine sequence)
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    (equation588CandidateRawIncidence sequence).bottomEndsOfLine
        (equation588PushoutLineEquivIdentity sequence owner) =
      {equation588CandidateRawFirstBottomEdge owner hasNonempty} := by
  ext edge
  rw [(equation588CandidateRawIncidence sequence).mem_bottomEndsOfLine,
    Finset.mem_singleton]
  constructor
  · rintro ⟨isBottom, edgeOwner⟩
    exact equation588CandidateRaw_bottomEnd_eq_firstBottom
      owner hasNonempty edge isBottom edgeOwner
  · intro edgeEq
    subst edge
    exact ⟨
      equation588CandidateRawFirstBottomEdge_isBottomEnd owner hasNonempty,
      equation588CandidateRawFirstBottomEdge_owner owner hasNonempty⟩

/-- The top-end fiber of a mixed owner is exactly the selected last nonempty
occurrence's top edge. -/
theorem equation588CandidateRaw_topEndsOfLine_hasNonempty
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (owner : Equation588PushoutLine sequence)
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    (equation588CandidateRawIncidence sequence).topEndsOfLine
        (equation588PushoutLineEquivIdentity sequence owner) =
      {equation588CandidateRawLastTopEdge owner hasNonempty} := by
  ext edge
  rw [(equation588CandidateRawIncidence sequence).mem_topEndsOfLine,
    Finset.mem_singleton]
  constructor
  · rintro ⟨isTop, edgeOwner⟩
    exact equation588CandidateRaw_topEnd_eq_lastTop
      owner hasNonempty edge isTop edgeOwner
  · intro edgeEq
    subst edge
    exact ⟨equation588CandidateRawLastTopEdge_isTopEnd owner hasNonempty,
      equation588CandidateRawLastTopEdge_owner owner hasNonempty⟩

/-- The bottom-end fiber of an all-empty owner is exactly its distinguished
empty edge. -/
theorem equation588CandidateRaw_bottomEndsOfLine_allEmpty
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (line : Equation588AllEmptyPushoutLine sequence) :
    (equation588CandidateRawIncidence sequence).bottomEndsOfLine
        (equation588PushoutLineEquivIdentity sequence line.1) =
      {equation588CandidateRawAllEmptyEdge line} := by
  ext edge
  rw [(equation588CandidateRawIncidence sequence).mem_bottomEndsOfLine,
    Finset.mem_singleton]
  constructor
  · rintro ⟨_, edgeOwner⟩
    have edgeMember : edge ∈
        (equation588CandidateRawIncidence sequence).edgesOfLine
          (equation588PushoutLineEquivIdentity sequence line.1) :=
      ((equation588CandidateRawIncidence sequence).mem_edgesOfLine _ edge).mpr
        edgeOwner
    rw [equation588CandidateRaw_edgesOfLine_allEmpty] at edgeMember
    exact Finset.mem_singleton.mp edgeMember
  · intro edgeEq
    subst edge
    exact ⟨equation588CandidateRaw_allEmpty_isBottomEnd line,
      equation588CandidateRawAllEmptyEdge_owner line⟩

/-- The top-end fiber of an all-empty owner is exactly its distinguished
empty edge. -/
theorem equation588CandidateRaw_topEndsOfLine_allEmpty
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (line : Equation588AllEmptyPushoutLine sequence) :
    (equation588CandidateRawIncidence sequence).topEndsOfLine
        (equation588PushoutLineEquivIdentity sequence line.1) =
      {equation588CandidateRawAllEmptyEdge line} := by
  ext edge
  rw [(equation588CandidateRawIncidence sequence).mem_topEndsOfLine,
    Finset.mem_singleton]
  constructor
  · rintro ⟨_, edgeOwner⟩
    have edgeMember : edge ∈
        (equation588CandidateRawIncidence sequence).edgesOfLine
          (equation588PushoutLineEquivIdentity sequence line.1) :=
      ((equation588CandidateRawIncidence sequence).mem_edgesOfLine _ edge).mpr
        edgeOwner
    rw [equation588CandidateRaw_edgesOfLine_allEmpty] at edgeMember
    exact Finset.mem_singleton.mp edgeMember
  · intro edgeEq
    subst edge
    exact ⟨equation588CandidateRaw_allEmpty_isTopEnd line,
      equation588CandidateRawAllEmptyEdge_owner line⟩

/-! ## Complete candidate line-end certificate -/

/-- The candidate raw incidence has exactly one bottom end and one top end
on every encoded pushout line.  Each arbitrary implementation line is decoded
through the inverse of the explicit pushout-line equivalence before the exact
mixed/all-empty split is used. -/
theorem equation588CandidateRawIncidence_lineEndWellFormed
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :
    (equation588CandidateRawIncidence sequence).LineEndWellFormed where
  bottomEnd_card := by
    intro rawLine
    let owner := (equation588PushoutLineEquivIdentity sequence).symm rawLine
    have lineName : equation588PushoutLineEquivIdentity sequence owner =
        rawLine :=
      (equation588PushoutLineEquivIdentity sequence).apply_symm_apply rawLine
    rw [← lineName]
    by_cases hasNonempty :
        Equation588PushoutLineHasNonemptyOccurrence sequence owner
    · rw [equation588CandidateRaw_bottomEndsOfLine_hasNonempty
        owner hasNonempty]
      simp
    · have allEmpty :
          Equation588PushoutLineAllOccurrencesEmpty sequence owner := by
        by_contra notAllEmpty
        exact hasNonempty
          ((equation588PushoutLineHasNonemptyOccurrence_iff_not_allEmpty
            sequence owner).mpr notAllEmpty)
      let line : Equation588AllEmptyPushoutLine sequence := ⟨owner, allEmpty⟩
      rw [equation588CandidateRaw_bottomEndsOfLine_allEmpty line]
      simp
  topEnd_card := by
    intro rawLine
    let owner := (equation588PushoutLineEquivIdentity sequence).symm rawLine
    have lineName : equation588PushoutLineEquivIdentity sequence owner =
        rawLine :=
      (equation588PushoutLineEquivIdentity sequence).apply_symm_apply rawLine
    rw [← lineName]
    by_cases hasNonempty :
        Equation588PushoutLineHasNonemptyOccurrence sequence owner
    · rw [equation588CandidateRaw_topEndsOfLine_hasNonempty
        owner hasNonempty]
      simp
    · have allEmpty :
          Equation588PushoutLineAllOccurrencesEmpty sequence owner := by
        by_contra notAllEmpty
        exact hasNonempty
          ((equation588PushoutLineHasNonemptyOccurrence_iff_not_allEmpty
            sequence owner).mpr notAllEmpty)
      let line : Equation588AllEmptyPushoutLine sequence := ⟨owner, allEmpty⟩
      rw [equation588CandidateRaw_topEndsOfLine_allEmpty line]
      simp

end

end Section15StructuralEngine

/-! Compatibility API: original regular types and computational entry points
are retained; their proofs and implementation reuse the structural engine. -/

open Boltzmann.Molecule

theorem equation588CandidateRaw_bottomEndsOfLine_allEmpty :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (line :
      @Equation588AllEmptyPushoutLine parameters ell H
        sequence),
    Eq.{1}
      (RawIncidence.bottomEndsOfLine
        (@equation588CandidateRawIncidence parameters ell H
          sequence)
        (DFunLike.coe.{1, 1, 1}
          (@equation588PushoutLineEquivIdentity parameters ell H
            sequence)
          (Subtype.val.{1} line)))
      (Singleton.singleton.{0, 0}
        (@equation588CandidateRawAllEmptyEdge parameters ell H
          sequence line)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRaw_bottomEndsOfLine_allEmpty parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRaw_topEndsOfLine_allEmpty :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (line :
      @Equation588AllEmptyPushoutLine parameters ell H
        sequence),
    Eq.{1}
      (RawIncidence.topEndsOfLine
        (@equation588CandidateRawIncidence parameters ell H
          sequence)
        (DFunLike.coe.{1, 1, 1}
          (@equation588PushoutLineEquivIdentity parameters ell H
            sequence)
          (Subtype.val.{1} line)))
      (Singleton.singleton.{0, 0}
        (@equation588CandidateRawAllEmptyEdge parameters ell H
          sequence line)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRaw_topEndsOfLine_allEmpty parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588CandidateRawFirstBottomEdge :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          (owner :
              @Equation588PushoutLine parameters ell H
                sequence) →
            @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
                sequence owner →
              RawIncidence.Edge
                (@equation588CandidateRawIncidence parameters ell H
                  sequence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRawFirstBottomEdge parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRaw_bottomEnd_eq_firstBottom :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (hasNonempty :
      @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner)
    (edge :
      RawIncidence.Edge
        (@equation588CandidateRawIncidence parameters ell H
          sequence)),
    RawIncidence.IsBottomEnd
        (@equation588CandidateRawIncidence parameters ell H
          sequence)
        edge →
      Eq.{1}
          (RawIncidence.lineOfEdge
            (@equation588CandidateRawIncidence parameters ell H
              sequence)
            edge)
          (DFunLike.coe.{1, 1, 1}
            (@equation588PushoutLineEquivIdentity parameters ell H
              sequence)
            owner) →
        Eq.{1} edge
          (@equation588CandidateRawFirstBottomEdge parameters ell H
            sequence owner hasNonempty) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRaw_bottomEnd_eq_firstBottom parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRaw_bottomEndsOfLine_hasNonempty :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (hasNonempty :
      @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner),
    Eq.{1}
      (RawIncidence.bottomEndsOfLine
        (@equation588CandidateRawIncidence parameters ell H
          sequence)
        (DFunLike.coe.{1, 1, 1}
          (@equation588PushoutLineEquivIdentity parameters ell H
            sequence)
          owner))
      (Singleton.singleton.{0, 0}
        (@equation588CandidateRawFirstBottomEdge parameters ell H
          sequence owner hasNonempty)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRaw_bottomEndsOfLine_hasNonempty parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRawFirstBottomEdge_isBottomEnd :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (hasNonempty :
      @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner),
    RawIncidence.IsBottomEnd
      (@equation588CandidateRawIncidence parameters ell H
        sequence)
      (@equation588CandidateRawFirstBottomEdge parameters ell H
        sequence owner hasNonempty) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRawFirstBottomEdge_isBottomEnd parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588CandidateRawFirstBottomEdge_owner :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (hasNonempty :
      @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner),
    Eq.{1}
      (RawIncidence.lineOfEdge
        (@equation588CandidateRawIncidence parameters ell H
          sequence)
        (@equation588CandidateRawFirstBottomEdge parameters ell H
          sequence owner hasNonempty))
      (DFunLike.coe.{1, 1, 1}
        (@equation588PushoutLineEquivIdentity parameters ell H
          sequence)
        owner) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRawFirstBottomEdge_owner parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRawIncidence_lineEndWellFormed :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H),
    RawIncidence.LineEndWellFormed
      (@equation588CandidateRawIncidence parameters ell H
        sequence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateRawIncidence_lineEndWellFormed parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588CandidateRawLastTopEdge :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          (owner :
              @Equation588PushoutLine parameters ell H
                sequence) →
            @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
                sequence owner →
              RawIncidence.Edge
                (@equation588CandidateRawIncidence parameters ell H
                  sequence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRawLastTopEdge parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRaw_topEnd_eq_lastTop :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (hasNonempty :
      @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner)
    (edge :
      RawIncidence.Edge
        (@equation588CandidateRawIncidence parameters ell H
          sequence)),
    RawIncidence.IsTopEnd
        (@equation588CandidateRawIncidence parameters ell H
          sequence)
        edge →
      Eq.{1}
          (RawIncidence.lineOfEdge
            (@equation588CandidateRawIncidence parameters ell H
              sequence)
            edge)
          (DFunLike.coe.{1, 1, 1}
            (@equation588PushoutLineEquivIdentity parameters ell H
              sequence)
            owner) →
        Eq.{1} edge
          (@equation588CandidateRawLastTopEdge parameters ell H
            sequence owner hasNonempty) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRaw_topEnd_eq_lastTop parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRaw_topEndsOfLine_hasNonempty :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (hasNonempty :
      @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner),
    Eq.{1}
      (RawIncidence.topEndsOfLine
        (@equation588CandidateRawIncidence parameters ell H
          sequence)
        (DFunLike.coe.{1, 1, 1}
          (@equation588PushoutLineEquivIdentity parameters ell H
            sequence)
          owner))
      (Singleton.singleton.{0, 0}
        (@equation588CandidateRawLastTopEdge parameters ell H
          sequence owner hasNonempty)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRaw_topEndsOfLine_hasNonempty parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRawLastTopEdge_isTopEnd :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (hasNonempty :
      @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner),
    RawIncidence.IsTopEnd
      (@equation588CandidateRawIncidence parameters ell H
        sequence)
      (@equation588CandidateRawLastTopEdge parameters ell H
        sequence owner hasNonempty) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRawLastTopEdge_isTopEnd parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588CandidateRawLastTopEdge_owner :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (hasNonempty :
      @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner),
    Eq.{1}
      (RawIncidence.lineOfEdge
        (@equation588CandidateRawIncidence parameters ell H
          sequence)
        (@equation588CandidateRawLastTopEdge parameters ell H
          sequence owner hasNonempty))
      (DFunLike.coe.{1, 1, 1}
        (@equation588PushoutLineEquivIdentity parameters ell H
          sequence)
        owner) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRawLastTopEdge_owner parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588FirstNonemptyBottomSurvivingEdge :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          (owner :
              @Equation588PushoutLine parameters ell H
                sequence) →
            @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
                sequence owner →
              @Equation588SurvivingTaggedEdge parameters ell H
                sequence :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588FirstNonemptyBottomSurvivingEdge parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588LastNonemptyTopSurvivingEdge :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          (owner :
              @Equation588PushoutLine parameters ell H
                sequence) →
            @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
                sequence owner →
              @Equation588SurvivingTaggedEdge parameters ell H
                sequence :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588LastNonemptyTopSurvivingEdge parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OccurrenceTopEdge_eq_of_line_eq :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {firstOwner secondOwner :
      @Equation588PushoutLine parameters ell H
        sequence}
    (first :
      @Equation588PushoutLineOccurrence parameters ell H
        sequence firstOwner)
    (second :
      @Equation588PushoutLineOccurrence parameters ell H
        sequence secondOwner),
    Eq.{1} (Subtype.val.{1} first) (Subtype.val.{1} second) →
      Eq.{1}
        (@equation588PushoutLineOccurrenceTopEdge parameters ell H
          sequence firstOwner first)
        (@equation588PushoutLineOccurrenceTopEdge parameters ell H
          sequence secondOwner second) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588OccurrenceTopEdge_eq_of_line_eq parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588SurvivingSource_eq_firstBottom_of_isBottomEnd :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (hasNonempty :
      @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner)
    (source :
      @Equation588SurvivingTaggedEdge parameters ell H
        sequence),
    Eq.{1}
        (@equation588PushoutLineMk parameters ell H
          sequence
          (@equation588TaggedEdgeOwner parameters ell H
            sequence
            (Subtype.val.{1} source)))
        owner →
      RawIncidence.IsBottomEnd
          (@equation588CandidateRawIncidence parameters ell H
            sequence)
          (DFunLike.coe.{1, 1, 1}
            (@equation588GlobalEdgeSlotEquivIdentity parameters ell H
              sequence)
            (Sum.inl.{0, 0} source)) →
        Eq.{1} source
          (@equation588FirstNonemptyBottomSurvivingEdge parameters ell H
            sequence owner hasNonempty) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588SurvivingSource_eq_firstBottom_of_isBottomEnd parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588SurvivingSource_eq_lastTop_of_isTopEnd :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (hasNonempty :
      @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner)
    (source :
      @Equation588SurvivingTaggedEdge parameters ell H
        sequence),
    Eq.{1}
        (@equation588PushoutLineMk parameters ell H
          sequence
          (@equation588TaggedEdgeOwner parameters ell H
            sequence
            (Subtype.val.{1} source)))
        owner →
      RawIncidence.IsTopEnd
          (@equation588CandidateRawIncidence parameters ell H
            sequence)
          (DFunLike.coe.{1, 1, 1}
            (@equation588GlobalEdgeSlotEquivIdentity parameters ell H
              sequence)
            (Sum.inl.{0, 0} source)) →
        Eq.{1} source
          (@equation588LastNonemptyTopSurvivingEdge parameters ell H
            sequence owner hasNonempty) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588SurvivingSource_eq_lastTop_of_isTopEnd parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

end Boltzmann.HardSphere
