module

public import Boltzmann.HardSphere.Equation588CandidateRawIncidence

/-!
# Equation (5.88): exact global line-edge fibers

This module identifies, point by point, the candidate raw-incidence edges on
one encoded pushout line with the mathematical global edge slots owned by that
line.  The implementation carrier is connected to the mathematical subtype by
an explicit equivalence.

An all-empty pushout line owns exactly its distinguished singleton empty-end
slot.  A pushout line with a nonempty occurrence owns exactly the disjoint sum
of its surviving literal source slots and its compression-bond slots.  The
mixed branch is accompanied by an injective encoding law and unique pointwise
coverage of every raw edge; no fact is inferred from an aggregate cardinality.

The final section orders the exact nonempty occurrence indices on each line.
It records membership, nodup, strict ordering, and nonemptiness, but does not
yet build line ends or line walks.  In particular, this module makes no
`LineEndWellFormed` or `LinePathWellFormed` claim, defines no layer data or
molecule, and does not assert equation (5.88).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
namespace Section15StructuralEngine

open Boltzmann.Molecule

noncomputable section

/-! ## Exact mathematical/raw line-edge fiber bridge -/

/-- Mathematical global edge slots with one fixed pushout-line owner. -/
abbrev Equation588GlobalLineEdgeSlotFiber
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (owner : Equation588PushoutLine sequence) :=
  {slot : Equation588GlobalEdgeSlot sequence //
    equation588GlobalEdgeSlotOwner sequence slot = owner}

/-- Candidate raw-incidence edges lying on one encoded pushout line. -/
abbrev Equation588CandidateRawLineEdgeFiber
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (owner : Equation588PushoutLine sequence) :=
  {edge : (equation588CandidateRawIncidence sequence).Edge //
    edge ∈ (equation588CandidateRawIncidence sequence).edgesOfLine
      (equation588PushoutLineEquivIdentity sequence owner)}

/-- Encoded raw edge membership is exactly equality of mathematical owners. -/
theorem equation588CandidateRawEdge_mem_edgesOfLine_iff_owner
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (owner : Equation588PushoutLine sequence)
    (slot : Equation588GlobalEdgeSlot sequence) :
    (show (equation588CandidateRawIncidence sequence).Edge from
      equation588GlobalEdgeSlotEquivIdentity sequence slot) ∈
        (equation588CandidateRawIncidence sequence).edgesOfLine
          (equation588PushoutLineEquivIdentity sequence owner) ↔
      equation588GlobalEdgeSlotOwner sequence slot = owner := by
  rw [(equation588CandidateRawIncidence sequence).mem_edgesOfLine]
  rw [equation588CandidateRawIncidence_lineOfEdge_naming]
  exact (equation588PushoutLineEquivIdentity sequence).injective.eq_iff

/-- The raw `edgesOfLine` subtype over an encoded owner is explicitly
equivalent to the mathematical global-slot owner fiber. -/
def equation588CandidateRawLineEdgeFiberEquivGlobal
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (owner : Equation588PushoutLine sequence) :
    Equation588CandidateRawLineEdgeFiber owner ≃
      Equation588GlobalLineEdgeSlotFiber owner where
  toFun edge :=
    ⟨(equation588GlobalEdgeSlotEquivIdentity sequence).symm edge.1,
      by
        have rawOwner :=
          ((equation588CandidateRawIncidence sequence).mem_edgesOfLine
            (equation588PushoutLineEquivIdentity sequence owner) edge.1).mp
              edge.2
        have mappedOwner :
            equation588PushoutLineEquivIdentity sequence
                (equation588GlobalEdgeSlotOwner sequence
                  ((equation588GlobalEdgeSlotEquivIdentity sequence).symm
                    edge.1)) =
              equation588PushoutLineEquivIdentity sequence owner := by
          simpa [equation588CandidateRawIncidence] using rawOwner
        exact (equation588PushoutLineEquivIdentity sequence).injective
          mappedOwner⟩
  invFun slot :=
    ⟨equation588GlobalEdgeSlotEquivIdentity sequence slot.1,
      (equation588CandidateRawEdge_mem_edgesOfLine_iff_owner
        owner slot.1).mpr slot.2⟩
  left_inv edge := Subtype.ext
    ((equation588GlobalEdgeSlotEquivIdentity sequence).apply_symm_apply edge.1)
  right_inv slot := Subtype.ext
    ((equation588GlobalEdgeSlotEquivIdentity sequence).symm_apply_apply slot.1)

/-! ## Exact all-empty owner fiber -/

/-- A global slot owned by an all-empty line is its distinguished empty-end
slot.  Surviving source slots and compression bonds are excluded pointwise. -/
theorem equation588GlobalEdgeSlot_eq_allEmpty_of_owner_eq
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (line : Equation588AllEmptyPushoutLine sequence)
    (slot : Equation588GlobalEdgeSlot sequence)
    (ownerEq : equation588GlobalEdgeSlotOwner sequence slot = line.1) :
    slot = Sum.inr (Sum.inr line) := by
  rcases slot with source | bondOrEmpty
  · have allEmptyAtSource :
        Equation588PushoutLineAllOccurrencesEmpty sequence
          (equation588PushoutLineMk sequence
            (equation588TaggedEdgeOwner sequence source.1)) := by
      have sourceOwnerEq :
          equation588PushoutLineMk sequence
              (equation588TaggedEdgeOwner sequence source.1) =
            line.1 := by
        simpa using ownerEq
      rw [sourceOwnerEq]
      exact line.2
    exact False.elim (source.2.1
      (allEmptyAtSource (equation588TaggedEdgeOccurrence sequence source.1)))
  · rcases bondOrEmpty with bond | otherLine
    · have allEmptyAtBond :
          Equation588PushoutLineAllOccurrencesEmpty sequence bond.1 := by
        have bondOwnerEq : bond.1 = line.1 := by
          simpa using ownerEq
        rw [bondOwnerEq]
        exact line.2
      exact False.elim
        ((equation588GlobalCompressionBondRun bond).lower_nonempty
          (allEmptyAtBond
            (equation588GlobalCompressionBondRun bond).lower))
    · have lineEq : otherLine = line := by
        apply Subtype.ext
        simpa using ownerEq
      subst otherLine
      rfl

/-- The mathematical edge-slot fiber of an all-empty owner is a singleton. -/
def equation588GlobalAllEmptyLineEdgeSlotFiberEquivPUnit
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (line : Equation588AllEmptyPushoutLine sequence) :
    Equation588GlobalLineEdgeSlotFiber line.1 ≃ PUnit where
  toFun _ := PUnit.unit
  invFun _ := ⟨Sum.inr (Sum.inr line), rfl⟩
  left_inv slot := Subtype.ext
    (equation588GlobalEdgeSlot_eq_allEmpty_of_owner_eq
      line slot.1 slot.2).symm
  right_inv _ := rfl

/-- The raw implementation edge encoding the distinguished all-empty slot. -/
def equation588CandidateRawAllEmptyEdge
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (line : Equation588AllEmptyPushoutLine sequence) :
    (equation588CandidateRawIncidence sequence).Edge :=
  equation588GlobalEdgeSlotEquivIdentity sequence
    (Sum.inr (Sum.inr line))

@[simp] theorem equation588CandidateRawAllEmptyEdge_form
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (line : Equation588AllEmptyPushoutLine sequence) :
    (equation588CandidateRawIncidence sequence).edgeForm
        (equation588CandidateRawAllEmptyEdge line) = .emptyEnd := by
  rw [equation588CandidateRawAllEmptyEdge,
    equation588CandidateRawIncidence_edgeForm_naming,
    equation588GlobalEdgeSlotForm_allEmpty]

@[simp] theorem equation588CandidateRawAllEmptyEdge_owner
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (line : Equation588AllEmptyPushoutLine sequence) :
    (equation588CandidateRawIncidence sequence).lineOfEdge
        (equation588CandidateRawAllEmptyEdge line) =
      equation588PushoutLineEquivIdentity sequence line.1 := by
  rw [equation588CandidateRawAllEmptyEdge,
    equation588CandidateRawIncidence_lineOfEdge_naming,
    equation588GlobalEdgeSlotOwner_allEmpty]

/-- The raw `edgesOfLine` finset of an all-empty owner is exactly the encoded
singleton slot.  This is proved through membership, not a card identity. -/
theorem equation588CandidateRaw_edgesOfLine_allEmpty
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (line : Equation588AllEmptyPushoutLine sequence) :
    (equation588CandidateRawIncidence sequence).edgesOfLine
        (equation588PushoutLineEquivIdentity sequence line.1) =
      {equation588CandidateRawAllEmptyEdge line} := by
  ext edge
  constructor
  · intro member
    let slot := (equation588GlobalEdgeSlotEquivIdentity sequence).symm edge
    have slotOwner : equation588GlobalEdgeSlotOwner sequence slot = line.1 := by
      have rawOwner :=
        ((equation588CandidateRawIncidence sequence).mem_edgesOfLine
          (equation588PushoutLineEquivIdentity sequence line.1) edge).mp member
      have mappedOwner :
          equation588PushoutLineEquivIdentity sequence
              (equation588GlobalEdgeSlotOwner sequence slot) =
            equation588PushoutLineEquivIdentity sequence line.1 := by
        simpa [slot, equation588CandidateRawIncidence] using rawOwner
      exact (equation588PushoutLineEquivIdentity sequence).injective mappedOwner
    have slotEq : slot = Sum.inr (Sum.inr line) :=
      equation588GlobalEdgeSlot_eq_allEmpty_of_owner_eq
        line slot slotOwner
    rw [Finset.mem_singleton]
    change edge = equation588GlobalEdgeSlotEquivIdentity sequence
      (Sum.inr (Sum.inr line))
    rw [← slotEq]
    exact
      (equation588GlobalEdgeSlotEquivIdentity sequence).apply_symm_apply edge
        |>.symm
  · intro member
    rw [Finset.mem_singleton] at member
    subst edge
    exact (equation588CandidateRawEdge_mem_edgesOfLine_iff_owner
      line.1 (Sum.inr (Sum.inr line))).mpr rfl

/-- The complete raw line-edge fiber of an all-empty owner is explicitly a
singleton implementation type. -/
def equation588CandidateRawAllEmptyLineEdgeFiberEquivPUnit
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (line : Equation588AllEmptyPushoutLine sequence) :
    Equation588CandidateRawLineEdgeFiber line.1 ≃ PUnit :=
  (equation588CandidateRawLineEdgeFiberEquivGlobal line.1).trans
    (equation588GlobalAllEmptyLineEdgeSlotFiberEquivPUnit line)

/-! ## Exact has-nonempty owner branch -/

/-- Surviving literal source slots with one fixed pushout-line owner. -/
abbrev Equation588OwnerSurvivingSourceSlotFiber
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (owner : Equation588PushoutLine sequence) :=
  {edge : Equation588SurvivingTaggedEdge sequence //
    equation588PushoutLineMk sequence
      (equation588TaggedEdgeOwner sequence edge.1) = owner}

/-- Compression-bond slots with one fixed pushout-line owner. -/
abbrev Equation588OwnerCompressionBondSlotFiber
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (owner : Equation588PushoutLine sequence) :=
  {bond : Equation588GlobalCompressionBond sequence // bond.1 = owner}

/-- The two possible final-slot kinds for a line with a nonempty occurrence. -/
abbrev Equation588OwnerSourceOrBondSlotFiber
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (owner : Equation588PushoutLine sequence) :=
  Equation588OwnerSurvivingSourceSlotFiber owner ⊕
    Equation588OwnerCompressionBondSlotFiber owner

/-- A mathematical line-edge fiber with a nonempty occurrence is exactly the
sum of owner-resolved surviving source slots and compression-bond slots. -/
def equation588GlobalHasNonemptyLineEdgeSlotFiberEquivSourceOrBond
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (owner : Equation588PushoutLine sequence)
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    Equation588GlobalLineEdgeSlotFiber owner ≃
      Equation588OwnerSourceOrBondSlotFiber owner where
  toFun slot := by
    rcases slot with ⟨source | bondOrEmpty, ownerEq⟩
    · exact Sum.inl ⟨source, ownerEq⟩
    · rcases bondOrEmpty with bond | allEmpty
      · exact Sum.inr ⟨bond, ownerEq⟩
      · have notAllEmpty :
            ¬ Equation588PushoutLineAllOccurrencesEmpty sequence owner :=
          (equation588PushoutLineHasNonemptyOccurrence_iff_not_allEmpty
            sequence owner).mp hasNonempty
        exact False.elim (notAllEmpty (by
          have allEmptyOwner : allEmpty.1 = owner := by simpa using ownerEq
          simpa [allEmptyOwner] using allEmpty.2))
  invFun partition :=
    match partition with
    | Sum.inl source => ⟨Sum.inl source.1, source.2⟩
    | Sum.inr bond => ⟨Sum.inr (Sum.inl bond.1), bond.2⟩
  left_inv slot := by
    rcases slot with ⟨source | bondOrEmpty, ownerEq⟩
    · rfl
    · rcases bondOrEmpty with bond | allEmpty
      · rfl
      · have notAllEmpty :
            ¬ Equation588PushoutLineAllOccurrencesEmpty sequence owner :=
          (equation588PushoutLineHasNonemptyOccurrence_iff_not_allEmpty
            sequence owner).mp hasNonempty
        exact False.elim (notAllEmpty (by
          have allEmptyOwner : allEmpty.1 = owner := by simpa using ownerEq
          simpa [allEmptyOwner] using allEmpty.2))
  right_inv partition := by
    rcases partition with source | bond <;> rfl

/-- The implemented raw line-edge fiber of a nonempty owner has the same exact
source-or-bond decomposition. -/
def equation588CandidateRawHasNonemptyLineEdgeFiberEquivSourceOrBond
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (owner : Equation588PushoutLine sequence)
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    Equation588CandidateRawLineEdgeFiber owner ≃
      Equation588OwnerSourceOrBondSlotFiber owner :=
  (equation588CandidateRawLineEdgeFiberEquivGlobal owner).trans
    (equation588GlobalHasNonemptyLineEdgeSlotFiberEquivSourceOrBond
      owner hasNonempty)

/-- Raw edge encoded by one owner-resolved source-or-bond slot. -/
def equation588OwnerSourceOrBondRawEdge
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    {owner : Equation588PushoutLine sequence}
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner)
    (slot : Equation588OwnerSourceOrBondSlotFiber owner) :
    (equation588CandidateRawIncidence sequence).Edge :=
  ((equation588CandidateRawHasNonemptyLineEdgeFiberEquivSourceOrBond
    owner hasNonempty).symm slot).1

/-- Every encoded source-or-bond slot lies on the encoded owner line. -/
theorem equation588OwnerSourceOrBondRawEdge_mem
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    {owner : Equation588PushoutLine sequence}
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner)
    (slot : Equation588OwnerSourceOrBondSlotFiber owner) :
    equation588OwnerSourceOrBondRawEdge hasNonempty slot ∈
      (equation588CandidateRawIncidence sequence).edgesOfLine
        (equation588PushoutLineEquivIdentity sequence owner) :=
  ((equation588CandidateRawHasNonemptyLineEdgeFiberEquivSourceOrBond
    owner hasNonempty).symm slot).2

/-- Equality of encoded raw edges has exactly equality of source-or-bond slots
as its kernel. -/
theorem equation588OwnerSourceOrBondRawEdge_kernel
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    {owner : Equation588PushoutLine sequence}
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner)
    (first second : Equation588OwnerSourceOrBondSlotFiber owner) :
    equation588OwnerSourceOrBondRawEdge hasNonempty first =
        equation588OwnerSourceOrBondRawEdge hasNonempty second ↔
      first = second := by
  constructor
  · intro equal
    apply
      (equation588CandidateRawHasNonemptyLineEdgeFiberEquivSourceOrBond
        owner hasNonempty).symm.injective
    exact Subtype.ext equal
  · intro equal
    exact congrArg (equation588OwnerSourceOrBondRawEdge hasNonempty) equal

/-- Every raw edge on a line with a nonempty occurrence has a unique
owner-resolved surviving-source or compression-bond preimage. -/
theorem equation588CandidateRawHasNonemptyLineEdge_pointwise_coverage
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    {owner : Equation588PushoutLine sequence}
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner)
    (edge : (equation588CandidateRawIncidence sequence).Edge)
    (member : edge ∈
      (equation588CandidateRawIncidence sequence).edgesOfLine
        (equation588PushoutLineEquivIdentity sequence owner)) :
    ∃! slot : Equation588OwnerSourceOrBondSlotFiber owner,
      equation588OwnerSourceOrBondRawEdge hasNonempty slot = edge := by
  let rawEdge : Equation588CandidateRawLineEdgeFiber owner := ⟨edge, member⟩
  let slot :=
    equation588CandidateRawHasNonemptyLineEdgeFiberEquivSourceOrBond
      owner hasNonempty rawEdge
  refine ⟨slot, ?_, ?_⟩
  · exact congrArg Subtype.val
      ((equation588CandidateRawHasNonemptyLineEdgeFiberEquivSourceOrBond
        owner hasNonempty).symm_apply_apply rawEdge)
  · intro other otherEq
    apply (equation588OwnerSourceOrBondRawEdge_kernel
      hasNonempty other slot).mp
    calc
      equation588OwnerSourceOrBondRawEdge hasNonempty other = edge := otherEq
      _ = equation588OwnerSourceOrBondRawEdge hasNonempty slot := by
        symm
        exact congrArg Subtype.val
          ((equation588CandidateRawHasNonemptyLineEdgeFiberEquivSourceOrBond
            owner hasNonempty).symm_apply_apply rawEdge)

/-! ## Ordered exact nonempty-occurrence indices -/

/-- Nonempty occurrence indices of one pushout line in increasing order. -/
def equation588OrderedNonemptyOccurrenceIndices
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (owner : Equation588PushoutLine sequence) :
    List (Equation588PushoutLineOccurrenceIndex sequence owner) :=
  (equation588PushoutLineNonemptyOccurrenceIndices sequence owner).sort (· ≤ ·)

/-- Membership in the ordered list is exactly pointwise occurrence
nonemptiness. -/
theorem equation588OrderedNonemptyOccurrenceIndices_mem_iff
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (owner : Equation588PushoutLine sequence)
    (index : Equation588PushoutLineOccurrenceIndex sequence owner) :
    index ∈ equation588OrderedNonemptyOccurrenceIndices sequence owner ↔
      Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner index := by
  rw [equation588OrderedNonemptyOccurrenceIndices, Finset.mem_sort]
  exact equation588PushoutLineNonemptyOccurrenceIndices_mem_iff
    sequence owner index

/-- The ordered nonempty-occurrence index list has no repetitions. -/
theorem equation588OrderedNonemptyOccurrenceIndices_nodup
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (owner : Equation588PushoutLine sequence) :
    (equation588OrderedNonemptyOccurrenceIndices sequence owner).Nodup := by
  exact Finset.sort_nodup _ _

/-- The ordered nonempty-occurrence indices are pairwise weakly ordered. -/
theorem equation588OrderedNonemptyOccurrenceIndices_pairwise_le
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (owner : Equation588PushoutLine sequence) :
    (equation588OrderedNonemptyOccurrenceIndices sequence owner).Pairwise
      (· ≤ ·) := by
  exact Finset.pairwise_sort _ _

private theorem pairwise_lt_of_pairwise_le_of_nodup
    {α : Type*} [LinearOrder α] {list : List α}
    (sorted : list.Pairwise (· ≤ ·)) (nodup : list.Nodup) :
    list.Pairwise (· < ·) := by
  induction list with
  | nil => simp
  | cons head tail ih =>
      rw [List.pairwise_cons] at sorted ⊢
      rw [List.nodup_cons] at nodup
      refine ⟨?_, ih sorted.2 nodup.2⟩
      intro element member
      exact lt_of_le_of_ne (sorted.1 element member)
        (fun equal => nodup.1 (equal ▸ member))

/-- Distinct ordered nonempty-occurrence indices are pairwise strictly
increasing. -/
theorem equation588OrderedNonemptyOccurrenceIndices_pairwise_lt
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (owner : Equation588PushoutLine sequence) :
    (equation588OrderedNonemptyOccurrenceIndices sequence owner).Pairwise
      (· < ·) :=
  pairwise_lt_of_pairwise_le_of_nodup
    (equation588OrderedNonemptyOccurrenceIndices_pairwise_le sequence owner)
    (equation588OrderedNonemptyOccurrenceIndices_nodup sequence owner)

/-- The ordered list is nonempty exactly when the pushout line has a nonempty
occurrence. -/
theorem equation588OrderedNonemptyOccurrenceIndices_ne_nil_iff
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (owner : Equation588PushoutLine sequence) :
    equation588OrderedNonemptyOccurrenceIndices sequence owner ≠ [] ↔
      Equation588PushoutLineHasNonemptyOccurrence sequence owner := by
  constructor
  · intro nonemptyList
    cases orderedEq : equation588OrderedNonemptyOccurrenceIndices sequence owner with
    | nil => exact False.elim (nonemptyList orderedEq)
    | cons head tail =>
        refine (equation588PushoutLineHasNonemptyOccurrence_iff_exists_index
          sequence owner).mpr ⟨head, ?_⟩
        rw [← equation588OrderedNonemptyOccurrenceIndices_mem_iff
          sequence owner head]
        rw [orderedEq]
        simp
  · intro hasNonempty emptyList
    rcases (equation588PushoutLineHasNonemptyOccurrence_iff_exists_index
      sequence owner).mp hasNonempty with ⟨index, nonempty⟩
    have member := (equation588OrderedNonemptyOccurrenceIndices_mem_iff
      sequence owner index).mpr nonempty
    rw [emptyList] at member
    simp at member

end

end Section15StructuralEngine

/-! Compatibility API: original regular types and computational entry points
are retained; their proofs and implementation reuse the structural engine. -/

open Boltzmann.Molecule

noncomputable abbrev equation588CandidateRawAllEmptyEdge :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          @Equation588AllEmptyPushoutLine parameters ell H
              sequence →
            RawIncidence.Edge
              (@equation588CandidateRawIncidence parameters ell H
                sequence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRawAllEmptyEdge parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRaw_edgesOfLine_allEmpty :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (line :
      @Equation588AllEmptyPushoutLine parameters ell H
        sequence),
    Eq.{1}
      (RawIncidence.edgesOfLine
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
    @Section15StructuralEngine.equation588CandidateRaw_edgesOfLine_allEmpty parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588CandidateRawAllEmptyEdge_form :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (line :
      @Equation588AllEmptyPushoutLine parameters ell H
        sequence),
    Eq.{1}
      (RawIncidence.edgeForm
        (@equation588CandidateRawIncidence parameters ell H
          sequence)
        (@equation588CandidateRawAllEmptyEdge parameters ell H
          sequence line))
      EdgeForm.emptyEnd :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRawAllEmptyEdge_form parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588CandidateRawAllEmptyEdge_owner :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (line :
      @Equation588AllEmptyPushoutLine parameters ell H
        sequence),
    Eq.{1}
      (RawIncidence.lineOfEdge
        (@equation588CandidateRawIncidence parameters ell H
          sequence)
        (@equation588CandidateRawAllEmptyEdge parameters ell H
          sequence line))
      (DFunLike.coe.{1, 1, 1}
        (@equation588PushoutLineEquivIdentity parameters ell H
          sequence)
        (Subtype.val.{1} line)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRawAllEmptyEdge_owner parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRawEdge_mem_edgesOfLine_iff_owner :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (slot :
      @Equation588GlobalEdgeSlot parameters ell H
        sequence),
    Membership.mem.{0, 0}
        (RawIncidence.edgesOfLine
          (@equation588CandidateRawIncidence parameters ell H
            sequence)
          (DFunLike.coe.{1, 1, 1}
            (@equation588PushoutLineEquivIdentity parameters ell H
              sequence)
            owner))
        (have this :=
          DFunLike.coe.{1, 1, 1}
            (@equation588GlobalEdgeSlotEquivIdentity parameters ell H
              sequence)
            slot;
        this) ↔
      Eq.{1}
        (@equation588GlobalEdgeSlotOwner parameters ell H
          sequence slot)
        owner :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRawEdge_mem_edgesOfLine_iff_owner parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588CandidateRawLineEdgeFiber :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          @Equation588PushoutLine parameters ell H
              sequence →
            Type :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588CandidateRawLineEdgeFiber parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588CandidateRawAllEmptyLineEdgeFiberEquivPUnit.{u_1} :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          (line :
              @Equation588AllEmptyPushoutLine parameters ell H
                sequence) →
            Equiv.{1, u_1}
              (@Equation588CandidateRawLineEdgeFiber parameters ell H
                sequence
                (Subtype.val.{1} line))
              PUnit.{u_1} :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRawAllEmptyLineEdgeFiberEquivPUnit.{u_1} parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588GlobalEdgeSlot_eq_allEmpty_of_owner_eq :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (line :
      @Equation588AllEmptyPushoutLine parameters ell H
        sequence)
    (slot :
      @Equation588GlobalEdgeSlot parameters ell H
        sequence),
    Eq.{1}
        (@equation588GlobalEdgeSlotOwner parameters ell H
          sequence slot)
        (Subtype.val.{1} line) →
      Eq.{1} slot (Sum.inr.{0, 0} (Sum.inr.{0, 0} line)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588GlobalEdgeSlot_eq_allEmpty_of_owner_eq parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588GlobalLineEdgeSlotFiber :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          @Equation588PushoutLine parameters ell H
              sequence →
            Type :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588GlobalLineEdgeSlotFiber parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588CandidateRawLineEdgeFiberEquivGlobal :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          (owner :
              @Equation588PushoutLine parameters ell H
                sequence) →
            Equiv.{1, 1}
              (@Equation588CandidateRawLineEdgeFiber parameters ell H
                sequence owner)
              (@Equation588GlobalLineEdgeSlotFiber parameters ell H
                sequence owner) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRawLineEdgeFiberEquivGlobal parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588GlobalAllEmptyLineEdgeSlotFiberEquivPUnit.{u_1} :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          (line :
              @Equation588AllEmptyPushoutLine parameters ell H
                sequence) →
            Equiv.{1, u_1}
              (@Equation588GlobalLineEdgeSlotFiber parameters ell H
                sequence
                (Subtype.val.{1} line))
              PUnit.{u_1} :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588GlobalAllEmptyLineEdgeSlotFiberEquivPUnit.{u_1} parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588OrderedNonemptyOccurrenceIndices :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          (owner :
              @Equation588PushoutLine parameters ell H
                sequence) →
            List.{0}
              (@Equation588PushoutLineOccurrenceIndex parameters ell H
                sequence owner) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedNonemptyOccurrenceIndices parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OrderedNonemptyOccurrenceIndices_mem_iff :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (index :
      @Equation588PushoutLineOccurrenceIndex parameters ell H
        sequence owner),
    Membership.mem.{0, 0}
        (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
          sequence owner)
        index ↔
      @Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
        sequence owner index :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedNonemptyOccurrenceIndices_mem_iff parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OrderedNonemptyOccurrenceIndices_ne_nil_iff :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence),
    Ne.{1}
        (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
          sequence owner)
        List.nil.{0} ↔
      @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedNonemptyOccurrenceIndices_ne_nil_iff parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OrderedNonemptyOccurrenceIndices_nodup :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence),
    List.Nodup.{0}
      (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
        sequence owner) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedNonemptyOccurrenceIndices_nodup parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OrderedNonemptyOccurrenceIndices_pairwise_le :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence),
    List.Pairwise.{0}
      (fun
          (x1 x2 :
            @Equation588PushoutLineOccurrenceIndex parameters ell H
              sequence owner) =>
        LE.le.{0} x1 x2)
      (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
        sequence owner) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedNonemptyOccurrenceIndices_pairwise_le parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OrderedNonemptyOccurrenceIndices_pairwise_lt :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence),
    List.Pairwise.{0}
      (fun
          (x1 x2 :
            @Equation588PushoutLineOccurrenceIndex parameters ell H
              sequence owner) =>
        LT.lt.{0} x1 x2)
      (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
        sequence owner) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedNonemptyOccurrenceIndices_pairwise_lt parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588OwnerCompressionBondSlotFiber :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          @Equation588PushoutLine parameters ell H
              sequence →
            Type :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588OwnerCompressionBondSlotFiber parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588OwnerSourceOrBondSlotFiber :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          @Equation588PushoutLine parameters ell H
              sequence →
            Type :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588OwnerSourceOrBondSlotFiber parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588CandidateRawHasNonemptyLineEdgeFiberEquivSourceOrBond :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          (owner :
              @Equation588PushoutLine parameters ell H
                sequence) →
            @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
                sequence owner →
              Equiv.{1, 1}
                (@Equation588CandidateRawLineEdgeFiber parameters ell H
                  sequence owner)
                (@Equation588OwnerSourceOrBondSlotFiber parameters ell H
                  sequence owner) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRawHasNonemptyLineEdgeFiberEquivSourceOrBond parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588GlobalHasNonemptyLineEdgeSlotFiberEquivSourceOrBond :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          (owner :
              @Equation588PushoutLine parameters ell H
                sequence) →
            @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
                sequence owner →
              Equiv.{1, 1}
                (@Equation588GlobalLineEdgeSlotFiber parameters ell H
                  sequence owner)
                (@Equation588OwnerSourceOrBondSlotFiber parameters ell H
                  sequence owner) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588GlobalHasNonemptyLineEdgeSlotFiberEquivSourceOrBond parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588OwnerSourceOrBondRawEdge :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          {owner :
              @Equation588PushoutLine parameters ell H
                sequence} →
            @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
                sequence owner →
              @Equation588OwnerSourceOrBondSlotFiber parameters ell H
                  sequence owner →
                RawIncidence.Edge
                  (@equation588CandidateRawIncidence parameters ell H
                    sequence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588OwnerSourceOrBondRawEdge parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRawHasNonemptyLineEdge_pointwise_coverage :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {owner :
      @Equation588PushoutLine parameters ell H
        sequence}
    (hasNonempty :
      @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner)
    (edge :
      RawIncidence.Edge
        (@equation588CandidateRawIncidence parameters ell H
          sequence)),
    Membership.mem.{0, 0}
        (RawIncidence.edgesOfLine
          (@equation588CandidateRawIncidence parameters ell H
            sequence)
          (DFunLike.coe.{1, 1, 1}
            (@equation588PushoutLineEquivIdentity parameters ell H
              sequence)
            owner))
        edge →
      ExistsUnique.{1}
        fun
          (slot :
            @Equation588OwnerSourceOrBondSlotFiber parameters ell H
              sequence owner) =>
        Eq.{1}
          (@equation588OwnerSourceOrBondRawEdge parameters ell H
            sequence owner hasNonempty
            slot)
          edge :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRawHasNonemptyLineEdge_pointwise_coverage parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OwnerSourceOrBondRawEdge_kernel :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {owner :
      @Equation588PushoutLine parameters ell H
        sequence}
    (hasNonempty :
      @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner)
    (first second :
      @Equation588OwnerSourceOrBondSlotFiber parameters ell H
        sequence owner),
    Eq.{1}
        (@equation588OwnerSourceOrBondRawEdge parameters ell H
          sequence owner hasNonempty first)
        (@equation588OwnerSourceOrBondRawEdge parameters ell H
          sequence owner hasNonempty
          second) ↔
      Eq.{1} first second :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588OwnerSourceOrBondRawEdge_kernel parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OwnerSourceOrBondRawEdge_mem :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {owner :
      @Equation588PushoutLine parameters ell H
        sequence}
    (hasNonempty :
      @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner)
    (slot :
      @Equation588OwnerSourceOrBondSlotFiber parameters ell H
        sequence owner),
    Membership.mem.{0, 0}
      (RawIncidence.edgesOfLine
        (@equation588CandidateRawIncidence parameters ell H
          sequence)
        (DFunLike.coe.{1, 1, 1}
          (@equation588PushoutLineEquivIdentity parameters ell H
            sequence)
          owner))
      (@equation588OwnerSourceOrBondRawEdge parameters ell H
        sequence owner hasNonempty slot) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588OwnerSourceOrBondRawEdge_mem parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588OwnerSurvivingSourceSlotFiber :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          @Equation588PushoutLine parameters ell H
              sequence →
            Type :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588OwnerSurvivingSourceSlotFiber parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

end Boltzmann.HardSphere
