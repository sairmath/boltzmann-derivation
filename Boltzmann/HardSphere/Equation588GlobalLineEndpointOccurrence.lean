module

public import Boltzmann.HardSphere.Equation588GlobalLineEdgeFiber

/-!
# Equation (5.88): first and last nonempty line occurrences

This module selects the first and last literal nonempty occurrences of every
pushout line in the mixed branch of the global equation-(5.88) construction.
The index selectors are the minimum and maximum of the exact finite set of
nonempty occurrence indices.  Their membership, extremal properties, and
relations to the increasing list from the global line-edge-fiber boundary are
proved pointwise.

Literal source occurrences are recovered only through the established
explicit equivalence between the occurrence carrier and its index carrier.
The module records both directions of that representation boundary and proves
that occurrences strictly before or after the selected endpoints are literal
one-edge empty surrogates.

This is an endpoint-occurrence selection boundary only.  It does not prove
that endpoint source edges survive the global redirection, does not construct
raw-incidence line ends or traversals, and makes no `LineEndWellFormed` or
`LinePathWellFormed` claim.  It defines no layers, molecule, representative,
or equation-(5.88) identity.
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

/-! ## Exact first and last nonempty occurrence indices -/

/-- The least exact occurrence index whose literal source occurrence is
nonempty.  The hypothesis is the existing mixed-branch predicate on the same
pushout-line owner. -/
def equation588FirstNonemptyOccurrenceIndex
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    Equation588PushoutLineOccurrenceIndex sequence owner :=
  (equation588PushoutLineNonemptyOccurrenceIndices sequence owner).min'
    hasNonempty

/-- The greatest exact occurrence index whose literal source occurrence is
nonempty. -/
def equation588LastNonemptyOccurrenceIndex
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    Equation588PushoutLineOccurrenceIndex sequence owner :=
  (equation588PushoutLineNonemptyOccurrenceIndices sequence owner).max'
    hasNonempty

/-- The selected first index belongs to the exact finite set of nonempty
occurrence indices. -/
theorem equation588FirstNonemptyOccurrenceIndex_mem
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    equation588FirstNonemptyOccurrenceIndex sequence owner hasNonempty ∈
      equation588PushoutLineNonemptyOccurrenceIndices sequence owner := by
  exact Finset.min'_mem _ hasNonempty

/-- The selected last index belongs to the exact finite set of nonempty
occurrence indices. -/
theorem equation588LastNonemptyOccurrenceIndex_mem
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    equation588LastNonemptyOccurrenceIndex sequence owner hasNonempty ∈
      equation588PushoutLineNonemptyOccurrenceIndices sequence owner := by
  exact Finset.max'_mem _ hasNonempty

/-- The literal occurrence represented by the selected first index is
nonempty. -/
theorem equation588FirstNonemptyOccurrenceIndex_nonempty
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner
      (equation588FirstNonemptyOccurrenceIndex
        sequence owner hasNonempty) :=
  (equation588PushoutLineNonemptyOccurrenceIndices_mem_iff
    sequence owner _).mp
      (equation588FirstNonemptyOccurrenceIndex_mem
        sequence owner hasNonempty)

/-- The literal occurrence represented by the selected last index is
nonempty. -/
theorem equation588LastNonemptyOccurrenceIndex_nonempty
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner
      (equation588LastNonemptyOccurrenceIndex sequence owner hasNonempty) :=
  (equation588PushoutLineNonemptyOccurrenceIndices_mem_iff
    sequence owner _).mp
      (equation588LastNonemptyOccurrenceIndex_mem
        sequence owner hasNonempty)

/-- The selected first index is at most every exact nonempty occurrence
index of the same owner. -/
theorem equation588FirstNonemptyOccurrenceIndex_le
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner)
    (index : Equation588PushoutLineOccurrenceIndex sequence owner)
    (nonempty :
      Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner index) :
    equation588FirstNonemptyOccurrenceIndex sequence owner hasNonempty ≤
      index := by
  apply Finset.min'_le
  exact (equation588PushoutLineNonemptyOccurrenceIndices_mem_iff
    sequence owner index).mpr nonempty

/-- Every exact nonempty occurrence index of the same owner is at most the
selected last index. -/
theorem equation588LastNonemptyOccurrenceIndex_ge
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner)
    (index : Equation588PushoutLineOccurrenceIndex sequence owner)
    (nonempty :
      Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner index) :
    index ≤ equation588LastNonemptyOccurrenceIndex
      sequence owner hasNonempty := by
  apply Finset.le_max'
  exact (equation588PushoutLineNonemptyOccurrenceIndices_mem_iff
    sequence owner index).mpr nonempty

/-- Exact least-element specification of the first nonempty occurrence
index. -/
theorem equation588FirstNonemptyOccurrenceIndex_spec
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner
        (equation588FirstNonemptyOccurrenceIndex
          sequence owner hasNonempty) ∧
      ∀ index,
        Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner index →
          equation588FirstNonemptyOccurrenceIndex
              sequence owner hasNonempty ≤
            index :=
  ⟨equation588FirstNonemptyOccurrenceIndex_nonempty
      sequence owner hasNonempty,
    equation588FirstNonemptyOccurrenceIndex_le
      sequence owner hasNonempty⟩

/-- Exact greatest-element specification of the last nonempty occurrence
index. -/
theorem equation588LastNonemptyOccurrenceIndex_spec
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner
        (equation588LastNonemptyOccurrenceIndex sequence owner hasNonempty) ∧
      ∀ index,
        Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner index →
          index ≤ equation588LastNonemptyOccurrenceIndex
            sequence owner hasNonempty :=
  ⟨equation588LastNonemptyOccurrenceIndex_nonempty
      sequence owner hasNonempty,
    equation588LastNonemptyOccurrenceIndex_ge
      sequence owner hasNonempty⟩

/-- The selected first nonempty occurrence index does not follow the selected
last index. -/
theorem equation588FirstNonemptyOccurrenceIndex_le_last
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    equation588FirstNonemptyOccurrenceIndex sequence owner hasNonempty ≤
      equation588LastNonemptyOccurrenceIndex sequence owner hasNonempty :=
  equation588FirstNonemptyOccurrenceIndex_le
    sequence owner hasNonempty _
      (equation588LastNonemptyOccurrenceIndex_nonempty
        sequence owner hasNonempty)

/-- An exact occurrence index is the selected first index if and only if it
is nonempty and is no greater than every nonempty index of the same owner. -/
theorem equation588FirstNonemptyOccurrenceIndex_eq_iff
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner)
    (index : Equation588PushoutLineOccurrenceIndex sequence owner) :
    equation588FirstNonemptyOccurrenceIndex sequence owner hasNonempty =
        index ↔
      Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner index ∧
        ∀ other,
          Equation588PushoutLineOccurrenceIndexIsNonempty
              sequence owner other →
            index ≤ other := by
  constructor
  · intro equal
    subst index
    exact equation588FirstNonemptyOccurrenceIndex_spec
      sequence owner hasNonempty
  · rintro ⟨nonempty, least⟩
    exact le_antisymm
      (equation588FirstNonemptyOccurrenceIndex_le
        sequence owner hasNonempty index nonempty)
      (least _ (equation588FirstNonemptyOccurrenceIndex_nonempty
        sequence owner hasNonempty))

/-- An exact occurrence index is the selected last index if and only if it
is nonempty and is no less than every nonempty index of the same owner. -/
theorem equation588LastNonemptyOccurrenceIndex_eq_iff
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner)
    (index : Equation588PushoutLineOccurrenceIndex sequence owner) :
    equation588LastNonemptyOccurrenceIndex sequence owner hasNonempty =
        index ↔
      Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner index ∧
        ∀ other,
          Equation588PushoutLineOccurrenceIndexIsNonempty
              sequence owner other →
            other ≤ index := by
  constructor
  · intro equal
    subst index
    exact equation588LastNonemptyOccurrenceIndex_spec
      sequence owner hasNonempty
  · rintro ⟨nonempty, greatest⟩
    exact le_antisymm
      (greatest _ (equation588LastNonemptyOccurrenceIndex_nonempty
        sequence owner hasNonempty))
      (equation588LastNonemptyOccurrenceIndex_ge
        sequence owner hasNonempty index nonempty)

/-- No exact occurrence index strictly before the selected first index is
nonempty. -/
theorem equation588_no_nonemptyOccurrenceIndex_before_first
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner)
    (earlier : Equation588PushoutLineOccurrenceIndex sequence owner)
    (earlier_lt : earlier <
      equation588FirstNonemptyOccurrenceIndex
        sequence owner hasNonempty) :
    ¬ Equation588PushoutLineOccurrenceIndexIsNonempty
      sequence owner earlier := by
  intro nonempty
  exact (not_lt_of_ge (equation588FirstNonemptyOccurrenceIndex_le
    sequence owner hasNonempty earlier nonempty)) earlier_lt

/-- No exact occurrence index strictly after the selected last index is
nonempty. -/
theorem equation588_no_nonemptyOccurrenceIndex_after_last
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner)
    (later : Equation588PushoutLineOccurrenceIndex sequence owner)
    (last_lt :
      equation588LastNonemptyOccurrenceIndex
        sequence owner hasNonempty < later) :
    ¬ Equation588PushoutLineOccurrenceIndexIsNonempty
      sequence owner later := by
  intro nonempty
  exact (not_lt_of_ge (equation588LastNonemptyOccurrenceIndex_ge
    sequence owner hasNonempty later nonempty)) last_lt

/-! ## Relation to the exact increasing list -/

/-- The first nonempty occurrence index is exactly the head of the established
increasing list of nonempty occurrence indices. -/
theorem equation588FirstNonemptyOccurrenceIndex_eq_head_ordered
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    equation588FirstNonemptyOccurrenceIndex sequence owner hasNonempty =
      (equation588OrderedNonemptyOccurrenceIndices sequence owner).head
        ((equation588OrderedNonemptyOccurrenceIndices_ne_nil_iff
          sequence owner).mpr hasNonempty) := by
  unfold equation588FirstNonemptyOccurrenceIndex
  rw [List.head_eq_getElem_zero]
  exact Finset.min'_eq_sorted_zero

/-- The last nonempty occurrence index is exactly the last element of the
established increasing list of nonempty occurrence indices. -/
theorem equation588LastNonemptyOccurrenceIndex_eq_getLast_ordered
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    equation588LastNonemptyOccurrenceIndex sequence owner hasNonempty =
      (equation588OrderedNonemptyOccurrenceIndices sequence owner).getLast
        ((equation588OrderedNonemptyOccurrenceIndices_ne_nil_iff
          sequence owner).mpr hasNonempty) := by
  unfold equation588LastNonemptyOccurrenceIndex
  rw [List.getLast_eq_getElem]
  exact Finset.max'_eq_sorted_last

/-! ## Explicit occurrence/index representation bridge -/

/-- The literal first nonempty source occurrence, recovered only through the
inverse of the exact occurrence/index equivalence. -/
def equation588FirstNonemptyOccurrence
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    Equation588PushoutLineOccurrence sequence owner :=
  (equation588PushoutLineOccurrenceEquivIndex sequence owner).symm
    (equation588FirstNonemptyOccurrenceIndex
      sequence owner hasNonempty)

/-- The literal last nonempty source occurrence, recovered only through the
inverse of the exact occurrence/index equivalence. -/
def equation588LastNonemptyOccurrence
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    Equation588PushoutLineOccurrence sequence owner :=
  (equation588PushoutLineOccurrenceEquivIndex sequence owner).symm
    (equation588LastNonemptyOccurrenceIndex sequence owner hasNonempty)

/-- Mapping the selected first literal occurrence back across the explicit
equivalence returns the selected first index. -/
@[simp] theorem equation588FirstNonemptyOccurrence_equivIndex
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    equation588PushoutLineOccurrenceEquivIndex sequence owner
        (equation588FirstNonemptyOccurrence sequence owner hasNonempty) =
      equation588FirstNonemptyOccurrenceIndex
        sequence owner hasNonempty := by
  exact (equation588PushoutLineOccurrenceEquivIndex
    sequence owner).apply_symm_apply _

/-- Mapping the selected last literal occurrence back across the explicit
equivalence returns the selected last index. -/
@[simp] theorem equation588LastNonemptyOccurrence_equivIndex
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    equation588PushoutLineOccurrenceEquivIndex sequence owner
        (equation588LastNonemptyOccurrence sequence owner hasNonempty) =
      equation588LastNonemptyOccurrenceIndex
        sequence owner hasNonempty := by
  exact (equation588PushoutLineOccurrenceEquivIndex
    sequence owner).apply_symm_apply _

/-- The selected first literal occurrence is not the one-edge empty
surrogate. -/
theorem equation588FirstNonemptyOccurrence_nonempty
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    ¬ Equation588PushoutLineOccurrenceIsEmpty
      (equation588FirstNonemptyOccurrence sequence owner hasNonempty) := by
  exact equation588FirstNonemptyOccurrenceIndex_nonempty
    sequence owner hasNonempty

/-- The selected last literal occurrence is not the one-edge empty
surrogate. -/
theorem equation588LastNonemptyOccurrence_nonempty
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    ¬ Equation588PushoutLineOccurrenceIsEmpty
      (equation588LastNonemptyOccurrence sequence owner hasNonempty) := by
  exact equation588LastNonemptyOccurrenceIndex_nonempty
    sequence owner hasNonempty

/-- The first literal occurrence and the first occurrence index have exactly
the same piece, by the inverse-equivalence piece theorem. -/
@[simp] theorem equation588FirstNonemptyOccurrence_piece
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    (equation588FirstNonemptyOccurrence
        sequence owner hasNonempty).1.1 =
      (equation588FirstNonemptyOccurrenceIndex
        sequence owner hasNonempty).1 := by
  exact equation588PushoutLineOccurrenceEquivIndex_symm_piece
    sequence owner _

/-- The last literal occurrence and the last occurrence index have exactly
the same piece, by the inverse-equivalence piece theorem. -/
@[simp] theorem equation588LastNonemptyOccurrence_piece
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    (equation588LastNonemptyOccurrence
        sequence owner hasNonempty).1.1 =
      (equation588LastNonemptyOccurrenceIndex
        sequence owner hasNonempty).1 := by
  exact equation588PushoutLineOccurrenceEquivIndex_symm_piece
    sequence owner _

/-- The piece of the selected first literal occurrence is at most the piece
of the selected last literal occurrence. -/
theorem equation588FirstNonemptyOccurrence_piece_le_last
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner) :
    (equation588FirstNonemptyOccurrence
        sequence owner hasNonempty).1.1 ≤
      (equation588LastNonemptyOccurrence
        sequence owner hasNonempty).1.1 := by
  rw [equation588FirstNonemptyOccurrence_piece,
    equation588LastNonemptyOccurrence_piece]
  exact equation588FirstNonemptyOccurrenceIndex_le_last
    sequence owner hasNonempty

/-- Every literal occurrence of the same owner strictly before the selected
first occurrence is the one-edge empty surrogate. -/
theorem equation588_no_nonemptyOccurrence_before_first
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner)
    (earlier : Equation588PushoutLineOccurrence sequence owner)
    (earlier_lt : earlier.1.1.1 <
      (equation588FirstNonemptyOccurrence
        sequence owner hasNonempty).1.1.1) :
    Equation588PushoutLineOccurrenceIsEmpty earlier := by
  by_contra nonempty
  have indexLt :
      equation588PushoutLineOccurrenceEquivIndex sequence owner earlier <
        equation588FirstNonemptyOccurrenceIndex
          sequence owner hasNonempty := by
    change
      (equation588PushoutLineOccurrenceEquivIndex
        sequence owner earlier).1 <
        (equation588FirstNonemptyOccurrenceIndex
          sequence owner hasNonempty).1
    rw [equation588PushoutLineOccurrenceEquivIndex_piece]
    simpa using earlier_lt
  have indexNonempty :
      Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner
        (equation588PushoutLineOccurrenceEquivIndex
          sequence owner earlier) := by
    unfold Equation588PushoutLineOccurrenceIndexIsNonempty
    simpa using nonempty
  exact (equation588_no_nonemptyOccurrenceIndex_before_first
    sequence owner hasNonempty
      (equation588PushoutLineOccurrenceEquivIndex sequence owner earlier)
      indexLt) indexNonempty

/-- Every literal occurrence of the same owner strictly after the selected
last occurrence is the one-edge empty surrogate. -/
theorem equation588_no_nonemptyOccurrence_after_last
    (hasNonempty :
      Equation588PushoutLineHasNonemptyOccurrence sequence owner)
    (later : Equation588PushoutLineOccurrence sequence owner)
    (last_lt :
      (equation588LastNonemptyOccurrence
        sequence owner hasNonempty).1.1.1 < later.1.1.1) :
    Equation588PushoutLineOccurrenceIsEmpty later := by
  by_contra nonempty
  have indexLt :
      equation588LastNonemptyOccurrenceIndex sequence owner hasNonempty <
        equation588PushoutLineOccurrenceEquivIndex sequence owner later := by
    change
      (equation588LastNonemptyOccurrenceIndex
        sequence owner hasNonempty).1 <
        (equation588PushoutLineOccurrenceEquivIndex
          sequence owner later).1
    rw [equation588PushoutLineOccurrenceEquivIndex_piece]
    simpa using last_lt
  have indexNonempty :
      Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner
        (equation588PushoutLineOccurrenceEquivIndex sequence owner later) := by
    unfold Equation588PushoutLineOccurrenceIndexIsNonempty
    simpa using nonempty
  exact (equation588_no_nonemptyOccurrenceIndex_after_last
    sequence owner hasNonempty
      (equation588PushoutLineOccurrenceEquivIndex sequence owner later)
      indexLt) indexNonempty

end

end Section15StructuralEngine

/-! Compatibility API: original regular types and computational entry points
are retained; their proofs and implementation reuse the structural engine. -/

open Boltzmann.Molecule

noncomputable abbrev equation588FirstNonemptyOccurrence :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          (owner :
              @Equation588PushoutLine parameters ell H
                sequence) →
            @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
                sequence owner →
              @Equation588PushoutLineOccurrence parameters ell H
                sequence owner :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588FirstNonemptyOccurrence parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588_no_nonemptyOccurrence_before_first :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (hasNonempty :
      @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner)
    (earlier :
      @Equation588PushoutLineOccurrence parameters ell H
        sequence owner),
    LT.lt.{0} (Subtype.val.{1} (Sigma.fst.{0, 0} (Subtype.val.{1} earlier)))
        (Subtype.val.{1}
          (Sigma.fst.{0, 0}
            (Subtype.val.{1}
              (@equation588FirstNonemptyOccurrence parameters ell H
                sequence owner
                hasNonempty)))) →
      @Equation588PushoutLineOccurrenceIsEmpty parameters ell H
        sequence owner earlier :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588_no_nonemptyOccurrence_before_first parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588FirstNonemptyOccurrence_nonempty :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (hasNonempty :
      @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner),
    ¬@Equation588PushoutLineOccurrenceIsEmpty parameters ell H
        sequence owner
        (@equation588FirstNonemptyOccurrence parameters ell H
          sequence owner hasNonempty) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588FirstNonemptyOccurrence_nonempty parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588FirstNonemptyOccurrenceIndex :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          (owner :
              @Equation588PushoutLine parameters ell H
                sequence) →
            @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
                sequence owner →
              @Equation588PushoutLineOccurrenceIndex parameters ell H
                sequence owner :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588FirstNonemptyOccurrenceIndex parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588_no_nonemptyOccurrenceIndex_before_first :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (hasNonempty :
      @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner)
    (earlier :
      @Equation588PushoutLineOccurrenceIndex parameters ell H
        sequence owner),
    LT.lt.{0} earlier
        (@equation588FirstNonemptyOccurrenceIndex parameters ell H
          sequence owner hasNonempty) →
      ¬@Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
          sequence owner earlier :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588_no_nonemptyOccurrenceIndex_before_first parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588FirstNonemptyOccurrence_equivIndex :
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
      (DFunLike.coe.{1, 1, 1}
        (@equation588PushoutLineOccurrenceEquivIndex parameters ell H
          sequence owner)
        (@equation588FirstNonemptyOccurrence parameters ell H
          sequence owner hasNonempty))
      (@equation588FirstNonemptyOccurrenceIndex parameters ell H
        sequence owner hasNonempty) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588FirstNonemptyOccurrence_equivIndex parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588FirstNonemptyOccurrence_piece :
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
      (Sigma.fst.{0, 0}
        (Subtype.val.{1}
          (@equation588FirstNonemptyOccurrence parameters ell H
            sequence owner hasNonempty)))
      (Subtype.val.{1}
        (@equation588FirstNonemptyOccurrenceIndex parameters ell H
          sequence owner hasNonempty)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588FirstNonemptyOccurrence_piece parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588FirstNonemptyOccurrenceIndex_eq_head_ordered :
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
      (@equation588FirstNonemptyOccurrenceIndex parameters ell H
        sequence owner hasNonempty)
      (List.head.{0}
        (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
          sequence owner)
        (Iff.mpr
          (@equation588OrderedNonemptyOccurrenceIndices_ne_nil_iff parameters ell H
            sequence owner)
          hasNonempty)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588FirstNonemptyOccurrenceIndex_eq_head_ordered parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588FirstNonemptyOccurrenceIndex_eq_iff :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (hasNonempty :
      @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner)
    (index :
      @Equation588PushoutLineOccurrenceIndex parameters ell H
        sequence owner),
    Eq.{1}
        (@equation588FirstNonemptyOccurrenceIndex parameters ell H
          sequence owner hasNonempty)
        index ↔
      @Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
          sequence owner index ∧
        ∀
          (other :
            @Equation588PushoutLineOccurrenceIndex parameters ell H
              sequence owner),
          @Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
              sequence owner other →
            LE.le.{0} index other :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588FirstNonemptyOccurrenceIndex_eq_iff parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588FirstNonemptyOccurrenceIndex_le :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (hasNonempty :
      @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner)
    (index :
      @Equation588PushoutLineOccurrenceIndex parameters ell H
        sequence owner),
    @Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
        sequence owner index →
      LE.le.{0}
        (@equation588FirstNonemptyOccurrenceIndex parameters ell H
          sequence owner hasNonempty)
        index :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588FirstNonemptyOccurrenceIndex_le parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588FirstNonemptyOccurrenceIndex_mem :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (hasNonempty :
      @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner),
    Membership.mem.{0, 0}
      (@equation588PushoutLineNonemptyOccurrenceIndices parameters ell H
        sequence owner)
      (@equation588FirstNonemptyOccurrenceIndex parameters ell H
        sequence owner hasNonempty) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588FirstNonemptyOccurrenceIndex_mem parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588FirstNonemptyOccurrenceIndex_nonempty :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (hasNonempty :
      @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner),
    @Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
      sequence owner
      (@equation588FirstNonemptyOccurrenceIndex parameters ell H
        sequence owner hasNonempty) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588FirstNonemptyOccurrenceIndex_nonempty parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588FirstNonemptyOccurrenceIndex_spec :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (hasNonempty :
      @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner),
    @Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
        sequence owner
        (@equation588FirstNonemptyOccurrenceIndex parameters ell H
          sequence owner hasNonempty) ∧
      ∀
        (index :
          @Equation588PushoutLineOccurrenceIndex parameters ell H
            sequence owner),
        @Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
            sequence owner index →
          LE.le.{0}
            (@equation588FirstNonemptyOccurrenceIndex parameters ell H
              sequence owner hasNonempty)
            index :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588FirstNonemptyOccurrenceIndex_spec parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588LastNonemptyOccurrence :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          (owner :
              @Equation588PushoutLine parameters ell H
                sequence) →
            @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
                sequence owner →
              @Equation588PushoutLineOccurrence parameters ell H
                sequence owner :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588LastNonemptyOccurrence parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588_no_nonemptyOccurrence_after_last :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (hasNonempty :
      @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner)
    (later :
      @Equation588PushoutLineOccurrence parameters ell H
        sequence owner),
    LT.lt.{0}
        (Subtype.val.{1}
          (Sigma.fst.{0, 0}
            (Subtype.val.{1}
              (@equation588LastNonemptyOccurrence parameters ell H
                sequence owner
                hasNonempty))))
        (Subtype.val.{1} (Sigma.fst.{0, 0} (Subtype.val.{1} later))) →
      @Equation588PushoutLineOccurrenceIsEmpty parameters ell H
        sequence owner later :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588_no_nonemptyOccurrence_after_last parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588FirstNonemptyOccurrence_piece_le_last :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (hasNonempty :
      @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner),
    LE.le.{0}
      (Sigma.fst.{0, 0}
        (Subtype.val.{1}
          (@equation588FirstNonemptyOccurrence parameters ell H
            sequence owner hasNonempty)))
      (Sigma.fst.{0, 0}
        (Subtype.val.{1}
          (@equation588LastNonemptyOccurrence parameters ell H
            sequence owner hasNonempty))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588FirstNonemptyOccurrence_piece_le_last parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588LastNonemptyOccurrence_nonempty :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (hasNonempty :
      @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner),
    ¬@Equation588PushoutLineOccurrenceIsEmpty parameters ell H
        sequence owner
        (@equation588LastNonemptyOccurrence parameters ell H
          sequence owner hasNonempty) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588LastNonemptyOccurrence_nonempty parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588LastNonemptyOccurrenceIndex :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          (owner :
              @Equation588PushoutLine parameters ell H
                sequence) →
            @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
                sequence owner →
              @Equation588PushoutLineOccurrenceIndex parameters ell H
                sequence owner :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588LastNonemptyOccurrenceIndex parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588_no_nonemptyOccurrenceIndex_after_last :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (hasNonempty :
      @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner)
    (later :
      @Equation588PushoutLineOccurrenceIndex parameters ell H
        sequence owner),
    LT.lt.{0}
        (@equation588LastNonemptyOccurrenceIndex parameters ell H
          sequence owner hasNonempty)
        later →
      ¬@Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
          sequence owner later :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588_no_nonemptyOccurrenceIndex_after_last parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588FirstNonemptyOccurrenceIndex_le_last :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (hasNonempty :
      @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner),
    LE.le.{0}
      (@equation588FirstNonemptyOccurrenceIndex parameters ell H
        sequence owner hasNonempty)
      (@equation588LastNonemptyOccurrenceIndex parameters ell H
        sequence owner hasNonempty) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588FirstNonemptyOccurrenceIndex_le_last parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588LastNonemptyOccurrence_equivIndex :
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
      (DFunLike.coe.{1, 1, 1}
        (@equation588PushoutLineOccurrenceEquivIndex parameters ell H
          sequence owner)
        (@equation588LastNonemptyOccurrence parameters ell H
          sequence owner hasNonempty))
      (@equation588LastNonemptyOccurrenceIndex parameters ell H
        sequence owner hasNonempty) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588LastNonemptyOccurrence_equivIndex parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588LastNonemptyOccurrence_piece :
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
      (Sigma.fst.{0, 0}
        (Subtype.val.{1}
          (@equation588LastNonemptyOccurrence parameters ell H
            sequence owner hasNonempty)))
      (Subtype.val.{1}
        (@equation588LastNonemptyOccurrenceIndex parameters ell H
          sequence owner hasNonempty)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588LastNonemptyOccurrence_piece parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588LastNonemptyOccurrenceIndex_eq_getLast_ordered :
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
      (@equation588LastNonemptyOccurrenceIndex parameters ell H
        sequence owner hasNonempty)
      (List.getLast.{0}
        (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
          sequence owner)
        (Iff.mpr
          (@equation588OrderedNonemptyOccurrenceIndices_ne_nil_iff parameters ell H
            sequence owner)
          hasNonempty)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588LastNonemptyOccurrenceIndex_eq_getLast_ordered parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588LastNonemptyOccurrenceIndex_eq_iff :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (hasNonempty :
      @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner)
    (index :
      @Equation588PushoutLineOccurrenceIndex parameters ell H
        sequence owner),
    Eq.{1}
        (@equation588LastNonemptyOccurrenceIndex parameters ell H
          sequence owner hasNonempty)
        index ↔
      @Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
          sequence owner index ∧
        ∀
          (other :
            @Equation588PushoutLineOccurrenceIndex parameters ell H
              sequence owner),
          @Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
              sequence owner other →
            LE.le.{0} other index :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588LastNonemptyOccurrenceIndex_eq_iff parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588LastNonemptyOccurrenceIndex_ge :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (hasNonempty :
      @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner)
    (index :
      @Equation588PushoutLineOccurrenceIndex parameters ell H
        sequence owner),
    @Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
        sequence owner index →
      LE.le.{0} index
        (@equation588LastNonemptyOccurrenceIndex parameters ell H
          sequence owner hasNonempty) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588LastNonemptyOccurrenceIndex_ge parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588LastNonemptyOccurrenceIndex_mem :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (hasNonempty :
      @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner),
    Membership.mem.{0, 0}
      (@equation588PushoutLineNonemptyOccurrenceIndices parameters ell H
        sequence owner)
      (@equation588LastNonemptyOccurrenceIndex parameters ell H
        sequence owner hasNonempty) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588LastNonemptyOccurrenceIndex_mem parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588LastNonemptyOccurrenceIndex_nonempty :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (hasNonempty :
      @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner),
    @Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
      sequence owner
      (@equation588LastNonemptyOccurrenceIndex parameters ell H
        sequence owner hasNonempty) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588LastNonemptyOccurrenceIndex_nonempty parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588LastNonemptyOccurrenceIndex_spec :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (hasNonempty :
      @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner),
    @Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
        sequence owner
        (@equation588LastNonemptyOccurrenceIndex parameters ell H
          sequence owner hasNonempty) ∧
      ∀
        (index :
          @Equation588PushoutLineOccurrenceIndex parameters ell H
            sequence owner),
        @Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
            sequence owner index →
          LE.le.{0} index
            (@equation588LastNonemptyOccurrenceIndex parameters ell H
              sequence owner hasNonempty) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588LastNonemptyOccurrenceIndex_spec parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

end Boltzmann.HardSphere
