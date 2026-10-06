module

public import Boltzmann.HardSphere.Equation588OrderedRawTraversalFold

/-!
# Equation (5.88): atom nodup for the ordered raw traversal fold

This module records the exact atom list of every right-associated suffix fold
of the attached increasing nonempty-occurrence indices.  The fold atom list is
the flat-map, in attached-index order, of the fixed chosen source-segment raw
atom lists.

Duplicate-freeness is proved pointwise.  Every chosen raw segment inherits
source atom nodup.  Pairwise disjointness for any earlier and later attached
indices follows by transporting their strict index order through the inverse
occurrence/index equivalence to strict order, hence inequality, of their
literal source pieces, and then applying the explicit tagged-atom carrier
theorem.  The proof does not restrict disjointness to adjacent segments and
does not infer any pointwise fact from a length or cardinality identity.

This module proves only the atom-list formula and atom nodup for the ordered
fold.  It does not prove folded edge nodup or edge-fiber coverage, construct a
global `LinePathWellFormed` certificate, add layer or molecule data, or prove
equation (5.88).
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

/-- Strict order of two attached occurrence indices transports through the
inverse occurrence/index equivalence to strict order of their literal source
pieces. -/
theorem equation588OccurrenceOfNonemptyIndex_piece_lt
    (first second : Equation588NonemptyOccurrenceIndex sequence owner)
    (indexLt : first.1 < second.1) :
    (Equation588OccurrenceOfNonemptyIndex sequence owner first).1.1 <
      (Equation588OccurrenceOfNonemptyIndex sequence owner second).1.1 := by
  rw [equation588PushoutLineOccurrenceEquivIndex_symm_piece,
    equation588PushoutLineOccurrenceEquivIndex_symm_piece]
  exact indexLt

/-- Chosen raw atom lists at two strictly ordered attached indices are
disjoint.  The proof uses the exact tagged-atom carrier and the source-piece
inequality recovered from the occurrence/index equivalence. -/
theorem equation588ChosenSourceSegmentRawWalk_atoms_disjoint_of_lt
    (first second : Equation588NonemptyOccurrenceIndex sequence owner)
    (indexLt : first.1 < second.1) :
    List.Disjoint
      (equation588ChosenSourceSegmentRawWalk
        sequence owner first).atoms
      (equation588ChosenSourceSegmentRawWalk
        sequence owner second).atoms := by
  let firstData := equation588ChosenSourceSegmentData sequence owner first
  let secondData := equation588ChosenSourceSegmentData sequence owner second
  have pieceLt := equation588OccurrenceOfNonemptyIndex_piece_lt
    sequence owner first second indexLt
  exact firstData.rawSegment.rawWalk_atoms_disjoint_of_piece_ne
    secondData.rawSegment (ne_of_lt pieceLt)

/-- The chosen raw source-segment atom lists are pairwise disjoint in the
exact increasing attached-index order. -/
theorem equation588OrderedNonemptyOccurrenceIndicesAttached_atoms_pairwise_disjoint :
    (equation588OrderedNonemptyOccurrenceIndicesAttached sequence owner).Pairwise
      (fun first second =>
        List.Disjoint
          (equation588ChosenSourceSegmentRawWalk
            sequence owner first).atoms
          (equation588ChosenSourceSegmentRawWalk
            sequence owner second).atoms) := by
  exact
    (equation588OrderedNonemptyOccurrenceIndicesAttached_pairwise_lt
      sequence owner).imp fun indexLt =>
        equation588ChosenSourceSegmentRawWalk_atoms_disjoint_of_lt
          sequence owner _ _ indexLt

/-- The atom list of the right-associated fold is exactly the flat-map of
the fixed chosen raw source-segment atom lists over its nonempty suffix. -/
theorem equation588OrderedRawTraversalFold_atoms
    (before : List (Equation588NonemptyOccurrenceIndex sequence owner))
    (head : Equation588NonemptyOccurrenceIndex sequence owner)
    (tail : List (Equation588NonemptyOccurrenceIndex sequence owner))
    (whole :
      equation588OrderedNonemptyOccurrenceIndicesAttached sequence owner =
        before ++ head :: tail) :
    (equation588OrderedRawTraversalFold
      sequence owner before head tail whole).atoms =
      (head :: tail).flatMap fun index =>
        (equation588ChosenSourceSegmentRawWalk
          sequence owner index).atoms := by
  induction tail generalizing before head with
  | nil =>
      rw [equation588OrderedRawTraversalFold]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rfl
  | cons upper rest ih =>
      rw [equation588OrderedRawTraversalFold]
      rw [RawIncidence.LineTraversal.splice_atoms]
      rw [List.flatMap_cons]
      apply congrArg
        (List.append
          (equation588ChosenSourceSegmentRawWalk
            sequence owner head).atoms)
      exact ih (before ++ [head]) upper (by
        simpa [List.append_assoc] using whole)

/-- The exact flat-map of all chosen source-segment raw atom lists is
duplicate-free.  Pointwise nodup is supplied by each chosen source
traversal, while pairwise disjointness comes from strict attached-index
order and the dependent tagged-atom carrier. -/
theorem equation588OrderedNonemptyOccurrenceIndicesAttached_flatMap_atoms_nodup :
    ((equation588OrderedNonemptyOccurrenceIndicesAttached sequence owner).flatMap
      fun index =>
        (equation588ChosenSourceSegmentRawWalk
          sequence owner index).atoms).Nodup := by
  rw [List.nodup_flatMap]
  constructor
  · intro index _indexMem
    exact (equation588ChosenSourceSegmentData
      sequence owner index).raw_atoms_nodup
  · exact
      equation588OrderedNonemptyOccurrenceIndicesAttached_atoms_pairwise_disjoint
        sequence owner

/-- Every right-associated fold over an exact nonempty suffix of the attached
ordered list has a duplicate-free atom list. -/
theorem equation588OrderedRawTraversalFold_atoms_nodup
    (before : List (Equation588NonemptyOccurrenceIndex sequence owner))
    (head : Equation588NonemptyOccurrenceIndex sequence owner)
    (tail : List (Equation588NonemptyOccurrenceIndex sequence owner))
    (whole :
      equation588OrderedNonemptyOccurrenceIndicesAttached sequence owner =
        before ++ head :: tail) :
    (equation588OrderedRawTraversalFold
      sequence owner before head tail whole).atoms.Nodup := by
  rw [equation588OrderedRawTraversalFold_atoms
    sequence owner before head tail whole]
  have fullNodup :=
    equation588OrderedNonemptyOccurrenceIndicesAttached_flatMap_atoms_nodup
      sequence owner
  rw [whole, List.flatMap_append] at fullNodup
  exact fullNodup.of_append_right

end

end Section15StructuralEngine

/-! Compatibility API: original regular types and computational entry points
are retained; their proofs and implementation reuse the structural engine. -/

open Boltzmann.Molecule

theorem equation588ChosenSourceSegmentRawWalk_atoms_disjoint_of_lt :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (first second :
      @Equation588NonemptyOccurrenceIndex parameters ell H
        sequence owner),
    LT.lt.{0} (Subtype.val.{1} first) (Subtype.val.{1} second) →
      List.Disjoint.{0}
        (RawIncidence.LineTraversal.atoms
          (@equation588ChosenSourceSegmentRawWalk parameters ell H
            sequence owner first))
        (RawIncidence.LineTraversal.atoms
          (@equation588ChosenSourceSegmentRawWalk parameters ell H
            sequence owner second)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588ChosenSourceSegmentRawWalk_atoms_disjoint_of_lt parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OccurrenceOfNonemptyIndex_piece_lt :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (first second :
      @Equation588NonemptyOccurrenceIndex parameters ell H
        sequence owner),
    LT.lt.{0} (Subtype.val.{1} first) (Subtype.val.{1} second) →
      LT.lt.{0}
        (Sigma.fst.{0, 0}
          (Subtype.val.{1}
            (@Equation588OccurrenceOfNonemptyIndex parameters ell H
              sequence owner first)))
        (Sigma.fst.{0, 0}
          (Subtype.val.{1}
            (@Equation588OccurrenceOfNonemptyIndex parameters ell H
              sequence owner second))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OccurrenceOfNonemptyIndex_piece_lt parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OrderedNonemptyOccurrenceIndicesAttached_atoms_pairwise_disjoint :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence),
    List.Pairwise.{0}
      (fun
          (first second :
            @Equation588NonemptyOccurrenceIndex parameters ell H
              sequence owner) =>
        List.Disjoint.{0}
          (RawIncidence.LineTraversal.atoms
            (@equation588ChosenSourceSegmentRawWalk parameters ell H
              sequence owner first))
          (RawIncidence.LineTraversal.atoms
            (@equation588ChosenSourceSegmentRawWalk parameters ell H
              sequence owner second)))
      (@equation588OrderedNonemptyOccurrenceIndicesAttached parameters ell H
        sequence owner) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedNonemptyOccurrenceIndicesAttached_atoms_pairwise_disjoint parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OrderedNonemptyOccurrenceIndicesAttached_flatMap_atoms_nodup :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence),
    List.Nodup.{0}
      (List.flatMap.{0, 0}
        (fun
            (index :
              @Equation588NonemptyOccurrenceIndex parameters ell H
                sequence owner) =>
          RawIncidence.LineTraversal.atoms
            (@equation588ChosenSourceSegmentRawWalk parameters ell H
              sequence owner index))
        (@equation588OrderedNonemptyOccurrenceIndicesAttached parameters ell H
          sequence owner)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedNonemptyOccurrenceIndicesAttached_flatMap_atoms_nodup parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OrderedRawTraversalFold_atoms :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (before :
      List.{0}
        (@Equation588NonemptyOccurrenceIndex parameters ell H
          sequence owner))
    (head :
      @Equation588NonemptyOccurrenceIndex parameters ell H
        sequence owner)
    (tail :
      List.{0}
        (@Equation588NonemptyOccurrenceIndex parameters ell H
          sequence owner))
    (whole :
      Eq.{1}
        (@equation588OrderedNonemptyOccurrenceIndicesAttached parameters ell H
          sequence owner)
        (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} head tail))),
    Eq.{1}
      (RawIncidence.LineTraversal.atoms
        (@equation588OrderedRawTraversalFold parameters ell H
          sequence owner before head tail
          whole))
      (List.flatMap.{0, 0}
        (fun
            (index :
              @Equation588NonemptyOccurrenceIndex parameters ell H
                sequence owner) =>
          RawIncidence.LineTraversal.atoms
            (@equation588ChosenSourceSegmentRawWalk parameters ell H
              sequence owner index))
        (List.cons.{0} head tail)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedRawTraversalFold_atoms parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OrderedRawTraversalFold_atoms_nodup :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (before :
      List.{0}
        (@Equation588NonemptyOccurrenceIndex parameters ell H
          sequence owner))
    (head :
      @Equation588NonemptyOccurrenceIndex parameters ell H
        sequence owner)
    (tail :
      List.{0}
        (@Equation588NonemptyOccurrenceIndex parameters ell H
          sequence owner))
    (whole :
      Eq.{1}
        (@equation588OrderedNonemptyOccurrenceIndicesAttached parameters ell H
          sequence owner)
        (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} head tail))),
    List.Nodup.{0}
      (RawIncidence.LineTraversal.atoms
        (@equation588OrderedRawTraversalFold parameters ell H
          sequence owner before head tail
          whole)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedRawTraversalFold_atoms_nodup parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

end Boltzmann.HardSphere
