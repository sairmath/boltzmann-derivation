module

public import Boltzmann.HardSphere.Equation588GlobalLineEdgeFiber

/-!
# Equation (5.88): exact source-end consumption

This module characterizes, point by point, which literal source endpoints are
consumed by the equation-(5.88) maximal-gap compression bonds.  For a
nonempty occurrence, its top edge is consumed exactly when the same pushout
line has a later nonempty occurrence index, and its bottom edge is consumed
exactly when that line has an earlier nonempty occurrence index.

Both reverse implications construct the exact maximal index gap and retain
the dependent global bond, endpoint role, and pushout-owner transports.  The
resulting endpoint-survival statements therefore identify the last nonempty
occurrence's top edge and the first nonempty occurrence's bottom edge without
using any aggregate cardinality identity.

This file constructs no final bottom- or top-end selector and proves no
`LineEndWellFormed` or `LinePathWellFormed` statement.  It also defines no
layer data, link data, molecule, representative, or equation-(5.88)
identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
namespace Section15StructuralEngine

open Boltzmann.Molecule

noncomputable section

/-! ## Tagged-line recovery and opposite-role exclusion -/

/-- Equality of literal top edges recovers equality of the tagged source
occurrences, even before fixing a common pushout owner. -/
theorem equation588OccurrenceLine_eq_of_topEdge_eq
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    {firstOwner secondOwner : Equation588PushoutLine sequence}
    (first : Equation588PushoutLineOccurrence sequence firstOwner)
    (second : Equation588PushoutLineOccurrence sequence secondOwner)
    (equal : equation588PushoutLineOccurrenceTopEdge first =
      equation588PushoutLineOccurrenceTopEdge second) :
    first.1 = second.1 := by
  have mapped := congrArg (equation588TaggedEdgeOwner sequence) equal
  simpa using mapped

/-- Equality of literal bottom edges recovers equality of the tagged source
occurrences, even before fixing a common pushout owner. -/
theorem equation588OccurrenceLine_eq_of_bottomEdge_eq
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    {firstOwner secondOwner : Equation588PushoutLine sequence}
    (first : Equation588PushoutLineOccurrence sequence firstOwner)
    (second : Equation588PushoutLineOccurrence sequence secondOwner)
    (equal : equation588PushoutLineOccurrenceBottomEdge first =
      equation588PushoutLineOccurrenceBottomEdge second) :
    first.1 = second.1 := by
  have mapped := congrArg (equation588TaggedEdgeOwner sequence) equal
  simpa using mapped

/-- A literal top edge cannot be a literal bottom edge when the top-edge
occurrence is nonempty. -/
theorem equation588OccurrenceTopEdge_ne_bottomEdge_of_nonempty
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    {firstOwner secondOwner : Equation588PushoutLine sequence}
    (first : Equation588PushoutLineOccurrence sequence firstOwner)
    (second : Equation588PushoutLineOccurrence sequence secondOwner)
    (firstNonempty : ¬ Equation588PushoutLineOccurrenceIsEmpty first) :
    equation588PushoutLineOccurrenceTopEdge first ≠
      equation588PushoutLineOccurrenceBottomEdge second := by
  intro equal
  have lineEqual : first.1 = second.1 := by
    have mapped := congrArg (equation588TaggedEdgeOwner sequence) equal
    simpa using mapped
  have sameOwner : firstOwner = secondOwner := by
    calc
      firstOwner = equation588PushoutLineMk sequence first.1 := first.2.symm
      _ = equation588PushoutLineMk sequence second.1 :=
        congrArg (equation588PushoutLineMk sequence) lineEqual
      _ = secondOwner := second.2
  subst secondOwner
  have occurrenceEqual : first = second := Subtype.ext lineEqual
  subst second
  exact firstNonempty
    (equation588PushoutLineOccurrence_empty_of_topEdge_eq_bottomEdge
      first equal)

/-- A literal bottom edge cannot be a literal top edge when the bottom-edge
occurrence is nonempty. -/
theorem equation588OccurrenceBottomEdge_ne_topEdge_of_nonempty
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    {firstOwner secondOwner : Equation588PushoutLine sequence}
    (first : Equation588PushoutLineOccurrence sequence firstOwner)
    (second : Equation588PushoutLineOccurrence sequence secondOwner)
    (firstNonempty : ¬ Equation588PushoutLineOccurrenceIsEmpty first) :
    equation588PushoutLineOccurrenceBottomEdge first ≠
      equation588PushoutLineOccurrenceTopEdge second := by
  intro equal
  have lineEqual : first.1 = second.1 := by
    have mapped := congrArg (equation588TaggedEdgeOwner sequence) equal
    simpa using mapped
  have sameOwner : firstOwner = secondOwner := by
    calc
      firstOwner = equation588PushoutLineMk sequence first.1 := first.2.symm
      _ = equation588PushoutLineMk sequence second.1 :=
        congrArg (equation588PushoutLineMk sequence) lineEqual
      _ = secondOwner := second.2
  subst secondOwner
  have occurrenceEqual : first = second := Subtype.ext lineEqual
  subst second
  exact firstNonempty
    (equation588PushoutLineOccurrence_empty_of_topEdge_eq_bottomEdge
      first equal.symm)

/-! ## Exact top- and bottom-end consumption criteria -/

/-- The top endpoint of a nonempty literal occurrence is consumed exactly
when the same pushout line has a later nonempty occurrence index.  The
forward direction retains the exact compression bond and role witness; the
reverse direction constructs the maximal gap beginning at this index. -/
theorem equation588OccurrenceTopEdge_consumed_iff_exists_later_nonempty
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    {owner : Equation588PushoutLine sequence}
    (occurrence : Equation588PushoutLineOccurrence sequence owner)
    (nonempty : ¬ Equation588PushoutLineOccurrenceIsEmpty occurrence) :
    Equation588TaggedEdgeConsumed
        (equation588PushoutLineOccurrenceTopEdge occurrence) ↔
      ∃ upper : Equation588PushoutLineOccurrenceIndex sequence owner,
        Equation588PushoutLineOccurrenceIndexIsNonempty
            sequence owner upper ∧
          equation588PushoutLineOccurrenceEquivIndex sequence owner
              occurrence < upper := by
  constructor
  · rintro ⟨bond, role, boundaryEqual⟩
    cases role with
    | leftTop =>
        let run := equation588GlobalCompressionBondRun bond
        have lineEqual : run.lower.1 = occurrence.1 :=
          equation588OccurrenceLine_eq_of_topEdge_eq
            run.lower occurrence boundaryEqual
        have ownerEqual : bond.1 = owner := by
          calc
            bond.1 = equation588PushoutLineMk sequence run.lower.1 :=
              run.lower.2.symm
            _ = equation588PushoutLineMk sequence occurrence.1 :=
              congrArg (equation588PushoutLineMk sequence) lineEqual
            _ = owner := occurrence.2
        subst owner
        have occurrenceEqual : occurrence = run.lower :=
          Subtype.ext lineEqual.symm
        refine ⟨bond.2.upper, bond.2.upper_nonempty, ?_⟩
        rw [occurrenceEqual]
        simpa [run, equation588GlobalCompressionBondRun] using
          bond.2.lower_lt_upper
    | rightBottom =>
        exact False.elim
          (equation588OccurrenceTopEdge_ne_bottomEdge_of_nonempty occurrence
            (equation588GlobalCompressionBondRun bond).upper nonempty
            boundaryEqual.symm)
  · rintro ⟨upper, upperNonempty, lower_lt_upper⟩
    let lower := equation588PushoutLineOccurrenceEquivIndex
      sequence owner occurrence
    have lowerNonempty :
        Equation588PushoutLineOccurrenceIndexIsNonempty
          sequence owner lower := by
      unfold Equation588PushoutLineOccurrenceIndexIsNonempty
      simpa [lower] using nonempty
    let gap := equation588MaximalEmptyGapFromNonemptyLower
      (Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner)
      lower lowerNonempty ⟨upper, upperNonempty, lower_lt_upper⟩
    let bond : Equation588GlobalCompressionBond sequence := ⟨owner, gap⟩
    refine ⟨bond, .leftTop, ?_⟩
    change equation588PushoutLineOccurrenceTopEdge
        (equation588GlobalCompressionBondRun bond).lower =
      equation588PushoutLineOccurrenceTopEdge occurrence
    apply congrArg equation588PushoutLineOccurrenceTopEdge
    apply (equation588PushoutLineOccurrenceEquivIndex
      sequence owner).injective
    simp [bond, gap, lower, equation588GlobalCompressionBondRun]

/-- The bottom endpoint of a nonempty literal occurrence is consumed exactly
when the same pushout line has an earlier nonempty occurrence index.  This is
the role-reversed companion to the top-end theorem, with an independently
constructed maximal gap ending at this index. -/
theorem equation588OccurrenceBottomEdge_consumed_iff_exists_earlier_nonempty
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    {owner : Equation588PushoutLine sequence}
    (occurrence : Equation588PushoutLineOccurrence sequence owner)
    (nonempty : ¬ Equation588PushoutLineOccurrenceIsEmpty occurrence) :
    Equation588TaggedEdgeConsumed
        (equation588PushoutLineOccurrenceBottomEdge occurrence) ↔
      ∃ lower : Equation588PushoutLineOccurrenceIndex sequence owner,
        Equation588PushoutLineOccurrenceIndexIsNonempty
            sequence owner lower ∧
          lower < equation588PushoutLineOccurrenceEquivIndex sequence owner
            occurrence := by
  constructor
  · rintro ⟨bond, role, boundaryEqual⟩
    cases role with
    | leftTop =>
        exact False.elim
          (equation588OccurrenceBottomEdge_ne_topEdge_of_nonempty occurrence
            (equation588GlobalCompressionBondRun bond).lower nonempty
            boundaryEqual.symm)
    | rightBottom =>
        let run := equation588GlobalCompressionBondRun bond
        have lineEqual : run.upper.1 = occurrence.1 :=
          equation588OccurrenceLine_eq_of_bottomEdge_eq
            run.upper occurrence boundaryEqual
        have ownerEqual : bond.1 = owner := by
          calc
            bond.1 = equation588PushoutLineMk sequence run.upper.1 :=
              run.upper.2.symm
            _ = equation588PushoutLineMk sequence occurrence.1 :=
              congrArg (equation588PushoutLineMk sequence) lineEqual
            _ = owner := occurrence.2
        subst owner
        have occurrenceEqual : occurrence = run.upper :=
          Subtype.ext lineEqual.symm
        refine ⟨bond.2.lower, bond.2.lower_nonempty, ?_⟩
        rw [occurrenceEqual]
        simpa [run, equation588GlobalCompressionBondRun] using
          bond.2.lower_lt_upper
  · rintro ⟨lower, lowerNonempty, lower_lt_upper⟩
    let upper := equation588PushoutLineOccurrenceEquivIndex
      sequence owner occurrence
    have upperNonempty :
        Equation588PushoutLineOccurrenceIndexIsNonempty
          sequence owner upper := by
      unfold Equation588PushoutLineOccurrenceIndexIsNonempty
      simpa [upper] using nonempty
    let gap := equation588MaximalEmptyGapFromNonemptyUpper
      (Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner)
      upper upperNonempty ⟨lower, lowerNonempty, lower_lt_upper⟩
    let bond : Equation588GlobalCompressionBond sequence := ⟨owner, gap⟩
    refine ⟨bond, .rightBottom, ?_⟩
    change equation588PushoutLineOccurrenceBottomEdge
        (equation588GlobalCompressionBondRun bond).upper =
      equation588PushoutLineOccurrenceBottomEdge occurrence
    apply congrArg equation588PushoutLineOccurrenceBottomEdge
    apply (equation588PushoutLineOccurrenceEquivIndex
      sequence owner).injective
    simp [bond, gap, upper, equation588GlobalCompressionBondRun]

/-! ## Nonemptiness transport into the surviving-edge predicate -/

/-- The literal bottom-edge construction depends only on the tagged source
line, not on the proof that the line has a chosen pushout owner. -/
theorem equation588OccurrenceBottomEdge_eq_of_line_eq
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    {firstOwner secondOwner : Equation588PushoutLine sequence}
    (first : Equation588PushoutLineOccurrence sequence firstOwner)
    (second : Equation588PushoutLineOccurrence sequence secondOwner)
    (lineEqual : first.1 = second.1) :
    equation588PushoutLineOccurrenceBottomEdge first =
      equation588PushoutLineOccurrenceBottomEdge second := by
  rcases first with ⟨firstLine, firstProof⟩
  rcases second with ⟨secondLine, secondProof⟩
  change firstLine = secondLine at lineEqual
  subst secondLine
  rfl

/-- The tagged-occurrence projection of a literal top edge is nonempty when
the source occurrence is nonempty. -/
theorem equation588TaggedOccurrence_top_nonempty
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    {owner : Equation588PushoutLine sequence}
    (occurrence : Equation588PushoutLineOccurrence sequence owner)
    (nonempty : ¬ Equation588PushoutLineOccurrenceIsEmpty occurrence) :
    ¬ Equation588PushoutLineOccurrenceIsEmpty
      (equation588TaggedEdgeOccurrence sequence
        (equation588PushoutLineOccurrenceTopEdge occurrence)) := by
  unfold Equation588PushoutLineOccurrenceIsEmpty at nonempty ⊢
  rw [equation588OccurrenceBottomEdge_eq_of_line_eq _ occurrence
    (equation588TaggedEdgeOwner_occurrenceTopEdge occurrence)]
  exact nonempty

/-- The tagged-occurrence projection of a literal bottom edge is nonempty
when the source occurrence is nonempty. -/
theorem equation588TaggedOccurrence_bottom_nonempty
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    {owner : Equation588PushoutLine sequence}
    (occurrence : Equation588PushoutLineOccurrence sequence owner)
    (nonempty : ¬ Equation588PushoutLineOccurrenceIsEmpty occurrence) :
    ¬ Equation588PushoutLineOccurrenceIsEmpty
      (equation588TaggedEdgeOccurrence sequence
        (equation588PushoutLineOccurrenceBottomEdge occurrence)) := by
  unfold Equation588PushoutLineOccurrenceIsEmpty at nonempty ⊢
  rw [equation588OccurrenceBottomEdge_eq_of_line_eq _ occurrence
    (equation588TaggedEdgeOwner_occurrenceBottomEdge occurrence)]
  exact nonempty

/-! ## Exact endpoint survival and first/last consequences -/

/-- A nonempty occurrence's literal top edge survives exactly when no later
nonempty occurrence index exists on the same pushout line. -/
theorem equation588OccurrenceTopEdge_survives_iff_no_later_nonempty
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    {owner : Equation588PushoutLine sequence}
    (occurrence : Equation588PushoutLineOccurrence sequence owner)
    (nonempty : ¬ Equation588PushoutLineOccurrenceIsEmpty occurrence) :
    Equation588TaggedEdgeSurvives
        (equation588PushoutLineOccurrenceTopEdge occurrence) ↔
      ¬ ∃ upper : Equation588PushoutLineOccurrenceIndex sequence owner,
        Equation588PushoutLineOccurrenceIndexIsNonempty
            sequence owner upper ∧
          equation588PushoutLineOccurrenceEquivIndex sequence owner
              occurrence < upper := by
  constructor
  · intro survives existsLater
    exact survives.2
      ((equation588OccurrenceTopEdge_consumed_iff_exists_later_nonempty
        occurrence nonempty).mpr existsLater)
  · intro noLater
    exact ⟨equation588TaggedOccurrence_top_nonempty occurrence nonempty,
      fun consumed => noLater
        ((equation588OccurrenceTopEdge_consumed_iff_exists_later_nonempty
          occurrence nonempty).mp consumed)⟩

/-- A nonempty occurrence's literal bottom edge survives exactly when no
earlier nonempty occurrence index exists on the same pushout line. -/
theorem equation588OccurrenceBottomEdge_survives_iff_no_earlier_nonempty
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    {owner : Equation588PushoutLine sequence}
    (occurrence : Equation588PushoutLineOccurrence sequence owner)
    (nonempty : ¬ Equation588PushoutLineOccurrenceIsEmpty occurrence) :
    Equation588TaggedEdgeSurvives
        (equation588PushoutLineOccurrenceBottomEdge occurrence) ↔
      ¬ ∃ lower : Equation588PushoutLineOccurrenceIndex sequence owner,
        Equation588PushoutLineOccurrenceIndexIsNonempty
            sequence owner lower ∧
          lower < equation588PushoutLineOccurrenceEquivIndex sequence owner
            occurrence := by
  constructor
  · intro survives existsEarlier
    exact survives.2
      ((equation588OccurrenceBottomEdge_consumed_iff_exists_earlier_nonempty
        occurrence nonempty).mpr existsEarlier)
  · intro noEarlier
    exact ⟨equation588TaggedOccurrence_bottom_nonempty occurrence nonempty,
      fun consumed => noEarlier
        ((equation588OccurrenceBottomEdge_consumed_iff_exists_earlier_nonempty
          occurrence nonempty).mp consumed)⟩

/-- The top edge of every nonterminal nonempty occurrence is consumed by its
exact successor-gap compression bond. -/
theorem equation588NonterminalNonemptyOccurrence_topEdge_consumed
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    {owner : Equation588PushoutLine sequence}
    (occurrence : Equation588PushoutLineOccurrence sequence owner)
    (nonempty : ¬ Equation588PushoutLineOccurrenceIsEmpty occurrence)
    (existsLater :
      ∃ upper : Equation588PushoutLineOccurrenceIndex sequence owner,
        Equation588PushoutLineOccurrenceIndexIsNonempty
            sequence owner upper ∧
          equation588PushoutLineOccurrenceEquivIndex sequence owner
              occurrence < upper) :
    Equation588TaggedEdgeConsumed
      (equation588PushoutLineOccurrenceTopEdge occurrence) :=
  (equation588OccurrenceTopEdge_consumed_iff_exists_later_nonempty
    occurrence nonempty).mpr existsLater

/-- The bottom edge of every noninitial nonempty occurrence is consumed by
its exact predecessor-gap compression bond. -/
theorem equation588NoninitialNonemptyOccurrence_bottomEdge_consumed
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    {owner : Equation588PushoutLine sequence}
    (occurrence : Equation588PushoutLineOccurrence sequence owner)
    (nonempty : ¬ Equation588PushoutLineOccurrenceIsEmpty occurrence)
    (existsEarlier :
      ∃ lower : Equation588PushoutLineOccurrenceIndex sequence owner,
        Equation588PushoutLineOccurrenceIndexIsNonempty
            sequence owner lower ∧
          lower < equation588PushoutLineOccurrenceEquivIndex sequence owner
            occurrence) :
    Equation588TaggedEdgeConsumed
      (equation588PushoutLineOccurrenceBottomEdge occurrence) :=
  (equation588OccurrenceBottomEdge_consumed_iff_exists_earlier_nonempty
    occurrence nonempty).mpr existsEarlier

/-- The top edge of a last nonempty occurrence survives. -/
theorem equation588LastNonemptyOccurrence_topEdge_survives
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    {owner : Equation588PushoutLine sequence}
    (occurrence : Equation588PushoutLineOccurrence sequence owner)
    (nonempty : ¬ Equation588PushoutLineOccurrenceIsEmpty occurrence)
    (noLater :
      ¬ ∃ upper : Equation588PushoutLineOccurrenceIndex sequence owner,
        Equation588PushoutLineOccurrenceIndexIsNonempty
            sequence owner upper ∧
          equation588PushoutLineOccurrenceEquivIndex sequence owner
              occurrence < upper) :
    Equation588TaggedEdgeSurvives
      (equation588PushoutLineOccurrenceTopEdge occurrence) :=
  (equation588OccurrenceTopEdge_survives_iff_no_later_nonempty
    occurrence nonempty).mpr noLater

/-- The bottom edge of a first nonempty occurrence survives. -/
theorem equation588FirstNonemptyOccurrence_bottomEdge_survives
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    {owner : Equation588PushoutLine sequence}
    (occurrence : Equation588PushoutLineOccurrence sequence owner)
    (nonempty : ¬ Equation588PushoutLineOccurrenceIsEmpty occurrence)
    (noEarlier :
      ¬ ∃ lower : Equation588PushoutLineOccurrenceIndex sequence owner,
        Equation588PushoutLineOccurrenceIndexIsNonempty
            sequence owner lower ∧
          lower < equation588PushoutLineOccurrenceEquivIndex sequence owner
            occurrence) :
    Equation588TaggedEdgeSurvives
      (equation588PushoutLineOccurrenceBottomEdge occurrence) :=
  (equation588OccurrenceBottomEdge_survives_iff_no_earlier_nonempty
    occurrence nonempty).mpr noEarlier

end

end Section15StructuralEngine

/-! Compatibility API: original regular types and computational entry points
are retained; their proofs and implementation reuse the structural engine. -/

open Boltzmann.Molecule

theorem equation588FirstNonemptyOccurrence_bottomEdge_survives :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {owner :
      @Equation588PushoutLine parameters ell H
        sequence}
    (occurrence :
      @Equation588PushoutLineOccurrence parameters ell H
        sequence owner),
    ¬@Equation588PushoutLineOccurrenceIsEmpty parameters ell H
          sequence owner occurrence →
      (¬Exists.{1}
            fun
              (lower :
                @Equation588PushoutLineOccurrenceIndex parameters ell H
                  sequence owner) =>
            @Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
                sequence owner lower ∧
              LT.lt.{0} lower
                (DFunLike.coe.{1, 1, 1}
                  (@equation588PushoutLineOccurrenceEquivIndex parameters ell H
                    sequence owner)
                  occurrence)) →
        @Equation588TaggedEdgeSurvives parameters ell H
          sequence
          (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
            sequence owner occurrence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588FirstNonemptyOccurrence_bottomEdge_survives parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588LastNonemptyOccurrence_topEdge_survives :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {owner :
      @Equation588PushoutLine parameters ell H
        sequence}
    (occurrence :
      @Equation588PushoutLineOccurrence parameters ell H
        sequence owner),
    ¬@Equation588PushoutLineOccurrenceIsEmpty parameters ell H
          sequence owner occurrence →
      (¬Exists.{1}
            fun
              (upper :
                @Equation588PushoutLineOccurrenceIndex parameters ell H
                  sequence owner) =>
            @Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
                sequence owner upper ∧
              LT.lt.{0}
                (DFunLike.coe.{1, 1, 1}
                  (@equation588PushoutLineOccurrenceEquivIndex parameters ell H
                    sequence owner)
                  occurrence)
                upper) →
        @Equation588TaggedEdgeSurvives parameters ell H
          sequence
          (@equation588PushoutLineOccurrenceTopEdge parameters ell H
            sequence owner occurrence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588LastNonemptyOccurrence_topEdge_survives parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588NoninitialNonemptyOccurrence_bottomEdge_consumed :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {owner :
      @Equation588PushoutLine parameters ell H
        sequence}
    (occurrence :
      @Equation588PushoutLineOccurrence parameters ell H
        sequence owner),
    ¬@Equation588PushoutLineOccurrenceIsEmpty parameters ell H
          sequence owner occurrence →
      (Exists.{1}
          fun
            (lower :
              @Equation588PushoutLineOccurrenceIndex parameters ell H
                sequence owner) =>
          @Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
              sequence owner lower ∧
            LT.lt.{0} lower
              (DFunLike.coe.{1, 1, 1}
                (@equation588PushoutLineOccurrenceEquivIndex parameters ell H
                  sequence owner)
                occurrence)) →
        @Equation588TaggedEdgeConsumed parameters ell H
          sequence
          (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
            sequence owner occurrence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588NoninitialNonemptyOccurrence_bottomEdge_consumed parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588NonterminalNonemptyOccurrence_topEdge_consumed :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {owner :
      @Equation588PushoutLine parameters ell H
        sequence}
    (occurrence :
      @Equation588PushoutLineOccurrence parameters ell H
        sequence owner),
    ¬@Equation588PushoutLineOccurrenceIsEmpty parameters ell H
          sequence owner occurrence →
      (Exists.{1}
          fun
            (upper :
              @Equation588PushoutLineOccurrenceIndex parameters ell H
                sequence owner) =>
          @Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
              sequence owner upper ∧
            LT.lt.{0}
              (DFunLike.coe.{1, 1, 1}
                (@equation588PushoutLineOccurrenceEquivIndex parameters ell H
                  sequence owner)
                occurrence)
              upper) →
        @Equation588TaggedEdgeConsumed parameters ell H
          sequence
          (@equation588PushoutLineOccurrenceTopEdge parameters ell H
            sequence owner occurrence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588NonterminalNonemptyOccurrence_topEdge_consumed parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OccurrenceBottomEdge_consumed_iff_exists_earlier_nonempty :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {owner :
      @Equation588PushoutLine parameters ell H
        sequence}
    (occurrence :
      @Equation588PushoutLineOccurrence parameters ell H
        sequence owner),
    ¬@Equation588PushoutLineOccurrenceIsEmpty parameters ell H
          sequence owner occurrence →
      (@Equation588TaggedEdgeConsumed parameters ell H
          sequence
          (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
            sequence owner occurrence) ↔
        Exists.{1}
          fun
            (lower :
              @Equation588PushoutLineOccurrenceIndex parameters ell H
                sequence owner) =>
          @Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
              sequence owner lower ∧
            LT.lt.{0} lower
              (DFunLike.coe.{1, 1, 1}
                (@equation588PushoutLineOccurrenceEquivIndex parameters ell H
                  sequence owner)
                occurrence)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588OccurrenceBottomEdge_consumed_iff_exists_earlier_nonempty parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OccurrenceBottomEdge_eq_of_line_eq :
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
        (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
          sequence firstOwner first)
        (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
          sequence secondOwner second) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588OccurrenceBottomEdge_eq_of_line_eq parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OccurrenceBottomEdge_ne_topEdge_of_nonempty :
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
    ¬@Equation588PushoutLineOccurrenceIsEmpty parameters ell H
          sequence firstOwner first →
      Ne.{1}
        (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
          sequence firstOwner first)
        (@equation588PushoutLineOccurrenceTopEdge parameters ell H
          sequence secondOwner second) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588OccurrenceBottomEdge_ne_topEdge_of_nonempty parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OccurrenceBottomEdge_survives_iff_no_earlier_nonempty :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {owner :
      @Equation588PushoutLine parameters ell H
        sequence}
    (occurrence :
      @Equation588PushoutLineOccurrence parameters ell H
        sequence owner),
    ¬@Equation588PushoutLineOccurrenceIsEmpty parameters ell H
          sequence owner occurrence →
      (@Equation588TaggedEdgeSurvives parameters ell H
          sequence
          (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
            sequence owner occurrence) ↔
        ¬Exists.{1}
            fun
              (lower :
                @Equation588PushoutLineOccurrenceIndex parameters ell H
                  sequence owner) =>
            @Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
                sequence owner lower ∧
              LT.lt.{0} lower
                (DFunLike.coe.{1, 1, 1}
                  (@equation588PushoutLineOccurrenceEquivIndex parameters ell H
                    sequence owner)
                  occurrence)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588OccurrenceBottomEdge_survives_iff_no_earlier_nonempty parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OccurrenceLine_eq_of_bottomEdge_eq :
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
    Eq.{1}
        (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
          sequence firstOwner first)
        (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
          sequence secondOwner second) →
      Eq.{1} (Subtype.val.{1} first) (Subtype.val.{1} second) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588OccurrenceLine_eq_of_bottomEdge_eq parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OccurrenceLine_eq_of_topEdge_eq :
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
    Eq.{1}
        (@equation588PushoutLineOccurrenceTopEdge parameters ell H
          sequence firstOwner first)
        (@equation588PushoutLineOccurrenceTopEdge parameters ell H
          sequence secondOwner second) →
      Eq.{1} (Subtype.val.{1} first) (Subtype.val.{1} second) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588OccurrenceLine_eq_of_topEdge_eq parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OccurrenceTopEdge_consumed_iff_exists_later_nonempty :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {owner :
      @Equation588PushoutLine parameters ell H
        sequence}
    (occurrence :
      @Equation588PushoutLineOccurrence parameters ell H
        sequence owner),
    ¬@Equation588PushoutLineOccurrenceIsEmpty parameters ell H
          sequence owner occurrence →
      (@Equation588TaggedEdgeConsumed parameters ell H
          sequence
          (@equation588PushoutLineOccurrenceTopEdge parameters ell H
            sequence owner occurrence) ↔
        Exists.{1}
          fun
            (upper :
              @Equation588PushoutLineOccurrenceIndex parameters ell H
                sequence owner) =>
          @Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
              sequence owner upper ∧
            LT.lt.{0}
              (DFunLike.coe.{1, 1, 1}
                (@equation588PushoutLineOccurrenceEquivIndex parameters ell H
                  sequence owner)
                occurrence)
              upper) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588OccurrenceTopEdge_consumed_iff_exists_later_nonempty parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OccurrenceTopEdge_ne_bottomEdge_of_nonempty :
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
    ¬@Equation588PushoutLineOccurrenceIsEmpty parameters ell H
          sequence firstOwner first →
      Ne.{1}
        (@equation588PushoutLineOccurrenceTopEdge parameters ell H
          sequence firstOwner first)
        (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
          sequence secondOwner second) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588OccurrenceTopEdge_ne_bottomEdge_of_nonempty parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OccurrenceTopEdge_survives_iff_no_later_nonempty :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {owner :
      @Equation588PushoutLine parameters ell H
        sequence}
    (occurrence :
      @Equation588PushoutLineOccurrence parameters ell H
        sequence owner),
    ¬@Equation588PushoutLineOccurrenceIsEmpty parameters ell H
          sequence owner occurrence →
      (@Equation588TaggedEdgeSurvives parameters ell H
          sequence
          (@equation588PushoutLineOccurrenceTopEdge parameters ell H
            sequence owner occurrence) ↔
        ¬Exists.{1}
            fun
              (upper :
                @Equation588PushoutLineOccurrenceIndex parameters ell H
                  sequence owner) =>
            @Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
                sequence owner upper ∧
              LT.lt.{0}
                (DFunLike.coe.{1, 1, 1}
                  (@equation588PushoutLineOccurrenceEquivIndex parameters ell H
                    sequence owner)
                  occurrence)
                upper) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588OccurrenceTopEdge_survives_iff_no_later_nonempty parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588TaggedOccurrence_bottom_nonempty :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {owner :
      @Equation588PushoutLine parameters ell H
        sequence}
    (occurrence :
      @Equation588PushoutLineOccurrence parameters ell H
        sequence owner),
    ¬@Equation588PushoutLineOccurrenceIsEmpty parameters ell H
          sequence owner occurrence →
      ¬@Equation588PushoutLineOccurrenceIsEmpty parameters ell H
          sequence
          (@equation588PushoutLineMk parameters ell H
            sequence
            (@equation588TaggedEdgeOwner parameters ell H
              sequence
              (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
                sequence owner
                occurrence)))
          (@equation588TaggedEdgeOccurrence parameters ell H
            sequence
            (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
              sequence owner occurrence)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588TaggedOccurrence_bottom_nonempty parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588TaggedOccurrence_top_nonempty :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {owner :
      @Equation588PushoutLine parameters ell H
        sequence}
    (occurrence :
      @Equation588PushoutLineOccurrence parameters ell H
        sequence owner),
    ¬@Equation588PushoutLineOccurrenceIsEmpty parameters ell H
          sequence owner occurrence →
      ¬@Equation588PushoutLineOccurrenceIsEmpty parameters ell H
          sequence
          (@equation588PushoutLineMk parameters ell H
            sequence
            (@equation588TaggedEdgeOwner parameters ell H
              sequence
              (@equation588PushoutLineOccurrenceTopEdge parameters ell H
                sequence owner
                occurrence)))
          (@equation588TaggedEdgeOccurrence parameters ell H
            sequence
            (@equation588PushoutLineOccurrenceTopEdge parameters ell H
              sequence owner occurrence)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588TaggedOccurrence_top_nonempty parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

end Boltzmann.HardSphere
