module

public import Boltzmann.HardSphere.Equation588OrderedAdjacentCompressionBond

/-!
# Ordered adjacent nonempty occurrences as compression bonds

This module packages an exact representation bridge for the ordered nonempty
occurrence indices of one pushout line.  Its local carrier records a dependent
owner-index pair together with explicit lists before and after the two adjacent
entries.  The lower entry determines the pair: maximal-empty-gap uniqueness
determines the upper entry.  Conversely, every nonterminal nonempty index has a
successor in the ordered list, obtained by splitting that list at the index.

These two pointwise constructions give a per-owner equivalence.  A dependent
Sigma equivalence then preserves each owner while identifying the global
adjacent-pair carrier with `Equation588GlobalCompressionBond` through the
existing nonterminal-index bridge.  No cardinality argument replaces these
explicit occurrence-index and list decompositions.

The scope is only this global carrier equivalence.  It does not prove edge-fiber
traversal coverage, mapped source traversal, a traversal splice,
`LinePathWellFormed`, or any assertion about layers, links, molecules,
representatives, or equation (5.88).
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

/-- Two consecutive entries in one owner's ordered list of nonempty occurrence
indices, retaining an explicit decomposition into the entries before and after
the pair. -/
abbrev Equation588OrderedAdjacentNonemptyOccurrenceIndexPair :=
  {pair :
      Equation588PushoutLineOccurrenceIndex sequence owner ×
        Equation588PushoutLineOccurrenceIndex sequence owner //
    ∃ before after :
        List (Equation588PushoutLineOccurrenceIndex sequence owner),
      equation588OrderedNonemptyOccurrenceIndices sequence owner =
        before ++ pair.1 :: pair.2 :: after}

/-- An explicitly adjacent pair consists of two nonempty indices in strict
order, with no nonempty occurrence index strictly between them. -/
theorem equation588OrderedAdjacentNonemptyOccurrenceIndexPair_spec
    (pair : Equation588OrderedAdjacentNonemptyOccurrenceIndexPair
      sequence owner) :
    Equation588PushoutLineOccurrenceIndexIsNonempty
        sequence owner pair.1.1 ∧
      Equation588PushoutLineOccurrenceIndexIsNonempty
        sequence owner pair.1.2 ∧
      pair.1.1 < pair.1.2 ∧
      ∀ middle : Equation588PushoutLineOccurrenceIndex sequence owner,
        pair.1.1 < middle → middle < pair.1.2 →
          ¬ Equation588PushoutLineOccurrenceIndexIsNonempty
            sequence owner middle := by
  rcases pair.2 with ⟨before, after, adjacent⟩
  exact equation588OrderedNonemptyOccurrenceIndices_adjacent_spec
    sequence owner before after pair.1.1 pair.1.2 adjacent

/-- The lower index of an adjacent nonempty pair, equipped with its nonterminal
witness supplied by the upper index. -/
def equation588OrderedAdjacentPairToNonterminalIndex
    (pair : Equation588OrderedAdjacentNonemptyOccurrenceIndexPair
      sequence owner) :
    Equation588PushoutLineNonterminalNonemptyIndex sequence owner :=
  ⟨pair.1.1,
    (equation588OrderedAdjacentNonemptyOccurrenceIndexPair_spec
      sequence owner pair).1,
    ⟨pair.1.2,
      (equation588OrderedAdjacentNonemptyOccurrenceIndexPair_spec
        sequence owner pair).2.1,
      (equation588OrderedAdjacentNonemptyOccurrenceIndexPair_spec
        sequence owner pair).2.2.1⟩⟩

/-- The nonterminal index extracted from an adjacent pair has exactly the
pair's lower occurrence index as its value. -/
@[simp] theorem equation588OrderedAdjacentPairToNonterminalIndex_value
    (pair : Equation588OrderedAdjacentNonemptyOccurrenceIndexPair
      sequence owner) :
    (equation588OrderedAdjacentPairToNonterminalIndex
      sequence owner pair).1 = pair.1.1 :=
  rfl

/-- Two adjacent pairs with the same lower index are equal.  Equality of the
upper indices follows from uniqueness of the maximal empty gap with that
lower endpoint. -/
theorem equation588OrderedAdjacentNonemptyOccurrenceIndexPair_eq_of_lower_eq
    (first second : Equation588OrderedAdjacentNonemptyOccurrenceIndexPair
      sequence owner)
    (lowerEq : first.1.1 = second.1.1) :
    first = second := by
  rcases first.2 with ⟨firstBefore, firstAfter, firstAdjacent⟩
  rcases second.2 with ⟨secondBefore, secondAfter, secondAdjacent⟩
  have gapEq :
      equation588OrderedAdjacentNonemptyOccurrenceGap
          sequence owner firstBefore firstAfter first.1.1 first.1.2
            firstAdjacent =
        equation588OrderedAdjacentNonemptyOccurrenceGap
          sequence owner secondBefore secondAfter second.1.1 second.1.2
            secondAdjacent := by
    apply equation588MaximalEmptyGap_unique_of_lower_eq
      (Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner)
    simpa using lowerEq
  have upperEq : first.1.2 = second.1.2 := by
    have endpoints := congrArg
      (fun gap : Equation588MaximalEmptyGapIndex sequence owner => gap.upper)
      gapEq
    simpa using endpoints
  apply Subtype.ext
  exact Prod.ext lowerEq upperEq

/-- Extraction of the lower nonterminal index from an adjacent pair is
injective. -/
theorem equation588OrderedAdjacentPairToNonterminalIndex_injective :
    Function.Injective
      (equation588OrderedAdjacentPairToNonterminalIndex sequence owner) := by
  intro first second equal
  apply equation588OrderedAdjacentNonemptyOccurrenceIndexPair_eq_of_lower_eq
    sequence owner
  have values := congrArg Subtype.val equal
  simpa using values

/-- Every nonterminal nonempty index is the lower entry of an adjacent pair.
The proof splits the ordered list at the lower index and extracts the head of
the nonempty remainder forced by the later nonempty witness. -/
theorem equation588OrderedAdjacentPairToNonterminalIndex_surjective :
    Function.Surjective
      (equation588OrderedAdjacentPairToNonterminalIndex sequence owner) := by
  intro nonterminal
  have lowerMember : nonterminal.1 ∈
      equation588OrderedNonemptyOccurrenceIndices sequence owner :=
    (equation588OrderedNonemptyOccurrenceIndices_mem_iff
      sequence owner nonterminal.1).mpr nonterminal.2.1
  rcases List.mem_iff_append.mp lowerMember with
    ⟨before, remaining, decomposition⟩
  rcases nonterminal.2.2 with
    ⟨later, laterNonempty, lower_lt_later⟩
  have laterMember : later ∈
      equation588OrderedNonemptyOccurrenceIndices sequence owner :=
    (equation588OrderedNonemptyOccurrenceIndices_mem_iff
      sequence owner later).mpr laterNonempty
  have strictOrdered :=
    equation588OrderedNonemptyOccurrenceIndices_pairwise_lt sequence owner
  rw [decomposition] at strictOrdered
  have split := List.pairwise_append.mp strictOrdered
  have beforeBeforeTail :
      ∀ first ∈ before, ∀ second ∈ nonterminal.1 :: remaining,
        first < second :=
    split.2.2
  have laterRemaining : later ∈ remaining := by
    rw [decomposition] at laterMember
    simp only [List.mem_append, List.mem_cons] at laterMember
    rcases laterMember with laterBefore | (laterEqLower | laterRemaining)
    · have later_lt_lower :=
        beforeBeforeTail later laterBefore nonterminal.1 (by simp)
      exact False.elim (lt_asymm lower_lt_later later_lt_lower)
    · subst later
      exact False.elim ((lt_irrefl nonterminal.1) lower_lt_later)
    · exact laterRemaining
  cases remaining with
  | nil => simp at laterRemaining
  | cons upper after =>
      let pair : Equation588OrderedAdjacentNonemptyOccurrenceIndexPair
          sequence owner :=
        ⟨(nonterminal.1, upper), ⟨before, after, decomposition⟩⟩
      refine ⟨pair, ?_⟩
      apply Subtype.ext
      rfl

/-- The exact per-owner equivalence between adjacent ordered nonempty pairs and
nonterminal nonempty occurrence indices. -/
def equation588OrderedAdjacentNonemptyOccurrenceIndexPairEquivNonterminal :
    Equation588OrderedAdjacentNonemptyOccurrenceIndexPair sequence owner ≃
      Equation588PushoutLineNonterminalNonemptyIndex sequence owner :=
  Equiv.ofBijective
    (equation588OrderedAdjacentPairToNonterminalIndex sequence owner)
    ⟨equation588OrderedAdjacentPairToNonterminalIndex_injective sequence owner,
      equation588OrderedAdjacentPairToNonterminalIndex_surjective sequence owner⟩

/-- The global dependent carrier of an owner together with two consecutive
entries in that owner's ordered nonempty occurrence-index list. -/
abbrev Equation588GlobalOrderedAdjacentNonemptyOccurrenceIndexPair :=
  Σ owner : Equation588PushoutLine sequence,
    Equation588OrderedAdjacentNonemptyOccurrenceIndexPair sequence owner

/-- The explicit owner-preserving equivalence from global ordered adjacent
nonempty occurrence pairs to global compression bonds. -/
def equation588GlobalOrderedAdjacentPairEquivCompressionBond :
    Equation588GlobalOrderedAdjacentNonemptyOccurrenceIndexPair sequence ≃
      Equation588GlobalCompressionBond sequence :=
  (Equiv.sigmaCongrRight fun owner =>
    equation588OrderedAdjacentNonemptyOccurrenceIndexPairEquivNonterminal
      sequence owner).trans
    (equation588GlobalNonterminalNonemptyIndexEquivCompressionBond sequence)

end

end Section15StructuralEngine

/-! Compatibility API: original regular types and computational entry points
are retained; their proofs and implementation reuse the structural engine. -/

open Boltzmann.Molecule

noncomputable abbrev Equation588GlobalOrderedAdjacentNonemptyOccurrenceIndexPair :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.Equation588GlobalOrderedAdjacentNonemptyOccurrenceIndexPair parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588GlobalOrderedAdjacentPairEquivCompressionBond :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          Equiv.{1, 1}
            (@Equation588GlobalOrderedAdjacentNonemptyOccurrenceIndexPair parameters ell H
              sequence)
            (@Equation588GlobalCompressionBond parameters ell H
              sequence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588GlobalOrderedAdjacentPairEquivCompressionBond parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588OrderedAdjacentNonemptyOccurrenceIndexPair :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          @Equation588PushoutLine parameters ell H
              sequence →
            Type :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.Equation588OrderedAdjacentNonemptyOccurrenceIndexPair parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OrderedAdjacentNonemptyOccurrenceIndexPair_eq_of_lower_eq :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (first second :
      @Equation588OrderedAdjacentNonemptyOccurrenceIndexPair parameters ell H
        sequence owner),
    Eq.{1} (Prod.fst.{0, 0} (Subtype.val.{1} first)) (Prod.fst.{0, 0} (Subtype.val.{1} second)) → Eq.{1} first second :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedAdjacentNonemptyOccurrenceIndexPair_eq_of_lower_eq parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OrderedAdjacentNonemptyOccurrenceIndexPair_spec :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (pair :
      @Equation588OrderedAdjacentNonemptyOccurrenceIndexPair parameters ell H
        sequence owner),
    @Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
        sequence owner
        (Prod.fst.{0, 0} (Subtype.val.{1} pair)) ∧
      @Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
          sequence owner
          (Prod.snd.{0, 0} (Subtype.val.{1} pair)) ∧
        LT.lt.{0} (Prod.fst.{0, 0} (Subtype.val.{1} pair)) (Prod.snd.{0, 0} (Subtype.val.{1} pair)) ∧
          ∀
            (middle :
              @Equation588PushoutLineOccurrenceIndex parameters ell H
                sequence owner),
            LT.lt.{0} (Prod.fst.{0, 0} (Subtype.val.{1} pair)) middle →
              LT.lt.{0} middle (Prod.snd.{0, 0} (Subtype.val.{1} pair)) →
                ¬@Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
                    sequence owner middle :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedAdjacentNonemptyOccurrenceIndexPair_spec parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588OrderedAdjacentNonemptyOccurrenceIndexPairEquivNonterminal :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          (owner :
              @Equation588PushoutLine parameters ell H
                sequence) →
            Equiv.{1, 1}
              (@Equation588OrderedAdjacentNonemptyOccurrenceIndexPair parameters ell H
                sequence owner)
              (@Equation588PushoutLineNonterminalNonemptyIndex parameters ell H
                sequence owner) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedAdjacentNonemptyOccurrenceIndexPairEquivNonterminal parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588OrderedAdjacentPairToNonterminalIndex :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          (owner :
              @Equation588PushoutLine parameters ell H
                sequence) →
            @Equation588OrderedAdjacentNonemptyOccurrenceIndexPair parameters ell H
                sequence owner →
              @Equation588PushoutLineNonterminalNonemptyIndex parameters ell H
                sequence owner :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedAdjacentPairToNonterminalIndex parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OrderedAdjacentPairToNonterminalIndex_injective :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence),
    Function.Injective.{1, 1}
      (@equation588OrderedAdjacentPairToNonterminalIndex parameters ell H
        sequence owner) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedAdjacentPairToNonterminalIndex_injective parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OrderedAdjacentPairToNonterminalIndex_surjective :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence),
    Function.Surjective.{1, 1}
      (@equation588OrderedAdjacentPairToNonterminalIndex parameters ell H
        sequence owner) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedAdjacentPairToNonterminalIndex_surjective parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588OrderedAdjacentPairToNonterminalIndex_value :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (pair :
      @Equation588OrderedAdjacentNonemptyOccurrenceIndexPair parameters ell H
        sequence owner),
    Eq.{1}
      (Subtype.val.{1}
        (@equation588OrderedAdjacentPairToNonterminalIndex parameters ell H
          sequence owner pair))
      (Prod.fst.{0, 0} (Subtype.val.{1} pair)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedAdjacentPairToNonterminalIndex_value parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

end Boltzmann.HardSphere
