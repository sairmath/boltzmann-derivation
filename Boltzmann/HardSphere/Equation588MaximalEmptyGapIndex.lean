module

public import Boltzmann.HardSphere.Equation588GlobalEmptyRunPartition

/-!
# Exact maximal-gap index API for equation (5.88)

This file specializes the global finite-order empty-run partition to the
occupied piece indices of one exact pushout line.  It keeps the literal
occurrence/index equivalence explicit and packages all consecutive nonempty
endpoint pairs, including adjacent pairs whose strict interior is empty.

The nonterminal-nonempty index carrier is explicitly equivalent to the
complete maximal-gap carrier.  Thus maximal gaps are not enumerated as the
image of empty occurrences: a direct nonempty/nonempty adjacency still gives
one gap.  The pure all-empty branch remains the separate singleton-end branch
from `Equation588EmptyRunCompressionBoundary`; nothing here is an edge form,
a bond, or a `RawIncidence`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
namespace Section15StructuralEngine

open Boltzmann.Molecule

noncomputable section

/-! ## Finite nonempty occurrence-index branch -/

/-- The exact finite set of occupied indices whose literal source occurrence
is not the one-edge empty surrogate. -/
def equation588PushoutLineNonemptyOccurrenceIndices
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (owner : Equation588PushoutLine sequence) :
    Finset (Equation588PushoutLineOccurrenceIndex sequence owner) :=
  Finset.univ.filter
    (Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner)

@[simp] theorem equation588PushoutLineNonemptyOccurrenceIndices_mem_iff
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (owner : Equation588PushoutLine sequence)
    (index : Equation588PushoutLineOccurrenceIndex sequence owner) :
    index ∈ equation588PushoutLineNonemptyOccurrenceIndices sequence owner ↔
      Equation588PushoutLineOccurrenceIndexIsNonempty
        sequence owner index := by
  simp [equation588PushoutLineNonemptyOccurrenceIndices]

/-- Mixed branch for one pushout line: at least one occupied index is
literally nonempty. -/
def Equation588PushoutLineHasNonemptyOccurrence
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (owner : Equation588PushoutLine sequence) : Prop :=
  (equation588PushoutLineNonemptyOccurrenceIndices sequence owner).Nonempty

theorem equation588PushoutLineHasNonemptyOccurrence_iff_exists_index
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (owner : Equation588PushoutLine sequence) :
    Equation588PushoutLineHasNonemptyOccurrence sequence owner ↔
      ∃ index : Equation588PushoutLineOccurrenceIndex sequence owner,
        Equation588PushoutLineOccurrenceIndexIsNonempty
          sequence owner index := by
  constructor
  · rintro ⟨index, member⟩
    exact ⟨index,
      (equation588PushoutLineNonemptyOccurrenceIndices_mem_iff
        sequence owner index).mp member⟩
  · rintro ⟨index, nonempty⟩
    exact ⟨index,
      (equation588PushoutLineNonemptyOccurrenceIndices_mem_iff
        sequence owner index).mpr nonempty⟩

/-- The mixed index branch is exactly the existence of one nonempty literal
source occurrence, transported through the established equivalence. -/
theorem equation588PushoutLineHasNonemptyOccurrence_iff_exists_occurrence
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (owner : Equation588PushoutLine sequence) :
    Equation588PushoutLineHasNonemptyOccurrence sequence owner ↔
      ∃ occurrence : Equation588PushoutLineOccurrence sequence owner,
        ¬ Equation588PushoutLineOccurrenceIsEmpty occurrence := by
  rw [equation588PushoutLineHasNonemptyOccurrence_iff_exists_index]
  constructor
  · rintro ⟨index, nonempty⟩
    exact ⟨(equation588PushoutLineOccurrenceEquivIndex
      sequence owner).symm index, nonempty⟩
  · rintro ⟨occurrence, nonempty⟩
    refine ⟨equation588PushoutLineOccurrenceEquivIndex
      sequence owner occurrence, ?_⟩
    unfold Equation588PushoutLineOccurrenceIndexIsNonempty
    simpa using nonempty

/-- The mixed and pure all-empty branches are exact complements. -/
theorem equation588PushoutLineHasNonemptyOccurrence_iff_not_allEmpty
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (owner : Equation588PushoutLine sequence) :
    Equation588PushoutLineHasNonemptyOccurrence sequence owner ↔
      ¬ Equation588PushoutLineAllOccurrencesEmpty sequence owner := by
  classical
  rw [equation588PushoutLineHasNonemptyOccurrence_iff_exists_occurrence]
  constructor
  · rintro ⟨occurrence, nonempty⟩ allEmpty
    exact nonempty (allEmpty occurrence)
  · intro notAllEmpty
    by_contra noNonempty
    apply notAllEmpty
    intro occurrence
    by_contra occurrenceNonempty
    exact noNonempty ⟨occurrence, occurrenceNonempty⟩

/-! ## Exact maximal-gap representation -/

/-- All consecutive nonempty occurrence-index pairs for one pushout line.
The generic carrier already includes the exact empty-interior certificate. -/
abbrev Equation588MaximalEmptyGapIndex
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (owner : Equation588PushoutLine sequence) :=
  Equation588MaximalEmptyGap
    (Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner)

/-- An empty occupied index with nonempty occupied indices on both sides lies
in the strict interior of one unique maximal gap. -/
theorem equation588PushoutLineOccurrenceIndex_existsUnique_gap_of_between_nonempty
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (owner : Equation588PushoutLine sequence)
    (index : Equation588PushoutLineOccurrenceIndex sequence owner)
    (indexEmpty :
      ¬ Equation588PushoutLineOccurrenceIndexIsNonempty
        sequence owner index)
    (existsLower :
      ∃ lower : Equation588PushoutLineOccurrenceIndex sequence owner,
        Equation588PushoutLineOccurrenceIndexIsNonempty
            sequence owner lower ∧
          lower < index)
    (existsUpper :
      ∃ upper : Equation588PushoutLineOccurrenceIndex sequence owner,
        Equation588PushoutLineOccurrenceIndexIsNonempty
            sequence owner upper ∧
          index < upper) :
    ∃! gap : Equation588MaximalEmptyGapIndex sequence owner,
      gap.lower < index ∧ index < gap.upper := by
  let nonemptyAt :=
    Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner
  let gap := equation588MaximalEmptyGapAround
    nonemptyAt index indexEmpty existsLower existsUpper
  have gapContains : gap.lower < index ∧ index < gap.upper := by
    exact ⟨
      (equation588NearestNonemptyPredecessor_spec
        nonemptyAt index existsLower).2.1,
      (equation588NearestNonemptySuccessor_spec
        nonemptyAt index existsUpper).2.1⟩
  refine ⟨gap, gapContains, ?_⟩
  intro candidate candidateContains
  have endpoints := equation588MaximalEmptyGap_endpoints_unique_around
    nonemptyAt index candidate gap candidateContains gapContains
  exact equation588MaximalEmptyGap_ext nonemptyAt candidate gap
    endpoints.1 endpoints.2

/-- Concrete prefix branch for one empty occurrence index. -/
abbrev Equation588PushoutLineOccurrenceIndexEmptyPrefix
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (owner : Equation588PushoutLine sequence)
    (index : Equation588PushoutLineOccurrenceIndex sequence owner) :=
  Equation588EmptyPrefix
    (Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner) index

/-- Concrete suffix branch for one empty occurrence index. -/
abbrev Equation588PushoutLineOccurrenceIndexEmptySuffix
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (owner : Equation588PushoutLine sequence)
    (index : Equation588PushoutLineOccurrenceIndex sequence owner) :=
  Equation588EmptySuffix
    (Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner) index

/-- Prefix and suffix absorption cannot overlap.  This is stronger than the
mixed-branch statement because either witness already supplies a nonempty
endpoint. -/
theorem equation588PushoutLineOccurrenceIndex_prefix_suffix_disjoint
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (owner : Equation588PushoutLine sequence)
    (index : Equation588PushoutLineOccurrenceIndex sequence owner) :
    ¬ (Nonempty
        (Equation588PushoutLineOccurrenceIndexEmptyPrefix
          sequence owner index) ∧
      Nonempty
        (Equation588PushoutLineOccurrenceIndexEmptySuffix
          sequence owner index)) := by
  rintro ⟨⟨prefixData⟩, ⟨suffixData⟩⟩
  exact prefixData.no_nonempty_before suffixData.lower
    (suffixData.lower_lt_x.trans prefixData.x_lt_upper)
    suffixData.lower_nonempty

/-- Every adjacent cut crossed by an index gap retains a literal source
interface occurrence with the same pushout owner. -/
theorem Equation588MaximalEmptyGapIndex.exists_interface_at_cut
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    {owner : Equation588PushoutLine sequence}
    (gap : Equation588MaximalEmptyGapIndex sequence owner)
    (interface : Equation588AdjacentInterfaceIndex ell)
    (lowerBefore : gap.lower.1.1 ≤ interface.1.1)
    (upperAfter :
      (equation588AdjacentInterfaceNext interface).1 ≤ gap.upper.1.1) :
    ∃ occurrence : Equation588PushoutLineInterfaceOccurrence sequence owner,
      occurrence.1.1 = interface := by
  let run := equation588MaximalEmptyGapToCompression sequence owner gap
  apply equation588MaximalEmptyRunCompression_exists_interface_at_cut
    run interface
  · change
      ((equation588PushoutLineOccurrenceEquivIndex sequence owner).symm
        gap.lower).1.1.1 ≤ interface.1.1
    rw [equation588PushoutLineOccurrenceEquivIndex_symm_piece]
    exact lowerBefore
  · change (equation588AdjacentInterfaceNext interface).1 ≤
      ((equation588PushoutLineOccurrenceEquivIndex sequence owner).symm
        gap.upper).1.1.1
    rw [equation588PushoutLineOccurrenceEquivIndex_symm_piece]
    exact upperAfter

/-! ## Adjacent-safe global gap enumeration -/

/-- Nonterminal nonempty occurrence indices.  Each one has at least one later
nonempty occurrence, but no empty occurrence between them is required. -/
abbrev Equation588PushoutLineNonterminalNonemptyIndex
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (owner : Equation588PushoutLine sequence) :=
  {lower : Equation588PushoutLineOccurrenceIndex sequence owner //
    Equation588PushoutLineOccurrenceIndexIsNonempty
        sequence owner lower ∧
      ∃ upper : Equation588PushoutLineOccurrenceIndex sequence owner,
        Equation588PushoutLineOccurrenceIndexIsNonempty
            sequence owner upper ∧
          lower < upper}

/-- The maximal gap beginning at a nonterminal nonempty occurrence index.
Its upper endpoint is the nearest later nonempty index. -/
def equation588MaximalEmptyGapIndexOfNonterminal
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    {owner : Equation588PushoutLine sequence}
    (lower :
      Equation588PushoutLineNonterminalNonemptyIndex sequence owner) :
    Equation588MaximalEmptyGapIndex sequence owner :=
  equation588MaximalEmptyGapFromNonemptyLower
    (Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner)
    lower.1 lower.2.1 lower.2.2

@[simp] theorem equation588MaximalEmptyGapIndexOfNonterminal_lower
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    {owner : Equation588PushoutLine sequence}
    (lower :
      Equation588PushoutLineNonterminalNonemptyIndex sequence owner) :
    (equation588MaximalEmptyGapIndexOfNonterminal lower).lower = lower.1 :=
  rfl

/-- Every nonterminal nonempty index starts exactly one maximal gap.  This
statement includes a direct adjacent nonempty/nonempty pair, for which the
strict-interior emptiness field is vacuous. -/
theorem equation588PushoutLineNonterminalNonemptyIndex_existsUnique_gap
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    {owner : Equation588PushoutLine sequence}
    (lower :
      Equation588PushoutLineNonterminalNonemptyIndex sequence owner) :
    ∃! gap : Equation588MaximalEmptyGapIndex sequence owner,
      gap.lower = lower.1 := by
  let gap := equation588MaximalEmptyGapIndexOfNonterminal lower
  refine ⟨gap, rfl, ?_⟩
  intro candidate candidateLower
  apply equation588MaximalEmptyGap_unique_of_lower_eq
    (Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner)
  exact candidateLower.trans
    (equation588MaximalEmptyGapIndexOfNonterminal_lower lower).symm

/-- Exact global coverage/kernel bridge: maximal gaps are indexed by all and
only nonterminal nonempty occurrence indices.  It does not enumerate gaps as
the image of empty occurrences. -/
def equation588NonterminalNonemptyIndexEquivMaximalEmptyGapIndex
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (owner : Equation588PushoutLine sequence) :
    Equation588PushoutLineNonterminalNonemptyIndex sequence owner ≃
      Equation588MaximalEmptyGapIndex sequence owner where
  toFun lower := equation588MaximalEmptyGapIndexOfNonterminal lower
  invFun gap := ⟨gap.lower, gap.lower_nonempty,
    ⟨gap.upper, gap.upper_nonempty, gap.lower_lt_upper⟩⟩
  left_inv lower := by
    apply Subtype.ext
    exact equation588MaximalEmptyGapIndexOfNonterminal_lower lower
  right_inv gap := by
    apply equation588MaximalEmptyGap_unique_of_lower_eq
      (Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner)
    exact equation588MaximalEmptyGapIndexOfNonterminal_lower
      ⟨gap.lower, gap.lower_nonempty,
        ⟨gap.upper, gap.upper_nonempty, gap.lower_lt_upper⟩⟩

/-- The global maximal-gap carrier is finite through its explicit exact
nonterminal-index enumeration. -/
noncomputable instance equation588MaximalEmptyGapIndexFintype
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (owner : Equation588PushoutLine sequence) :
    Fintype (Equation588MaximalEmptyGapIndex sequence owner) := by
  letI : Fintype
      (Equation588PushoutLineNonterminalNonemptyIndex sequence owner) :=
    Fintype.ofFinite _
  exact Fintype.ofEquiv
    (Equation588PushoutLineNonterminalNonemptyIndex sequence owner)
    (equation588NonterminalNonemptyIndexEquivMaximalEmptyGapIndex
      sequence owner)

end

end Section15StructuralEngine

/-! Compatibility API: original regular types and computational entry points
are retained; their proofs and implementation reuse the structural engine. -/

open Boltzmann.Molecule

noncomputable abbrev Equation588MaximalEmptyGapIndex :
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
    @Section15StructuralEngine.Equation588MaximalEmptyGapIndex parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable instance equation588MaximalEmptyGapIndexFintype :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          (owner :
              @Equation588PushoutLine parameters ell H
                sequence) →
            Fintype.{0}
              (@Equation588MaximalEmptyGapIndex parameters ell H
                sequence owner) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588MaximalEmptyGapIndexFintype parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem Equation588MaximalEmptyGapIndex.exists_interface_at_cut :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {owner :
      @Equation588PushoutLine parameters ell H
        sequence}
    (gap :
      @Equation588MaximalEmptyGapIndex parameters ell H
        sequence owner)
    (interface : @Equation588AdjacentInterfaceIndex parameters ell),
    LE.le.{0}
        (Subtype.val.{1}
          (Subtype.val.{1}
            (@Equation588MaximalEmptyGap.lower.{0}
              (@Equation588PushoutLineOccurrenceIndex parameters ell H
                sequence owner)
              (Subtype.instLinearOrder.{0}
                fun (piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell)) =>
                Exists.{1}
                  fun
                    (line :
                      RawIncidence.Line
                        (MoleculeData.incidence
                          (LabeledMolecule.data
                            (Subtype.val.{1}
                              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                                sequence
                                piece))))) =>
                  Eq.{1}
                    (@equation588PushoutLineMk parameters ell H
                      sequence
                      (Sigma.mk.{0, 0} piece line))
                    owner)
              (@Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
                sequence owner)
              gap)))
        (Subtype.val.{1} (Subtype.val.{1} interface)) →
      LE.le.{0} (Subtype.val.{1} (@equation588AdjacentInterfaceNext parameters ell interface))
          (Subtype.val.{1}
            (Subtype.val.{1}
              (@Equation588MaximalEmptyGap.upper.{0}
                (@Equation588PushoutLineOccurrenceIndex parameters ell H
                  sequence owner)
                (Subtype.instLinearOrder.{0}
                  fun (piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell)) =>
                  Exists.{1}
                    fun
                      (line :
                        RawIncidence.Line
                          (MoleculeData.incidence
                            (LabeledMolecule.data
                              (Subtype.val.{1}
                                (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                                  sequence
                                  piece))))) =>
                    Eq.{1}
                      (@equation588PushoutLineMk parameters ell H
                        sequence
                        (Sigma.mk.{0, 0} piece line))
                      owner)
                (@Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
                  sequence owner)
                gap))) →
        Exists.{1}
          fun
            (occurrence :
              @Equation588PushoutLineInterfaceOccurrence parameters ell H
                sequence owner) =>
          Eq.{1} (Sigma.fst.{0, 0} (Subtype.val.{1} occurrence)) interface :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588MaximalEmptyGapIndex.exists_interface_at_cut parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588PushoutLineHasNonemptyOccurrence :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          @Equation588PushoutLine parameters ell H
              sequence →
            Prop :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.Equation588PushoutLineHasNonemptyOccurrence parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588PushoutLineHasNonemptyOccurrence_iff_exists_index :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence),
    @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner ↔
      Exists.{1}
        fun
          (index :
            @Equation588PushoutLineOccurrenceIndex parameters ell H
              sequence owner) =>
        @Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
          sequence owner index :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588PushoutLineHasNonemptyOccurrence_iff_exists_index parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588PushoutLineHasNonemptyOccurrence_iff_exists_occurrence :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence),
    @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner ↔
      Exists.{1}
        fun
          (occurrence :
            @Equation588PushoutLineOccurrence parameters ell H
              sequence owner) =>
        ¬@Equation588PushoutLineOccurrenceIsEmpty parameters ell H
            sequence owner occurrence :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588PushoutLineHasNonemptyOccurrence_iff_exists_occurrence parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588PushoutLineHasNonemptyOccurrence_iff_not_allEmpty :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence),
    @Equation588PushoutLineHasNonemptyOccurrence parameters ell H
        sequence owner ↔
      ¬@Equation588PushoutLineAllOccurrencesEmpty parameters ell H
          sequence owner :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588PushoutLineHasNonemptyOccurrence_iff_not_allEmpty parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588PushoutLineNonemptyOccurrenceIndices :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          (owner :
              @Equation588PushoutLine parameters ell H
                sequence) →
            Finset.{0}
              (@Equation588PushoutLineOccurrenceIndex parameters ell H
                sequence owner) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588PushoutLineNonemptyOccurrenceIndices parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588PushoutLineNonemptyOccurrenceIndices_mem_iff :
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
        (@equation588PushoutLineNonemptyOccurrenceIndices parameters ell H
          sequence owner)
        index ↔
      @Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
        sequence owner index :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588PushoutLineNonemptyOccurrenceIndices_mem_iff parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588PushoutLineNonterminalNonemptyIndex :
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
    @Section15StructuralEngine.Equation588PushoutLineNonterminalNonemptyIndex parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588MaximalEmptyGapIndexOfNonterminal :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          {owner :
              @Equation588PushoutLine parameters ell H
                sequence} →
            @Equation588PushoutLineNonterminalNonemptyIndex parameters ell H
                sequence owner →
              @Equation588MaximalEmptyGapIndex parameters ell H
                sequence owner :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588MaximalEmptyGapIndexOfNonterminal parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588MaximalEmptyGapIndexOfNonterminal_lower :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {owner :
      @Equation588PushoutLine parameters ell H
        sequence}
    (lower :
      @Equation588PushoutLineNonterminalNonemptyIndex parameters ell H
        sequence owner),
    Eq.{1}
      (@Equation588MaximalEmptyGap.lower.{0}
        (@Equation588PushoutLineOccurrenceIndex parameters ell H
          sequence owner)
        (Subtype.instLinearOrder.{0} fun (piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell)) =>
          Exists.{1}
            fun
              (line :
                RawIncidence.Line
                  (MoleculeData.incidence
                    (LabeledMolecule.data
                      (Subtype.val.{1}
                        (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                          sequence
                          piece))))) =>
            Eq.{1}
              (@equation588PushoutLineMk parameters ell H
                sequence
                (Sigma.mk.{0, 0} piece line))
              owner)
        (@Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
          sequence owner)
        (@equation588MaximalEmptyGapIndexOfNonterminal parameters ell H
          sequence owner lower))
      (Subtype.val.{1} lower) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588MaximalEmptyGapIndexOfNonterminal_lower parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588NonterminalNonemptyIndexEquivMaximalEmptyGapIndex :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          (owner :
              @Equation588PushoutLine parameters ell H
                sequence) →
            Equiv.{1, 1}
              (@Equation588PushoutLineNonterminalNonemptyIndex parameters ell H
                sequence owner)
              (@Equation588MaximalEmptyGapIndex parameters ell H
                sequence owner) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588NonterminalNonemptyIndexEquivMaximalEmptyGapIndex parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588PushoutLineNonterminalNonemptyIndex_existsUnique_gap :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {owner :
      @Equation588PushoutLine parameters ell H
        sequence}
    (lower :
      @Equation588PushoutLineNonterminalNonemptyIndex parameters ell H
        sequence owner),
    ExistsUnique.{1}
      fun
        (gap :
          @Equation588MaximalEmptyGapIndex parameters ell H
            sequence owner) =>
      Eq.{1}
        (@Equation588MaximalEmptyGap.lower.{0}
          (@Equation588PushoutLineOccurrenceIndex parameters ell H
            sequence owner)
          (Subtype.instLinearOrder.{0}
            fun (piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell)) =>
            Exists.{1}
              fun
                (line :
                  RawIncidence.Line
                    (MoleculeData.incidence
                      (LabeledMolecule.data
                        (Subtype.val.{1}
                          (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                            sequence
                            piece))))) =>
              Eq.{1}
                (@equation588PushoutLineMk parameters ell H
                  sequence
                  (Sigma.mk.{0, 0} piece line))
                owner)
          (@Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
            sequence owner)
          gap)
        (Subtype.val.{1} lower) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588PushoutLineNonterminalNonemptyIndex_existsUnique_gap parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588PushoutLineOccurrenceIndex_existsUnique_gap_of_between_nonempty :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (index :
      @Equation588PushoutLineOccurrenceIndex parameters ell H
        sequence owner),
    ¬@Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
          sequence owner index →
      (Exists.{1}
          fun
            (lower :
              @Equation588PushoutLineOccurrenceIndex parameters ell H
                sequence owner) =>
          @Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
              sequence owner lower ∧
            LT.lt.{0} lower index) →
        (Exists.{1}
            fun
              (upper :
                @Equation588PushoutLineOccurrenceIndex parameters ell H
                  sequence owner) =>
            @Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
                sequence owner upper ∧
              LT.lt.{0} index upper) →
          ExistsUnique.{1}
            fun
              (gap :
                @Equation588MaximalEmptyGapIndex parameters ell H
                  sequence owner) =>
            LT.lt.{0}
                (@Equation588MaximalEmptyGap.lower.{0}
                  (@Equation588PushoutLineOccurrenceIndex parameters ell H
                    sequence owner)
                  (Subtype.instLinearOrder.{0}
                    fun (piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell)) =>
                    Exists.{1}
                      fun
                        (line :
                          RawIncidence.Line
                            (MoleculeData.incidence
                              (LabeledMolecule.data
                                (Subtype.val.{1}
                                  (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                                    sequence
                                    piece))))) =>
                      Eq.{1}
                        (@equation588PushoutLineMk parameters ell H
                          sequence
                          (Sigma.mk.{0, 0} piece line))
                        owner)
                  (@Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
                    sequence owner)
                  gap)
                index ∧
              LT.lt.{0} index
                (@Equation588MaximalEmptyGap.upper.{0}
                  (@Equation588PushoutLineOccurrenceIndex parameters ell H
                    sequence owner)
                  (Subtype.instLinearOrder.{0}
                    fun (piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell)) =>
                    Exists.{1}
                      fun
                        (line :
                          RawIncidence.Line
                            (MoleculeData.incidence
                              (LabeledMolecule.data
                                (Subtype.val.{1}
                                  (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                                    sequence
                                    piece))))) =>
                      Eq.{1}
                        (@equation588PushoutLineMk parameters ell H
                          sequence
                          (Sigma.mk.{0, 0} piece line))
                        owner)
                  (@Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
                    sequence owner)
                  gap) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588PushoutLineOccurrenceIndex_existsUnique_gap_of_between_nonempty parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588PushoutLineOccurrenceIndexEmptyPrefix :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          (owner :
              @Equation588PushoutLine parameters ell H
                sequence) →
            @Equation588PushoutLineOccurrenceIndex parameters ell H
                sequence owner →
              Type :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.Equation588PushoutLineOccurrenceIndexEmptyPrefix parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588PushoutLineOccurrenceIndexEmptySuffix :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          (owner :
              @Equation588PushoutLine parameters ell H
                sequence) →
            @Equation588PushoutLineOccurrenceIndex parameters ell H
                sequence owner →
              Type :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.Equation588PushoutLineOccurrenceIndexEmptySuffix parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588PushoutLineOccurrenceIndex_prefix_suffix_disjoint :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (index :
      @Equation588PushoutLineOccurrenceIndex parameters ell H
        sequence owner),
    ¬(Nonempty.{1}
          (@Equation588PushoutLineOccurrenceIndexEmptyPrefix parameters ell H
            sequence owner index) ∧
        Nonempty.{1}
          (@Equation588PushoutLineOccurrenceIndexEmptySuffix parameters ell H
            sequence owner index)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588PushoutLineOccurrenceIndex_prefix_suffix_disjoint parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

end Boltzmann.HardSphere
