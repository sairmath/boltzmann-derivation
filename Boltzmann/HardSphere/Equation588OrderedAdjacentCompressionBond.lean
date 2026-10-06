module

public import Boltzmann.HardSphere.Equation588GlobalLineEdgeFiber

/-!
# Equation (5.88): ordered adjacent indices and compression bonds

This module identifies one adjacent pair in the increasing list of exact
nonempty occurrence indices with its unique maximal empty gap and dependent
global compression bond.  A list decomposition retaining the full prefix and
suffix proves pointwise that both adjacent entries are nonempty, are strictly
ordered, and have no nonempty occurrence index strictly between them.

The resulting maximal gap is related explicitly to the existing constructions
from a nonempty lower or upper endpoint.  Its global bond retains the exact
pushout-line owner, the gap endpoints, the occurrence/index representation
bridge for the local run, and the established nonterminal-index enumeration.
No conclusion is inferred from an aggregate cardinality identity.

This is a theorem about one supplied adjacent list decomposition.  It does not
construct a global carrier or equivalence enumerating every adjacent pair,
does not splice source traversals, and makes no `LinePathWellFormed` claim.  It
defines no layers, link data, molecule, representative, or equation-(5.88)
identity.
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

/-! ## Adjacent entries of the exact ordered nonempty-index list -/

/-- An adjacent pair in the exact increasing nonempty-index list has nonempty
endpoints in strict order and no nonempty index in its strict interior. -/
theorem equation588OrderedNonemptyOccurrenceIndices_adjacent_spec
    (before after :
      List (Equation588PushoutLineOccurrenceIndex sequence owner))
    (lower upper : Equation588PushoutLineOccurrenceIndex sequence owner)
    (adjacent :
      equation588OrderedNonemptyOccurrenceIndices sequence owner =
        before ++ lower :: upper :: after) :
    Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner lower ∧
      Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner upper ∧
      lower < upper ∧
      ∀ middle : Equation588PushoutLineOccurrenceIndex sequence owner,
        lower < middle → middle < upper →
          ¬ Equation588PushoutLineOccurrenceIndexIsNonempty
            sequence owner middle := by
  have lowerMember :
      lower ∈ equation588OrderedNonemptyOccurrenceIndices sequence owner := by
    rw [adjacent]
    simp
  have upperMember :
      upper ∈ equation588OrderedNonemptyOccurrenceIndices sequence owner := by
    rw [adjacent]
    simp
  have lowerNonempty :=
    (equation588OrderedNonemptyOccurrenceIndices_mem_iff
      sequence owner lower).mp lowerMember
  have upperNonempty :=
    (equation588OrderedNonemptyOccurrenceIndices_mem_iff
      sequence owner upper).mp upperMember
  have strictOrdered :=
    equation588OrderedNonemptyOccurrenceIndices_pairwise_lt sequence owner
  rw [adjacent] at strictOrdered
  have split := List.pairwise_append.mp strictOrdered
  have tailPairwise : (lower :: upper :: after).Pairwise (· < ·) :=
    split.2.1
  have beforeBeforeTail :
      ∀ first ∈ before, ∀ second ∈ lower :: upper :: after,
        first < second :=
    split.2.2
  have lowerBeforeTail : ∀ index ∈ upper :: after, lower < index :=
    (List.pairwise_cons.mp tailPairwise).1
  have upperTailPairwise : (upper :: after).Pairwise (· < ·) :=
    (List.pairwise_cons.mp tailPairwise).2
  have upperBeforeAfter : ∀ index ∈ after, upper < index :=
    (List.pairwise_cons.mp upperTailPairwise).1
  have lower_lt_upper : lower < upper :=
    lowerBeforeTail upper (by simp)
  refine ⟨lowerNonempty, upperNonempty, lower_lt_upper, ?_⟩
  intro middle lower_lt_middle middle_lt_upper middleNonempty
  have middleMember :
      middle ∈ equation588OrderedNonemptyOccurrenceIndices sequence owner :=
    (equation588OrderedNonemptyOccurrenceIndices_mem_iff
      sequence owner middle).mpr middleNonempty
  rw [adjacent] at middleMember
  simp only [List.mem_append, List.mem_cons] at middleMember
  rcases middleMember with middleBefore |
      (middleEqLower | middleEqUpper | middleAfter)
  · have middle_lt_lower :=
      beforeBeforeTail middle middleBefore lower (by simp)
    exact lt_asymm lower_lt_middle middle_lt_lower
  · subst middle
    exact (lt_irrefl lower) lower_lt_middle
  · subst middle
    exact (lt_irrefl upper) middle_lt_upper
  · have upper_lt_middle := upperBeforeAfter middle middleAfter
    exact lt_asymm middle_lt_upper upper_lt_middle

/-! ## The exact maximal gap represented by an adjacent list pair -/

/-- The exact maximal empty gap whose endpoints are a supplied adjacent pair
in the ordered nonempty-index list. -/
def equation588OrderedAdjacentNonemptyOccurrenceGap
    (before after :
      List (Equation588PushoutLineOccurrenceIndex sequence owner))
    (lower upper : Equation588PushoutLineOccurrenceIndex sequence owner)
    (adjacent :
      equation588OrderedNonemptyOccurrenceIndices sequence owner =
        before ++ lower :: upper :: after) :
    Equation588MaximalEmptyGapIndex sequence owner where
  lower := lower
  upper := upper
  lower_lt_upper :=
    (equation588OrderedNonemptyOccurrenceIndices_adjacent_spec
      sequence owner before after lower upper adjacent).2.2.1
  lower_nonempty :=
    (equation588OrderedNonemptyOccurrenceIndices_adjacent_spec
      sequence owner before after lower upper adjacent).1
  upper_nonempty :=
    (equation588OrderedNonemptyOccurrenceIndices_adjacent_spec
      sequence owner before after lower upper adjacent).2.1
  interior_empty :=
    (equation588OrderedNonemptyOccurrenceIndices_adjacent_spec
      sequence owner before after lower upper adjacent).2.2.2

/-- The lower endpoint of the adjacent-pair maximal gap is the supplied lower
index. -/
@[simp] theorem equation588OrderedAdjacentNonemptyOccurrenceGap_lower
    (before after :
      List (Equation588PushoutLineOccurrenceIndex sequence owner))
    (lower upper : Equation588PushoutLineOccurrenceIndex sequence owner)
    (adjacent :
      equation588OrderedNonemptyOccurrenceIndices sequence owner =
        before ++ lower :: upper :: after) :
    (equation588OrderedAdjacentNonemptyOccurrenceGap
      sequence owner before after lower upper adjacent).lower = lower :=
  rfl

/-- The upper endpoint of the adjacent-pair maximal gap is the supplied upper
index. -/
@[simp] theorem equation588OrderedAdjacentNonemptyOccurrenceGap_upper
    (before after :
      List (Equation588PushoutLineOccurrenceIndex sequence owner))
    (lower upper : Equation588PushoutLineOccurrenceIndex sequence owner)
    (adjacent :
      equation588OrderedNonemptyOccurrenceIndices sequence owner =
        before ++ lower :: upper :: after) :
    (equation588OrderedAdjacentNonemptyOccurrenceGap
      sequence owner before after lower upper adjacent).upper = upper :=
  rfl

/-- Any maximal gap with the same lower endpoint is the adjacent-pair gap. -/
theorem equation588OrderedAdjacentNonemptyOccurrenceGap_unique_of_lower
    (before after :
      List (Equation588PushoutLineOccurrenceIndex sequence owner))
    (lower upper : Equation588PushoutLineOccurrenceIndex sequence owner)
    (adjacent :
      equation588OrderedNonemptyOccurrenceIndices sequence owner =
        before ++ lower :: upper :: after)
    (other : Equation588MaximalEmptyGapIndex sequence owner)
    (otherLower : other.lower = lower) :
    other = equation588OrderedAdjacentNonemptyOccurrenceGap
      sequence owner before after lower upper adjacent := by
  apply equation588MaximalEmptyGap_unique_of_lower_eq
    (Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner)
  simpa using otherLower

/-- Any maximal gap with the same upper endpoint is the adjacent-pair gap. -/
theorem equation588OrderedAdjacentNonemptyOccurrenceGap_unique_of_upper
    (before after :
      List (Equation588PushoutLineOccurrenceIndex sequence owner))
    (lower upper : Equation588PushoutLineOccurrenceIndex sequence owner)
    (adjacent :
      equation588OrderedNonemptyOccurrenceIndices sequence owner =
        before ++ lower :: upper :: after)
    (other : Equation588MaximalEmptyGapIndex sequence owner)
    (otherUpper : other.upper = upper) :
    other = equation588OrderedAdjacentNonemptyOccurrenceGap
      sequence owner before after lower upper adjacent := by
  apply equation588MaximalEmptyGap_unique_of_upper_eq
    (Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner)
  simpa using otherUpper

/-- The adjacent-pair gap is the existing exact gap construction from its
lower endpoint, independently of proof witnesses. -/
theorem equation588OrderedAdjacentNonemptyOccurrenceGap_eq_fromNonemptyLower
    (before after :
      List (Equation588PushoutLineOccurrenceIndex sequence owner))
    (lower upper : Equation588PushoutLineOccurrenceIndex sequence owner)
    (adjacent :
      equation588OrderedNonemptyOccurrenceIndices sequence owner =
        before ++ lower :: upper :: after)
    (lowerNonempty :
      Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner lower)
    (existsAbove :
      ∃ later : Equation588PushoutLineOccurrenceIndex sequence owner,
        Equation588PushoutLineOccurrenceIndexIsNonempty
            sequence owner later ∧
          lower < later) :
    equation588OrderedAdjacentNonemptyOccurrenceGap
        sequence owner before after lower upper adjacent =
      equation588MaximalEmptyGapFromNonemptyLower
        (Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner)
        lower lowerNonempty existsAbove := by
  apply equation588MaximalEmptyGap_unique_of_lower_eq
    (Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner)
  rfl

/-- The adjacent-pair gap is the existing exact gap construction from its
upper endpoint, independently of proof witnesses. -/
theorem equation588OrderedAdjacentNonemptyOccurrenceGap_eq_fromNonemptyUpper
    (before after :
      List (Equation588PushoutLineOccurrenceIndex sequence owner))
    (lower upper : Equation588PushoutLineOccurrenceIndex sequence owner)
    (adjacent :
      equation588OrderedNonemptyOccurrenceIndices sequence owner =
        before ++ lower :: upper :: after)
    (upperNonempty :
      Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner upper)
    (existsBelow :
      ∃ earlier : Equation588PushoutLineOccurrenceIndex sequence owner,
        Equation588PushoutLineOccurrenceIndexIsNonempty
            sequence owner earlier ∧
          earlier < upper) :
    equation588OrderedAdjacentNonemptyOccurrenceGap
        sequence owner before after lower upper adjacent =
      equation588MaximalEmptyGapFromNonemptyUpper
        (Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner)
        upper upperNonempty existsBelow := by
  apply equation588MaximalEmptyGap_unique_of_upper_eq
    (Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner)
  rfl

/-! ## Exact nonterminal-index and global-bond representation -/

/-- The supplied lower adjacent-list entry as an exact dependent nonterminal
nonempty occurrence index. -/
def equation588OrderedAdjacentLowerNonterminalIndex
    (before after :
      List (Equation588PushoutLineOccurrenceIndex sequence owner))
    (lower upper : Equation588PushoutLineOccurrenceIndex sequence owner)
    (adjacent :
      equation588OrderedNonemptyOccurrenceIndices sequence owner =
        before ++ lower :: upper :: after) :
    Equation588PushoutLineNonterminalNonemptyIndex sequence owner :=
  ⟨lower,
    (equation588OrderedNonemptyOccurrenceIndices_adjacent_spec
      sequence owner before after lower upper adjacent).1,
    ⟨upper,
      (equation588OrderedNonemptyOccurrenceIndices_adjacent_spec
        sequence owner before after lower upper adjacent).2.1,
      (equation588OrderedNonemptyOccurrenceIndices_adjacent_spec
        sequence owner before after lower upper adjacent).2.2.1⟩⟩

/-- Forgetting the adjacent lower nonterminal-index certificate returns the
supplied lower index. -/
@[simp] theorem equation588OrderedAdjacentLowerNonterminalIndex_value
    (before after :
      List (Equation588PushoutLineOccurrenceIndex sequence owner))
    (lower upper : Equation588PushoutLineOccurrenceIndex sequence owner)
    (adjacent :
      equation588OrderedNonemptyOccurrenceIndices sequence owner =
        before ++ lower :: upper :: after) :
    (equation588OrderedAdjacentLowerNonterminalIndex
      sequence owner before after lower upper adjacent).1 = lower :=
  rfl

/-- The dependent global compression bond carried by the supplied adjacent
pair and its fixed pushout-line owner. -/
def equation588OrderedAdjacentCompressionBond
    (before after :
      List (Equation588PushoutLineOccurrenceIndex sequence owner))
    (lower upper : Equation588PushoutLineOccurrenceIndex sequence owner)
    (adjacent :
      equation588OrderedNonemptyOccurrenceIndices sequence owner =
        before ++ lower :: upper :: after) :
    Equation588GlobalCompressionBond sequence :=
  ⟨owner, equation588OrderedAdjacentNonemptyOccurrenceGap
    sequence owner before after lower upper adjacent⟩

/-- The adjacent-pair global bond retains the supplied pushout-line owner. -/
@[simp] theorem equation588OrderedAdjacentCompressionBond_owner
    (before after :
      List (Equation588PushoutLineOccurrenceIndex sequence owner))
    (lower upper : Equation588PushoutLineOccurrenceIndex sequence owner)
    (adjacent :
      equation588OrderedNonemptyOccurrenceIndices sequence owner =
        before ++ lower :: upper :: after) :
    (equation588OrderedAdjacentCompressionBond
      sequence owner before after lower upper adjacent).1 = owner :=
  rfl

/-- The gap component of the adjacent-pair global bond is exactly the
adjacent-pair maximal gap. -/
@[simp] theorem equation588OrderedAdjacentCompressionBond_gap
    (before after :
      List (Equation588PushoutLineOccurrenceIndex sequence owner))
    (lower upper : Equation588PushoutLineOccurrenceIndex sequence owner)
    (adjacent :
      equation588OrderedNonemptyOccurrenceIndices sequence owner =
        before ++ lower :: upper :: after) :
    (equation588OrderedAdjacentCompressionBond
      sequence owner before after lower upper adjacent).2 =
        equation588OrderedAdjacentNonemptyOccurrenceGap
          sequence owner before after lower upper adjacent :=
  rfl

/-- The exact lower index of the adjacent-pair global bond is the supplied
lower index. -/
@[simp] theorem equation588OrderedAdjacentCompressionBond_lower
    (before after :
      List (Equation588PushoutLineOccurrenceIndex sequence owner))
    (lower upper : Equation588PushoutLineOccurrenceIndex sequence owner)
    (adjacent :
      equation588OrderedNonemptyOccurrenceIndices sequence owner =
        before ++ lower :: upper :: after) :
    (equation588OrderedAdjacentCompressionBond
      sequence owner before after lower upper adjacent).2.lower = lower :=
  rfl

/-- The exact upper index of the adjacent-pair global bond is the supplied
upper index. -/
@[simp] theorem equation588OrderedAdjacentCompressionBond_upper
    (before after :
      List (Equation588PushoutLineOccurrenceIndex sequence owner))
    (lower upper : Equation588PushoutLineOccurrenceIndex sequence owner)
    (adjacent :
      equation588OrderedNonemptyOccurrenceIndices sequence owner =
        before ++ lower :: upper :: after) :
    (equation588OrderedAdjacentCompressionBond
      sequence owner before after lower upper adjacent).2.upper = upper :=
  rfl

/-- The lower occurrence of the local compression run maps through the
explicit occurrence/index equivalence to the supplied lower index. -/
@[simp] theorem equation588OrderedAdjacentCompressionBond_run_lower_index
    (before after :
      List (Equation588PushoutLineOccurrenceIndex sequence owner))
    (lower upper : Equation588PushoutLineOccurrenceIndex sequence owner)
    (adjacent :
      equation588OrderedNonemptyOccurrenceIndices sequence owner =
        before ++ lower :: upper :: after) :
    equation588PushoutLineOccurrenceEquivIndex sequence owner
        (equation588GlobalCompressionBondRun
          (equation588OrderedAdjacentCompressionBond
            sequence owner before after lower upper adjacent)).lower =
      lower := by
  simp [equation588OrderedAdjacentCompressionBond,
    equation588GlobalCompressionBondRun]

/-- The upper occurrence of the local compression run maps through the
explicit occurrence/index equivalence to the supplied upper index. -/
@[simp] theorem equation588OrderedAdjacentCompressionBond_run_upper_index
    (before after :
      List (Equation588PushoutLineOccurrenceIndex sequence owner))
    (lower upper : Equation588PushoutLineOccurrenceIndex sequence owner)
    (adjacent :
      equation588OrderedNonemptyOccurrenceIndices sequence owner =
        before ++ lower :: upper :: after) :
    equation588PushoutLineOccurrenceEquivIndex sequence owner
        (equation588GlobalCompressionBondRun
          (equation588OrderedAdjacentCompressionBond
            sequence owner before after lower upper adjacent)).upper =
      upper := by
  simp [equation588OrderedAdjacentCompressionBond,
    equation588GlobalCompressionBondRun]

/-- The adjacent-pair bond is exactly the image of its lower dependent
nonterminal index under the established global enumeration equivalence. -/
theorem equation588OrderedAdjacentCompressionBond_eq_globalEnumeration
    (before after :
      List (Equation588PushoutLineOccurrenceIndex sequence owner))
    (lower upper : Equation588PushoutLineOccurrenceIndex sequence owner)
    (adjacent :
      equation588OrderedNonemptyOccurrenceIndices sequence owner =
        before ++ lower :: upper :: after) :
    equation588OrderedAdjacentCompressionBond
        sequence owner before after lower upper adjacent =
      equation588GlobalNonterminalNonemptyIndexEquivCompressionBond sequence
        ⟨owner, equation588OrderedAdjacentLowerNonterminalIndex
          sequence owner before after lower upper adjacent⟩ := by
  apply Sigma.ext
  · rfl
  · apply heq_of_eq
    apply equation588MaximalEmptyGap_unique_of_lower_eq
      (Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner)
    rfl

end

end Section15StructuralEngine

/-! Compatibility API: original regular types and computational entry points
are retained; their proofs and implementation reuse the structural engine. -/

open Boltzmann.Molecule

noncomputable abbrev equation588OrderedAdjacentCompressionBond :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          (owner :
              @Equation588PushoutLine parameters ell H
                sequence) →
            (before after :
                List.{0}
                  (@Equation588PushoutLineOccurrenceIndex parameters ell H
                    sequence owner)) →
              (lower upper :
                  @Equation588PushoutLineOccurrenceIndex parameters ell H
                    sequence owner) →
                Eq.{1}
                    (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
                      sequence owner)
                    (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} lower (List.cons.{0} upper after))) →
                  @Equation588GlobalCompressionBond parameters ell H
                    sequence :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedAdjacentCompressionBond parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588OrderedAdjacentCompressionBond_lower :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (before after :
      List.{0}
        (@Equation588PushoutLineOccurrenceIndex parameters ell H
          sequence owner))
    (lower upper :
      @Equation588PushoutLineOccurrenceIndex parameters ell H
        sequence owner)
    (adjacent :
      Eq.{1}
        (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
          sequence owner)
        (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} lower (List.cons.{0} upper after)))),
    Eq.{1}
      (@Equation588MaximalEmptyGap.lower.{0}
        (@Equation588PushoutLineOccurrenceIndex parameters ell H
          sequence
          (Sigma.fst.{0, 0}
            (@equation588OrderedAdjacentCompressionBond parameters ell H
              sequence owner before after
              lower upper adjacent)))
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
              (Sigma.fst.{0, 0}
                (@equation588OrderedAdjacentCompressionBond parameters ell H
                  sequence owner before
                  after lower upper adjacent)))
        (@Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
          sequence
          (Sigma.fst.{0, 0}
            (@equation588OrderedAdjacentCompressionBond parameters ell H
              sequence owner before after
              lower upper adjacent)))
        (Sigma.snd.{0, 0}
          (@equation588OrderedAdjacentCompressionBond parameters ell H
            sequence owner before after
            lower upper adjacent)))
      lower :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedAdjacentCompressionBond_lower parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588OrderedAdjacentCompressionBond_owner :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (before after :
      List.{0}
        (@Equation588PushoutLineOccurrenceIndex parameters ell H
          sequence owner))
    (lower upper :
      @Equation588PushoutLineOccurrenceIndex parameters ell H
        sequence owner)
    (adjacent :
      Eq.{1}
        (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
          sequence owner)
        (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} lower (List.cons.{0} upper after)))),
    Eq.{1}
      (Sigma.fst.{0, 0}
        (@equation588OrderedAdjacentCompressionBond parameters ell H
          sequence owner before after lower
          upper adjacent))
      owner :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedAdjacentCompressionBond_owner parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588OrderedAdjacentCompressionBond_run_lower_index :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (before after :
      List.{0}
        (@Equation588PushoutLineOccurrenceIndex parameters ell H
          sequence owner))
    (lower upper :
      @Equation588PushoutLineOccurrenceIndex parameters ell H
        sequence owner)
    (adjacent :
      Eq.{1}
        (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
          sequence owner)
        (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} lower (List.cons.{0} upper after)))),
    Eq.{1}
      (DFunLike.coe.{1, 1, 1}
        (@equation588PushoutLineOccurrenceEquivIndex parameters ell H
          sequence owner)
        (@Equation588MaximalEmptyRunCompression.lower parameters ell H
          sequence
          (Sigma.fst.{0, 0}
            (@equation588OrderedAdjacentCompressionBond parameters ell H
              sequence owner before after
              lower upper adjacent))
          (@equation588GlobalCompressionBondRun parameters ell H
            sequence
            (@equation588OrderedAdjacentCompressionBond parameters ell H
              sequence owner before after
              lower upper adjacent))))
      lower :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedAdjacentCompressionBond_run_lower_index parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588OrderedAdjacentCompressionBond_run_upper_index :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (before after :
      List.{0}
        (@Equation588PushoutLineOccurrenceIndex parameters ell H
          sequence owner))
    (lower upper :
      @Equation588PushoutLineOccurrenceIndex parameters ell H
        sequence owner)
    (adjacent :
      Eq.{1}
        (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
          sequence owner)
        (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} lower (List.cons.{0} upper after)))),
    Eq.{1}
      (DFunLike.coe.{1, 1, 1}
        (@equation588PushoutLineOccurrenceEquivIndex parameters ell H
          sequence owner)
        (@Equation588MaximalEmptyRunCompression.upper parameters ell H
          sequence
          (Sigma.fst.{0, 0}
            (@equation588OrderedAdjacentCompressionBond parameters ell H
              sequence owner before after
              lower upper adjacent))
          (@equation588GlobalCompressionBondRun parameters ell H
            sequence
            (@equation588OrderedAdjacentCompressionBond parameters ell H
              sequence owner before after
              lower upper adjacent))))
      upper :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedAdjacentCompressionBond_run_upper_index parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588OrderedAdjacentCompressionBond_upper :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (before after :
      List.{0}
        (@Equation588PushoutLineOccurrenceIndex parameters ell H
          sequence owner))
    (lower upper :
      @Equation588PushoutLineOccurrenceIndex parameters ell H
        sequence owner)
    (adjacent :
      Eq.{1}
        (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
          sequence owner)
        (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} lower (List.cons.{0} upper after)))),
    Eq.{1}
      (@Equation588MaximalEmptyGap.upper.{0}
        (@Equation588PushoutLineOccurrenceIndex parameters ell H
          sequence
          (Sigma.fst.{0, 0}
            (@equation588OrderedAdjacentCompressionBond parameters ell H
              sequence owner before after
              lower upper adjacent)))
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
              (Sigma.fst.{0, 0}
                (@equation588OrderedAdjacentCompressionBond parameters ell H
                  sequence owner before
                  after lower upper adjacent)))
        (@Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
          sequence
          (Sigma.fst.{0, 0}
            (@equation588OrderedAdjacentCompressionBond parameters ell H
              sequence owner before after
              lower upper adjacent)))
        (Sigma.snd.{0, 0}
          (@equation588OrderedAdjacentCompressionBond parameters ell H
            sequence owner before after
            lower upper adjacent)))
      upper :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedAdjacentCompressionBond_upper parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588OrderedAdjacentLowerNonterminalIndex :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          (owner :
              @Equation588PushoutLine parameters ell H
                sequence) →
            (before after :
                List.{0}
                  (@Equation588PushoutLineOccurrenceIndex parameters ell H
                    sequence owner)) →
              (lower upper :
                  @Equation588PushoutLineOccurrenceIndex parameters ell H
                    sequence owner) →
                Eq.{1}
                    (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
                      sequence owner)
                    (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} lower (List.cons.{0} upper after))) →
                  @Equation588PushoutLineNonterminalNonemptyIndex parameters ell H
                    sequence owner :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedAdjacentLowerNonterminalIndex parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OrderedAdjacentCompressionBond_eq_globalEnumeration :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (before after :
      List.{0}
        (@Equation588PushoutLineOccurrenceIndex parameters ell H
          sequence owner))
    (lower upper :
      @Equation588PushoutLineOccurrenceIndex parameters ell H
        sequence owner)
    (adjacent :
      Eq.{1}
        (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
          sequence owner)
        (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} lower (List.cons.{0} upper after)))),
    Eq.{1}
      (@equation588OrderedAdjacentCompressionBond parameters ell H
        sequence owner before after lower
        upper adjacent)
      (DFunLike.coe.{1, 1, 1}
        (@equation588GlobalNonterminalNonemptyIndexEquivCompressionBond parameters ell H
          sequence)
        (Sigma.mk.{0, 0} owner
          (@equation588OrderedAdjacentLowerNonterminalIndex parameters ell H
            sequence owner before after
            lower upper adjacent))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedAdjacentCompressionBond_eq_globalEnumeration parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588OrderedAdjacentLowerNonterminalIndex_value :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (before after :
      List.{0}
        (@Equation588PushoutLineOccurrenceIndex parameters ell H
          sequence owner))
    (lower upper :
      @Equation588PushoutLineOccurrenceIndex parameters ell H
        sequence owner)
    (adjacent :
      Eq.{1}
        (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
          sequence owner)
        (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} lower (List.cons.{0} upper after)))),
    Eq.{1}
      (Subtype.val.{1}
        (@equation588OrderedAdjacentLowerNonterminalIndex parameters ell H
          sequence owner before after lower
          upper adjacent))
      lower :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedAdjacentLowerNonterminalIndex_value parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588OrderedAdjacentNonemptyOccurrenceGap :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          (owner :
              @Equation588PushoutLine parameters ell H
                sequence) →
            (before after :
                List.{0}
                  (@Equation588PushoutLineOccurrenceIndex parameters ell H
                    sequence owner)) →
              (lower upper :
                  @Equation588PushoutLineOccurrenceIndex parameters ell H
                    sequence owner) →
                Eq.{1}
                    (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
                      sequence owner)
                    (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} lower (List.cons.{0} upper after))) →
                  @Equation588MaximalEmptyGapIndex parameters ell H
                    sequence owner :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedAdjacentNonemptyOccurrenceGap parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588OrderedAdjacentCompressionBond_gap :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (before after :
      List.{0}
        (@Equation588PushoutLineOccurrenceIndex parameters ell H
          sequence owner))
    (lower upper :
      @Equation588PushoutLineOccurrenceIndex parameters ell H
        sequence owner)
    (adjacent :
      Eq.{1}
        (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
          sequence owner)
        (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} lower (List.cons.{0} upper after)))),
    Eq.{1}
      (Sigma.snd.{0, 0}
        (@equation588OrderedAdjacentCompressionBond parameters ell H
          sequence owner before after lower
          upper adjacent))
      (@equation588OrderedAdjacentNonemptyOccurrenceGap parameters ell H
        sequence owner before after lower
        upper adjacent) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedAdjacentCompressionBond_gap parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OrderedAdjacentNonemptyOccurrenceGap_eq_fromNonemptyLower :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (before after :
      List.{0}
        (@Equation588PushoutLineOccurrenceIndex parameters ell H
          sequence owner))
    (lower upper :
      @Equation588PushoutLineOccurrenceIndex parameters ell H
        sequence owner)
    (adjacent :
      Eq.{1}
        (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
          sequence owner)
        (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} lower (List.cons.{0} upper after))))
    (lowerNonempty :
      @Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
        sequence owner lower)
    (existsAbove :
      Exists.{1}
        fun
          (later :
            @Equation588PushoutLineOccurrenceIndex parameters ell H
              sequence owner) =>
        @Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
            sequence owner later ∧
          LT.lt.{0} lower later),
    Eq.{1}
      (@equation588OrderedAdjacentNonemptyOccurrenceGap parameters ell H
        sequence owner before after lower
        upper adjacent)
      (@equation588MaximalEmptyGapFromNonemptyLower.{0}
        (@Equation588PushoutLineOccurrenceIndex parameters ell H
          sequence owner)
        (@equation588PushoutLineOccurrenceIndexFintype parameters ell H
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
        (@equation588PushoutLineOccurrenceIndexIsNonemptyDecidable parameters ell H
          sequence owner)
        lower lowerNonempty existsAbove) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedAdjacentNonemptyOccurrenceGap_eq_fromNonemptyLower parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OrderedAdjacentNonemptyOccurrenceGap_eq_fromNonemptyUpper :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (before after :
      List.{0}
        (@Equation588PushoutLineOccurrenceIndex parameters ell H
          sequence owner))
    (lower upper :
      @Equation588PushoutLineOccurrenceIndex parameters ell H
        sequence owner)
    (adjacent :
      Eq.{1}
        (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
          sequence owner)
        (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} lower (List.cons.{0} upper after))))
    (upperNonempty :
      @Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
        sequence owner upper)
    (existsBelow :
      Exists.{1}
        fun
          (earlier :
            @Equation588PushoutLineOccurrenceIndex parameters ell H
              sequence owner) =>
        @Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
            sequence owner earlier ∧
          LT.lt.{0} earlier upper),
    Eq.{1}
      (@equation588OrderedAdjacentNonemptyOccurrenceGap parameters ell H
        sequence owner before after lower
        upper adjacent)
      (@equation588MaximalEmptyGapFromNonemptyUpper.{0}
        (@Equation588PushoutLineOccurrenceIndex parameters ell H
          sequence owner)
        (@equation588PushoutLineOccurrenceIndexFintype parameters ell H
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
        (@equation588PushoutLineOccurrenceIndexIsNonemptyDecidable parameters ell H
          sequence owner)
        upper upperNonempty existsBelow) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedAdjacentNonemptyOccurrenceGap_eq_fromNonemptyUpper parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588OrderedAdjacentNonemptyOccurrenceGap_lower :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (before after :
      List.{0}
        (@Equation588PushoutLineOccurrenceIndex parameters ell H
          sequence owner))
    (lower upper :
      @Equation588PushoutLineOccurrenceIndex parameters ell H
        sequence owner)
    (adjacent :
      Eq.{1}
        (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
          sequence owner)
        (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} lower (List.cons.{0} upper after)))),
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
        (@equation588OrderedAdjacentNonemptyOccurrenceGap parameters ell H
          sequence owner before after lower
          upper adjacent))
      lower :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedAdjacentNonemptyOccurrenceGap_lower parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OrderedAdjacentNonemptyOccurrenceGap_unique_of_lower :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (before after :
      List.{0}
        (@Equation588PushoutLineOccurrenceIndex parameters ell H
          sequence owner))
    (lower upper :
      @Equation588PushoutLineOccurrenceIndex parameters ell H
        sequence owner)
    (adjacent :
      Eq.{1}
        (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
          sequence owner)
        (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} lower (List.cons.{0} upper after))))
    (other :
      @Equation588MaximalEmptyGapIndex parameters ell H
        sequence owner),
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
          other)
        lower →
      Eq.{1} other
        (@equation588OrderedAdjacentNonemptyOccurrenceGap parameters ell H
          sequence owner before after lower
          upper adjacent) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedAdjacentNonemptyOccurrenceGap_unique_of_lower parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OrderedAdjacentNonemptyOccurrenceGap_unique_of_upper :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (before after :
      List.{0}
        (@Equation588PushoutLineOccurrenceIndex parameters ell H
          sequence owner))
    (lower upper :
      @Equation588PushoutLineOccurrenceIndex parameters ell H
        sequence owner)
    (adjacent :
      Eq.{1}
        (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
          sequence owner)
        (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} lower (List.cons.{0} upper after))))
    (other :
      @Equation588MaximalEmptyGapIndex parameters ell H
        sequence owner),
    Eq.{1}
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
          other)
        upper →
      Eq.{1} other
        (@equation588OrderedAdjacentNonemptyOccurrenceGap parameters ell H
          sequence owner before after lower
          upper adjacent) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedAdjacentNonemptyOccurrenceGap_unique_of_upper parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588OrderedAdjacentNonemptyOccurrenceGap_upper :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (before after :
      List.{0}
        (@Equation588PushoutLineOccurrenceIndex parameters ell H
          sequence owner))
    (lower upper :
      @Equation588PushoutLineOccurrenceIndex parameters ell H
        sequence owner)
    (adjacent :
      Eq.{1}
        (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
          sequence owner)
        (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} lower (List.cons.{0} upper after)))),
    Eq.{1}
      (@Equation588MaximalEmptyGap.upper.{0}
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
        (@equation588OrderedAdjacentNonemptyOccurrenceGap parameters ell H
          sequence owner before after lower
          upper adjacent))
      upper :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedAdjacentNonemptyOccurrenceGap_upper parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588OrderedNonemptyOccurrenceIndices_adjacent_spec :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (before after :
      List.{0}
        (@Equation588PushoutLineOccurrenceIndex parameters ell H
          sequence owner))
    (lower upper :
      @Equation588PushoutLineOccurrenceIndex parameters ell H
        sequence owner),
    Eq.{1}
        (@equation588OrderedNonemptyOccurrenceIndices parameters ell H
          sequence owner)
        (HAppend.hAppend.{0, 0, 0} before (List.cons.{0} lower (List.cons.{0} upper after))) →
      @Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
          sequence owner lower ∧
        @Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
            sequence owner upper ∧
          LT.lt.{0} lower upper ∧
            ∀
              (middle :
                @Equation588PushoutLineOccurrenceIndex parameters ell H
                  sequence owner),
              LT.lt.{0} lower middle →
                LT.lt.{0} middle upper →
                  ¬@Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
                      sequence owner middle :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588OrderedNonemptyOccurrenceIndices_adjacent_spec parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

end Boltzmann.HardSphere
