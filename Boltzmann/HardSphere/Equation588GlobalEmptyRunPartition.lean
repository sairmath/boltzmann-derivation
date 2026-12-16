module

public import Boltzmann.HardSphere.Equation588EmptyRunCompressionBoundary

/-!
# Global finite ordered empty-run partition for equation (5.88)

This file isolates the finite-order combinatorics needed to partition
occurrences of one line component.  The predicate `NonemptyAt` is deliberately
abstract: later production code can instantiate it with literal nonempty source
occurrences through an explicit occurrence-index equivalence.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
namespace Section15StructuralEngine

section

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable (NonemptyAt : ι → Prop) [DecidablePred NonemptyAt]

/-- The nonempty indices strictly below `x`. -/
def equation588StrictNonemptyPredecessors (x : ι) : Finset ι :=
  Finset.univ.filter fun y => NonemptyAt y ∧ y < x

/-- The nonempty indices strictly above `x`. -/
def equation588StrictNonemptySuccessors (x : ι) : Finset ι :=
  Finset.univ.filter fun y => NonemptyAt y ∧ x < y

theorem equation588StrictNonemptyPredecessors_nonempty_iff (x : ι) :
    (equation588StrictNonemptyPredecessors NonemptyAt x).Nonempty ↔
      ∃ y, NonemptyAt y ∧ y < x := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, (Finset.mem_filter.mp hy).2⟩
  · rintro ⟨y, hy, hyx⟩
    exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy, hyx⟩⟩

theorem equation588StrictNonemptySuccessors_nonempty_iff (x : ι) :
    (equation588StrictNonemptySuccessors NonemptyAt x).Nonempty ↔
      ∃ y, NonemptyAt y ∧ x < y := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, (Finset.mem_filter.mp hy).2⟩
  · rintro ⟨y, hy, hxy⟩
    exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy, hxy⟩⟩

/-- The greatest nonempty index strictly below `x`. -/
def equation588NearestNonemptyPredecessor (x : ι)
    (existsBelow : ∃ y, NonemptyAt y ∧ y < x) : ι :=
  (equation588StrictNonemptyPredecessors NonemptyAt x).max'
    ((equation588StrictNonemptyPredecessors_nonempty_iff NonemptyAt x).2 existsBelow)

/-- The least nonempty index strictly above `x`. -/
def equation588NearestNonemptySuccessor (x : ι)
    (existsAbove : ∃ y, NonemptyAt y ∧ x < y) : ι :=
  (equation588StrictNonemptySuccessors NonemptyAt x).min'
    ((equation588StrictNonemptySuccessors_nonempty_iff NonemptyAt x).2 existsAbove)

theorem equation588NearestNonemptyPredecessor_spec (x : ι)
    (existsBelow : ∃ y, NonemptyAt y ∧ y < x) :
    NonemptyAt (equation588NearestNonemptyPredecessor NonemptyAt x existsBelow) ∧
      equation588NearestNonemptyPredecessor NonemptyAt x existsBelow < x ∧
      ∀ y, NonemptyAt y → y < x →
        y ≤ equation588NearestNonemptyPredecessor NonemptyAt x existsBelow := by
  have member := Finset.max'_mem (equation588StrictNonemptyPredecessors NonemptyAt x)
    ((equation588StrictNonemptyPredecessors_nonempty_iff NonemptyAt x).2 existsBelow)
  have decoded :
      NonemptyAt (equation588NearestNonemptyPredecessor NonemptyAt x existsBelow) ∧
        equation588NearestNonemptyPredecessor NonemptyAt x existsBelow < x := by
    simpa [equation588NearestNonemptyPredecessor, equation588StrictNonemptyPredecessors] using member
  refine ⟨decoded.1, decoded.2, ?_⟩
  intro y hy hyx
  apply Finset.le_max'
  simp [equation588StrictNonemptyPredecessors, hy, hyx]

theorem equation588NearestNonemptySuccessor_spec (x : ι)
    (existsAbove : ∃ y, NonemptyAt y ∧ x < y) :
    NonemptyAt (equation588NearestNonemptySuccessor NonemptyAt x existsAbove) ∧
      x < equation588NearestNonemptySuccessor NonemptyAt x existsAbove ∧
      ∀ y, NonemptyAt y → x < y →
        equation588NearestNonemptySuccessor NonemptyAt x existsAbove ≤ y := by
  have member := Finset.min'_mem (equation588StrictNonemptySuccessors NonemptyAt x)
    ((equation588StrictNonemptySuccessors_nonempty_iff NonemptyAt x).2 existsAbove)
  have decoded :
      NonemptyAt (equation588NearestNonemptySuccessor NonemptyAt x existsAbove) ∧
        x < equation588NearestNonemptySuccessor NonemptyAt x existsAbove := by
    simpa [equation588NearestNonemptySuccessor, equation588StrictNonemptySuccessors] using member
  refine ⟨decoded.1, decoded.2, ?_⟩
  intro y hy hxy
  apply Finset.min'_le
  simp [equation588StrictNonemptySuccessors, hy, hxy]

theorem equation588NearestNonemptyPredecessor_unique (x : ι)
    (existsBelow : ∃ y, NonemptyAt y ∧ y < x)
    (candidate : ι)
    (candidate_nonempty : NonemptyAt candidate)
    (candidate_lt : candidate < x)
    (candidate_greatest :
      ∀ y, NonemptyAt y → y < x → y ≤ candidate) :
    candidate = equation588NearestNonemptyPredecessor NonemptyAt x existsBelow := by
  apply le_antisymm
  · exact (equation588NearestNonemptyPredecessor_spec NonemptyAt x existsBelow).2.2
      candidate candidate_nonempty candidate_lt
  · exact candidate_greatest _
      (equation588NearestNonemptyPredecessor_spec NonemptyAt x existsBelow).1
      (equation588NearestNonemptyPredecessor_spec NonemptyAt x existsBelow).2.1

theorem equation588NearestNonemptySuccessor_unique (x : ι)
    (existsAbove : ∃ y, NonemptyAt y ∧ x < y)
    (candidate : ι)
    (candidate_nonempty : NonemptyAt candidate)
    (candidate_gt : x < candidate)
    (candidate_least :
      ∀ y, NonemptyAt y → x < y → candidate ≤ y) :
    candidate = equation588NearestNonemptySuccessor NonemptyAt x existsAbove := by
  apply le_antisymm
  · exact candidate_least _
      (equation588NearestNonemptySuccessor_spec NonemptyAt x existsAbove).1
      (equation588NearestNonemptySuccessor_spec NonemptyAt x existsAbove).2.1
  · exact (equation588NearestNonemptySuccessor_spec NonemptyAt x existsAbove).2.2
      candidate candidate_nonempty candidate_gt

/-- Two consecutive nonempty indices, with an empty strict interior. -/
structure Equation588MaximalEmptyGap where
  lower : ι
  upper : ι
  lower_lt_upper : lower < upper
  lower_nonempty : NonemptyAt lower
  upper_nonempty : NonemptyAt upper
  interior_empty : ∀ middle, lower < middle → middle < upper →
    ¬ NonemptyAt middle

/-- The nearest nonempty indices on both sides of an empty occurrence form a
maximal empty gap. -/
def equation588MaximalEmptyGapAround (x : ι) (x_empty : ¬ NonemptyAt x)
    (existsBelow : ∃ y, NonemptyAt y ∧ y < x)
    (existsAbove : ∃ y, NonemptyAt y ∧ x < y) :
    Equation588MaximalEmptyGap NonemptyAt where
  lower := equation588NearestNonemptyPredecessor NonemptyAt x existsBelow
  upper := equation588NearestNonemptySuccessor NonemptyAt x existsAbove
  lower_lt_upper :=
    (equation588NearestNonemptyPredecessor_spec NonemptyAt x existsBelow).2.1.trans
      (equation588NearestNonemptySuccessor_spec NonemptyAt x existsAbove).2.1
  lower_nonempty :=
    (equation588NearestNonemptyPredecessor_spec NonemptyAt x existsBelow).1
  upper_nonempty :=
    (equation588NearestNonemptySuccessor_spec NonemptyAt x existsAbove).1
  interior_empty := by
    intro middle hlower hupper hmiddle
    rcases lt_trichotomy middle x with hmx | rfl | hxm
    · have hmle :=
        (equation588NearestNonemptyPredecessor_spec NonemptyAt x existsBelow).2.2
          middle hmiddle hmx
      exact (not_le_of_gt hlower) hmle
    · exact x_empty hmiddle
    · have hle :=
        (equation588NearestNonemptySuccessor_spec NonemptyAt x existsAbove).2.2
          middle hmiddle hxm
      exact (not_le_of_gt hupper) hle

@[simp] theorem equation588MaximalEmptyGapAround_lower (x : ι)
    (x_empty : ¬ NonemptyAt x)
    (existsBelow : ∃ y, NonemptyAt y ∧ y < x)
    (existsAbove : ∃ y, NonemptyAt y ∧ x < y) :
    (equation588MaximalEmptyGapAround NonemptyAt x x_empty existsBelow existsAbove).lower =
      equation588NearestNonemptyPredecessor NonemptyAt x existsBelow :=
  rfl

@[simp] theorem equation588MaximalEmptyGapAround_upper (x : ι)
    (x_empty : ¬ NonemptyAt x)
    (existsBelow : ∃ y, NonemptyAt y ∧ y < x)
    (existsAbove : ∃ y, NonemptyAt y ∧ x < y) :
    (equation588MaximalEmptyGapAround NonemptyAt x x_empty existsBelow existsAbove).upper =
      equation588NearestNonemptySuccessor NonemptyAt x existsAbove :=
  rfl

omit [Fintype ι] [DecidablePred NonemptyAt] in
/-- A maximal gap containing a fixed occurrence has unique endpoints. -/
theorem equation588MaximalEmptyGap_endpoints_unique_around (x : ι)
    (first second : Equation588MaximalEmptyGap NonemptyAt)
    (first_contains : first.lower < x ∧ x < first.upper)
    (second_contains : second.lower < x ∧ x < second.upper) :
    first.lower = second.lower ∧ first.upper = second.upper := by
  constructor
  · apply le_antisymm
    · by_contra h
      have hlt : second.lower < first.lower := lt_of_not_ge h
      exact second.interior_empty first.lower hlt
        (first_contains.1.trans second_contains.2) first.lower_nonempty
    · by_contra h
      have hlt : first.lower < second.lower := lt_of_not_ge h
      exact first.interior_empty second.lower hlt
        (second_contains.1.trans first_contains.2) second.lower_nonempty
  · apply le_antisymm
    · by_contra h
      have hlt : second.upper < first.upper := lt_of_not_ge h
      exact first.interior_empty second.upper
        (first_contains.1.trans second_contains.2) hlt second.upper_nonempty
    · by_contra h
      have hlt : first.upper < second.upper := lt_of_not_ge h
      exact second.interior_empty first.upper
        (second_contains.1.trans first_contains.2) hlt first.upper_nonempty

/-- An empty index strictly before the first nonempty index. -/
structure Equation588EmptyPrefix (x : ι) where
  upper : ι
  x_lt_upper : x < upper
  upper_nonempty : NonemptyAt upper
  no_nonempty_before : ∀ y, y < upper → ¬ NonemptyAt y

/-- An empty index strictly after the last nonempty index. -/
structure Equation588EmptySuffix (x : ι) where
  lower : ι
  lower_lt_x : lower < x
  lower_nonempty : NonemptyAt lower
  no_nonempty_after : ∀ y, lower < y → ¬ NonemptyAt y

omit [Fintype ι] [DecidablePred NonemptyAt] in
/-- The first nonempty endpoint assigned to a prefix occurrence is unique. -/
theorem equation588EmptyPrefix_upper_unique (x : ι)
    (first second : Equation588EmptyPrefix NonemptyAt x) :
    first.upper = second.upper := by
  apply le_antisymm
  · by_contra h
    have hlt : second.upper < first.upper := lt_of_not_ge h
    exact first.no_nonempty_before second.upper hlt second.upper_nonempty
  · by_contra h
    have hlt : first.upper < second.upper := lt_of_not_ge h
    exact second.no_nonempty_before first.upper hlt first.upper_nonempty

omit [Fintype ι] [DecidablePred NonemptyAt] in
/-- The last nonempty endpoint assigned to a suffix occurrence is unique. -/
theorem equation588EmptySuffix_lower_unique (x : ι)
    (first second : Equation588EmptySuffix NonemptyAt x) :
    first.lower = second.lower := by
  apply le_antisymm
  · by_contra h
    have hlt : second.lower < first.lower := lt_of_not_ge h
    exact second.no_nonempty_after first.lower hlt first.lower_nonempty
  · by_contra h
    have hlt : first.lower < second.lower := lt_of_not_ge h
    exact first.no_nonempty_after second.lower hlt second.lower_nonempty

/-- The four exact regions in which an empty occurrence can lie. -/
inductive Equation588EmptyRunRegion (x : ι) : Type _
  | allEmpty (all_empty : ∀ y, ¬ NonemptyAt y)
  | beforeFirst (data : Equation588EmptyPrefix NonemptyAt x)
  | between (data : Equation588MaximalEmptyGap NonemptyAt)
      (lower_lt_x : data.lower < x) (x_lt_upper : x < data.upper)
  | afterLast (data : Equation588EmptySuffix NonemptyAt x)

omit [Fintype ι] [DecidablePred NonemptyAt] in
/-- Region classification is unique: its endpoint data and its branch are
forced by the fixed occurrence index. -/
instance equation588EmptyRunRegionSubsingleton (x : ι) :
    Subsingleton (Equation588EmptyRunRegion NonemptyAt x) where
  allEq first second := by
    cases first with
    | allEmpty firstAll =>
        cases second with
        | allEmpty secondAll => rfl
        | beforeFirst secondPrefix =>
            exact False.elim
              (firstAll secondPrefix.upper secondPrefix.upper_nonempty)
        | between secondGap secondLower secondUpper =>
            exact False.elim
              (firstAll secondGap.lower secondGap.lower_nonempty)
        | afterLast secondSuffix =>
            exact False.elim
              (firstAll secondSuffix.lower secondSuffix.lower_nonempty)
    | beforeFirst firstPrefix =>
        cases second with
        | allEmpty secondAll =>
            exact False.elim
              (secondAll firstPrefix.upper firstPrefix.upper_nonempty)
        | beforeFirst secondPrefix =>
            have upperEqual := equation588EmptyPrefix_upper_unique NonemptyAt x
              firstPrefix secondPrefix
            rcases firstPrefix with ⟨firstUpper, firstLt,
              firstNonempty, firstNo⟩
            rcases secondPrefix with ⟨secondUpper, secondLt,
              secondNonempty, secondNo⟩
            change firstUpper = secondUpper at upperEqual
            subst secondUpper
            rfl
        | between secondGap secondLower secondUpper =>
            exact False.elim (firstPrefix.no_nonempty_before secondGap.lower
              (secondLower.trans firstPrefix.x_lt_upper)
              secondGap.lower_nonempty)
        | afterLast secondSuffix =>
            exact False.elim (firstPrefix.no_nonempty_before secondSuffix.lower
              (secondSuffix.lower_lt_x.trans firstPrefix.x_lt_upper)
              secondSuffix.lower_nonempty)
    | between firstGap firstLower firstUpper =>
        cases second with
        | allEmpty secondAll =>
            exact False.elim
              (secondAll firstGap.lower firstGap.lower_nonempty)
        | beforeFirst secondPrefix =>
            exact False.elim (secondPrefix.no_nonempty_before firstGap.lower
              (firstLower.trans secondPrefix.x_lt_upper)
              firstGap.lower_nonempty)
        | between secondGap secondLower secondUpper =>
            have endpoints := equation588MaximalEmptyGap_endpoints_unique_around
              NonemptyAt x firstGap secondGap
              ⟨firstLower, firstUpper⟩ ⟨secondLower, secondUpper⟩
            rcases firstGap with ⟨firstLowerIndex, firstUpperIndex,
              firstOrder, firstLowerNonempty, firstUpperNonempty,
              firstInterior⟩
            rcases secondGap with ⟨secondLowerIndex, secondUpperIndex,
              secondOrder, secondLowerNonempty, secondUpperNonempty,
              secondInterior⟩
            change firstLowerIndex = secondLowerIndex ∧
              firstUpperIndex = secondUpperIndex at endpoints
            rcases endpoints with ⟨rfl, rfl⟩
            rfl
        | afterLast secondSuffix =>
            exact False.elim (secondSuffix.no_nonempty_after firstGap.upper
              (secondSuffix.lower_lt_x.trans firstUpper)
              firstGap.upper_nonempty)
    | afterLast firstSuffix =>
        cases second with
        | allEmpty secondAll =>
            exact False.elim
              (secondAll firstSuffix.lower firstSuffix.lower_nonempty)
        | beforeFirst secondPrefix =>
            exact False.elim (firstSuffix.no_nonempty_after secondPrefix.upper
              (firstSuffix.lower_lt_x.trans secondPrefix.x_lt_upper)
              secondPrefix.upper_nonempty)
        | between secondGap secondLower secondUpper =>
            exact False.elim (firstSuffix.no_nonempty_after secondGap.upper
              (firstSuffix.lower_lt_x.trans secondUpper)
              secondGap.upper_nonempty)
        | afterLast secondSuffix =>
            have lowerEqual := equation588EmptySuffix_lower_unique NonemptyAt x
              firstSuffix secondSuffix
            rcases firstSuffix with ⟨firstLower, firstLt,
              firstNonempty, firstNo⟩
            rcases secondSuffix with ⟨secondLower, secondLt,
              secondNonempty, secondNo⟩
            change firstLower = secondLower at lowerEqual
            subst secondLower
            rfl

omit [LinearOrder ι] in
theorem equation588AllEmpty_or_exists_nonempty :
    (∀ x, ¬ NonemptyAt x) ∨ ∃ x, NonemptyAt x := by
  by_cases existsNonempty : ∃ x, NonemptyAt x
  · exact Or.inr existsNonempty
  · exact Or.inl fun x hx => existsNonempty ⟨x, hx⟩

/-- Exact coverage: every empty occurrence lies in exactly the all-empty,
prefix, maximal-gap, or suffix branch. -/
def equation588EmptyRunRegionOf (x : ι) (x_empty : ¬ NonemptyAt x) :
    Equation588EmptyRunRegion NonemptyAt x := by
  by_cases existsAny : ∃ y, NonemptyAt y
  · by_cases existsBelow : ∃ y, NonemptyAt y ∧ y < x
    · by_cases existsAbove : ∃ y, NonemptyAt y ∧ x < y
      · exact .between
          (equation588MaximalEmptyGapAround NonemptyAt x x_empty existsBelow existsAbove)
          (equation588NearestNonemptyPredecessor_spec NonemptyAt x existsBelow).2.1
          (equation588NearestNonemptySuccessor_spec NonemptyAt x existsAbove).2.1
      · let lower := equation588NearestNonemptyPredecessor NonemptyAt x existsBelow
        exact .afterLast
          { lower := lower
            lower_lt_x :=
              (equation588NearestNonemptyPredecessor_spec NonemptyAt x existsBelow).2.1
            lower_nonempty :=
              (equation588NearestNonemptyPredecessor_spec NonemptyAt x existsBelow).1
            no_nonempty_after := by
              intro y hly hy
              rcases lt_or_ge y x with hyx | hxy
              · have yle :=
                  (equation588NearestNonemptyPredecessor_spec NonemptyAt x existsBelow).2.2
                    y hy hyx
                exact (not_le_of_gt hly) yle
              · rcases hxy.eq_or_lt with rfl | hxy
                · exact x_empty hy
                · exact existsAbove ⟨y, hy, hxy⟩ }
    · have existsAbove : ∃ y, NonemptyAt y ∧ x < y := by
        rcases existsAny with ⟨y, hy⟩
        rcases lt_trichotomy y x with hyx | rfl | hxy
        · exact False.elim (existsBelow ⟨y, hy, hyx⟩)
        · exact False.elim (x_empty hy)
        · exact ⟨y, hy, hxy⟩
      let upper := equation588NearestNonemptySuccessor NonemptyAt x existsAbove
      exact .beforeFirst
        { upper := upper
          x_lt_upper :=
            (equation588NearestNonemptySuccessor_spec NonemptyAt x existsAbove).2.1
          upper_nonempty :=
            (equation588NearestNonemptySuccessor_spec NonemptyAt x existsAbove).1
          no_nonempty_before := by
            intro y hyu hy
            rcases lt_or_ge y x with hyx | hxy
            · exact existsBelow ⟨y, hy, hyx⟩
            · rcases hxy.eq_or_lt with rfl | hxy
              · exact x_empty hy
              · have ule :=
                  (equation588NearestNonemptySuccessor_spec NonemptyAt x existsAbove).2.2
                    y hy hxy
                exact (not_le_of_gt hyu) ule }
  · exact .allEmpty fun y hy => existsAny ⟨y, hy⟩

/-- Existence and uniqueness of the complete empty-occurrence
classification. -/
theorem equation588ExistsUnique_emptyRunRegion (x : ι) (x_empty : ¬ NonemptyAt x) :
    ∃! _ : Equation588EmptyRunRegion NonemptyAt x, True :=
  ⟨equation588EmptyRunRegionOf NonemptyAt x x_empty, True.intro,
    fun candidate _ => Subsingleton.elim candidate _⟩

/-- Logical coverage form, convenient when no implementation region type
should enter a theorem statement. -/
theorem equation588EmptyIndex_region_coverage (x : ι) (x_empty : ¬ NonemptyAt x) :
    (∀ y, ¬ NonemptyAt y) ∨
      Nonempty (Equation588EmptyPrefix NonemptyAt x) ∨
      (∃ gap : Equation588MaximalEmptyGap NonemptyAt,
        gap.lower < x ∧ x < gap.upper) ∨
      Nonempty (Equation588EmptySuffix NonemptyAt x) := by
  cases equation588EmptyRunRegionOf NonemptyAt x x_empty with
  | allEmpty h => exact Or.inl h
  | beforeFirst data => exact Or.inr (Or.inl ⟨data⟩)
  | between data hl hu => exact Or.inr (Or.inr (Or.inl ⟨data, hl, hu⟩))
  | afterLast data => exact Or.inr (Or.inr (Or.inr ⟨data⟩))

omit [Fintype ι] [LinearOrder ι] [DecidablePred NonemptyAt] in
/-- The all-empty branch is equivalent to absence of a nonempty witness. -/
theorem equation588AllEmpty_iff_not_exists_nonempty :
    (∀ x, ¬ NonemptyAt x) ↔ ¬ ∃ x, NonemptyAt x := by
  constructor
  · intro hall hexists
    rcases hexists with ⟨x, hx⟩
    exact hall x hx
  · intro h x hx
    exact h ⟨x, hx⟩

/-- Edge-index coverage is obtained pointwise from occurrence coverage; no
cardinality identity is used. -/
inductive Equation588OrderedOccurrenceRegion (x : ι) : Type _
  | retained (nonempty : NonemptyAt x)
  | emptyCase (empty : ¬ NonemptyAt x) (region : Equation588EmptyRunRegion NonemptyAt x)

/-- Total occurrence coverage, including the literal retained-nonempty case. -/
def equation588OrderedOccurrenceRegionOf (x : ι) :
    Equation588OrderedOccurrenceRegion NonemptyAt x :=
  if nonempty : NonemptyAt x then
    .retained nonempty
  else
    .emptyCase nonempty (equation588EmptyRunRegionOf NonemptyAt x nonempty)

/-- Logical total coverage for each occurrence. -/
theorem equation588Occurrence_region_coverage (x : ι) :
    NonemptyAt x ∨
      (¬ NonemptyAt x ∧
        ((∀ y, ¬ NonemptyAt y) ∨
          Nonempty (Equation588EmptyPrefix NonemptyAt x) ∨
          (∃ gap : Equation588MaximalEmptyGap NonemptyAt,
            gap.lower < x ∧ x < gap.upper) ∨
          Nonempty (Equation588EmptySuffix NonemptyAt x))) := by
  by_cases nonempty : NonemptyAt x
  · exact Or.inl nonempty
  · exact Or.inr ⟨nonempty,
      equation588EmptyIndex_region_coverage NonemptyAt x nonempty⟩

/-- Pointwise exact coverage for a dependent family of literal source edges. -/
def equation588IndexedEdgeRegionOf (Edge : ι → Type*) (edge : Sigma Edge) :
    Equation588OrderedOccurrenceRegion NonemptyAt edge.1 :=
  equation588OrderedOccurrenceRegionOf NonemptyAt edge.1

/-- Logical coverage specialized to every literal edge in a dependent
occurrence-indexed edge family. -/
theorem equation588IndexedEdge_region_coverage (Edge : ι → Type*)
    (edge : Sigma Edge) :
    NonemptyAt edge.1 ∨
      (¬ NonemptyAt edge.1 ∧
        ((∀ y, ¬ NonemptyAt y) ∨
          Nonempty (Equation588EmptyPrefix NonemptyAt edge.1) ∨
          (∃ gap : Equation588MaximalEmptyGap NonemptyAt,
            gap.lower < edge.1 ∧ edge.1 < gap.upper) ∨
          Nonempty (Equation588EmptySuffix NonemptyAt edge.1))) :=
  equation588Occurrence_region_coverage NonemptyAt edge.1

end

/-! ## Exact equation-(5.88) occurrence-index specialization -/

open Boltzmann.Molecule

/-- A pushout-line occurrence index is nonempty exactly when the literal
source occurrence obtained through the established equivalence is not the
one-edge empty surrogate.  This definition does not identify the two
carriers definitionally. -/
def Equation588PushoutLineOccurrenceIndexIsNonempty
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (owner : Equation588PushoutLine sequence)
    (index : Equation588PushoutLineOccurrenceIndex sequence owner) : Prop :=
  ¬ Equation588PushoutLineOccurrenceIsEmpty
    ((equation588PushoutLineOccurrenceEquivIndex sequence owner).symm index)

/-- The occurrence-index carrier is finite.  Its `Fintype` implementation is
chosen from the exact `Finite` instance and is never used as a definitional
identification with the occurrence carrier. -/
noncomputable instance equation588PushoutLineOccurrenceIndexFintype
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (owner : Equation588PushoutLine sequence) :
    Fintype (Equation588PushoutLineOccurrenceIndex sequence owner) :=
  Fintype.ofFinite _

/-- The exact index-nonemptiness predicate is decidable after unfolding the
literal source edge form. -/
noncomputable instance
    equation588PushoutLineOccurrenceIndexIsNonemptyDecidable
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (owner : Equation588PushoutLine sequence) :
    DecidablePred
      (Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner) :=
  fun index => by
    unfold Equation588PushoutLineOccurrenceIndexIsNonempty
    unfold Equation588PushoutLineOccurrenceIsEmpty
    infer_instance

/-- The generic empty-run region at one exact occurrence index. -/
abbrev Equation588PushoutLineOccurrenceIndexEmptyRunRegion
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (owner : Equation588PushoutLine sequence)
    (index : Equation588PushoutLineOccurrenceIndex sequence owner) :=
  Equation588EmptyRunRegion
    (Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner) index

/-- Exact classification of an empty occurrence index into the all-empty,
prefix, maximal-gap, or suffix branch. -/
noncomputable def equation588PushoutLineOccurrenceIndexEmptyRunRegionOf
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (owner : Equation588PushoutLine sequence)
    (index : Equation588PushoutLineOccurrenceIndex sequence owner)
    (empty :
      ¬ Equation588PushoutLineOccurrenceIndexIsNonempty
        sequence owner index) :
    Equation588PushoutLineOccurrenceIndexEmptyRunRegion sequence owner index :=
  equation588EmptyRunRegionOf
    (Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner)
    index empty

/-- Total retained-nonempty or empty-run region at one exact occurrence
index. -/
abbrev Equation588PushoutLineOccurrenceIndexRegion
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (owner : Equation588PushoutLine sequence)
    (index : Equation588PushoutLineOccurrenceIndex sequence owner) :=
  Equation588OrderedOccurrenceRegion
    (Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner) index

/-- Total exact region assignment for every occurrence index. -/
noncomputable def equation588PushoutLineOccurrenceIndexRegionOf
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (owner : Equation588PushoutLine sequence)
    (index : Equation588PushoutLineOccurrenceIndex sequence owner) :
    Equation588PushoutLineOccurrenceIndexRegion sequence owner index :=
  equation588OrderedOccurrenceRegionOf
    (Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner) index

/-- Logical coverage of every exact occurrence index.  The four empty
branches are mutually unique through
`equation588EmptyRunRegionSubsingleton`. -/
theorem equation588PushoutLineOccurrenceIndex_region_coverage
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (owner : Equation588PushoutLine sequence)
    (index : Equation588PushoutLineOccurrenceIndex sequence owner) :
    Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner index ∨
      (¬ Equation588PushoutLineOccurrenceIndexIsNonempty
          sequence owner index ∧
        ((∀ other, ¬ Equation588PushoutLineOccurrenceIndexIsNonempty
            sequence owner other) ∨
          Nonempty (Equation588EmptyPrefix
            (Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner)
            index) ∨
          (∃ gap : Equation588MaximalEmptyGap
              (Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner),
            gap.lower < index ∧ index < gap.upper) ∨
          Nonempty (Equation588EmptySuffix
            (Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner)
            index))) :=
  equation588Occurrence_region_coverage
    (Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner) index

/-- Exact all-empty bridge across the occurrence/index equivalence. -/
theorem equation588PushoutLineAllOccurrencesEmpty_iff_index_allEmpty
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (owner : Equation588PushoutLine sequence) :
    Equation588PushoutLineAllOccurrencesEmpty sequence owner ↔
      ∀ index : Equation588PushoutLineOccurrenceIndex sequence owner,
        ¬ Equation588PushoutLineOccurrenceIndexIsNonempty
          sequence owner index := by
  constructor
  · intro allEmpty index indexNonempty
    exact indexNonempty (allEmpty
      ((equation588PushoutLineOccurrenceEquivIndex sequence owner).symm index))
  · intro indexAllEmpty occurrence
    by_contra occurrenceNonempty
    apply indexAllEmpty
      (equation588PushoutLineOccurrenceEquivIndex sequence owner occurrence)
    unfold Equation588PushoutLineOccurrenceIndexIsNonempty
    simpa using occurrenceNonempty

/-! ## Explicit maximal-gap representation bridge -/

/-- The inverse occurrence/index bridge preserves the literal piece index.
This is a theorem about the established equivalence, not a definitional
identification of the carriers. -/
@[simp] theorem equation588PushoutLineOccurrenceEquivIndex_symm_piece
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (owner : Equation588PushoutLine sequence)
    (index : Equation588PushoutLineOccurrenceIndex sequence owner) :
    ((equation588PushoutLineOccurrenceEquivIndex sequence owner).symm
      index).1.1 = index.1 := by
  symm
  simpa using equation588PushoutLineOccurrenceEquivIndex_piece
    sequence owner
      ((equation588PushoutLineOccurrenceEquivIndex sequence owner).symm index)

/-- Transport a generic maximal gap on exact occurrence indices back to the
existing occurrence-carrier compression.  Both endpoint occurrences are
obtained only through the explicit inverse equivalence. -/
noncomputable def equation588MaximalEmptyGapToCompression
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (owner : Equation588PushoutLine sequence)
    (gap : Equation588MaximalEmptyGap
      (Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner)) :
    Equation588MaximalEmptyRunCompression sequence owner where
  lower :=
    (equation588PushoutLineOccurrenceEquivIndex sequence owner).symm gap.lower
  upper :=
    (equation588PushoutLineOccurrenceEquivIndex sequence owner).symm gap.upper
  lower_lt_upper := by
    rw [equation588PushoutLineOccurrenceEquivIndex_symm_piece,
      equation588PushoutLineOccurrenceEquivIndex_symm_piece]
    have gapOrder := gap.lower_lt_upper
    change gap.lower.1.1 < gap.upper.1.1 at gapOrder
    exact gapOrder
  lower_nonempty := gap.lower_nonempty
  upper_nonempty := gap.upper_nonempty
  interior_empty := by
    intro middle lower_lt_middle middle_lt_upper
    have lowerIndex_lt_middle :
        gap.lower <
          equation588PushoutLineOccurrenceEquivIndex sequence owner middle := by
      change gap.lower.1.1 <
        (equation588PushoutLineOccurrenceEquivIndex
          sequence owner middle).1.1
      rw [equation588PushoutLineOccurrenceEquivIndex_piece]
      change
        (((equation588PushoutLineOccurrenceEquivIndex sequence owner).symm
          gap.lower).1.1).1 < middle.1.1.1 at lower_lt_middle
      rw [equation588PushoutLineOccurrenceEquivIndex_symm_piece]
        at lower_lt_middle
      exact lower_lt_middle
    have middleIndex_lt_upper :
        equation588PushoutLineOccurrenceEquivIndex sequence owner middle <
          gap.upper := by
      change
        (equation588PushoutLineOccurrenceEquivIndex
          sequence owner middle).1.1 < gap.upper.1.1
      rw [equation588PushoutLineOccurrenceEquivIndex_piece]
      change middle.1.1.1 <
        (((equation588PushoutLineOccurrenceEquivIndex sequence owner).symm
          gap.upper).1.1).1 at middle_lt_upper
      rw [equation588PushoutLineOccurrenceEquivIndex_symm_piece]
        at middle_lt_upper
      exact middle_lt_upper
    have middleIndexEmpty := gap.interior_empty
      (equation588PushoutLineOccurrenceEquivIndex sequence owner middle)
      lowerIndex_lt_middle middleIndex_lt_upper
    by_contra middleNonempty
    apply middleIndexEmpty
    unfold Equation588PushoutLineOccurrenceIndexIsNonempty
    simpa using middleNonempty

@[simp] theorem equation588MaximalEmptyGapToCompression_lower
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (owner : Equation588PushoutLine sequence)
    (gap : Equation588MaximalEmptyGap
      (Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner)) :
    (equation588MaximalEmptyGapToCompression sequence owner gap).lower =
      (equation588PushoutLineOccurrenceEquivIndex sequence owner).symm
        gap.lower :=
  rfl

@[simp] theorem equation588MaximalEmptyGapToCompression_upper
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (owner : Equation588PushoutLine sequence)
    (gap : Equation588MaximalEmptyGap
      (Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner)) :
    (equation588MaximalEmptyGapToCompression sequence owner gap).upper =
      (equation588PushoutLineOccurrenceEquivIndex sequence owner).symm
        gap.upper :=
  rfl

@[simp] theorem equation588MaximalEmptyGapToCompression_lower_index
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (owner : Equation588PushoutLine sequence)
    (gap : Equation588MaximalEmptyGap
      (Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner)) :
    equation588PushoutLineOccurrenceEquivIndex sequence owner
        (equation588MaximalEmptyGapToCompression sequence owner gap).lower =
      gap.lower := by
  simp

@[simp] theorem equation588MaximalEmptyGapToCompression_upper_index
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (owner : Equation588PushoutLine sequence)
    (gap : Equation588MaximalEmptyGap
      (Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner)) :
    equation588PushoutLineOccurrenceEquivIndex sequence owner
        (equation588MaximalEmptyGapToCompression sequence owner gap).upper =
      gap.upper := by
  simp

/-- Two generic maximal gaps are equal once both exact endpoints are equal;
all remaining fields are propositions. -/
theorem equation588MaximalEmptyGap_ext
    {ι : Type*} [LinearOrder ι] (NonemptyAt : ι → Prop)
    (first second : Equation588MaximalEmptyGap NonemptyAt)
    (lower_eq : first.lower = second.lower)
    (upper_eq : first.upper = second.upper) :
    first = second := by
  rcases first with ⟨firstLower, firstUpper, firstOrder,
    firstLowerNonempty, firstUpperNonempty, firstInterior⟩
  rcases second with ⟨secondLower, secondUpper, secondOrder,
    secondLowerNonempty, secondUpperNonempty, secondInterior⟩
  change firstLower = secondLower at lower_eq
  change firstUpper = secondUpper at upper_eq
  subst secondLower
  subst secondUpper
  rfl

/-- A nonempty lower endpoint with any later nonempty witness determines the
gap ending at its nearest nonempty successor.  This construction includes
the adjacent-nonempty case, whose strict interior is empty vacuously. -/
def equation588MaximalEmptyGapFromNonemptyLower
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    (NonemptyAt : ι → Prop) [DecidablePred NonemptyAt]
    (lower : ι) (lower_nonempty : NonemptyAt lower)
    (existsAbove : ∃ upper, NonemptyAt upper ∧ lower < upper) :
    Equation588MaximalEmptyGap NonemptyAt where
  lower := lower
  upper := equation588NearestNonemptySuccessor
    NonemptyAt lower existsAbove
  lower_lt_upper :=
    (equation588NearestNonemptySuccessor_spec
      NonemptyAt lower existsAbove).2.1
  lower_nonempty := lower_nonempty
  upper_nonempty :=
    (equation588NearestNonemptySuccessor_spec
      NonemptyAt lower existsAbove).1
  interior_empty := by
    intro middle lower_lt_middle middle_lt_upper middle_nonempty
    have upper_le_middle :=
      (equation588NearestNonemptySuccessor_spec
        NonemptyAt lower existsAbove).2.2
        middle middle_nonempty lower_lt_middle
    exact (not_le_of_gt middle_lt_upper) upper_le_middle

/-- A nonempty upper endpoint with any earlier nonempty witness determines
the gap starting at its nearest nonempty predecessor. -/
def equation588MaximalEmptyGapFromNonemptyUpper
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    (NonemptyAt : ι → Prop) [DecidablePred NonemptyAt]
    (upper : ι) (upper_nonempty : NonemptyAt upper)
    (existsBelow : ∃ lower, NonemptyAt lower ∧ lower < upper) :
    Equation588MaximalEmptyGap NonemptyAt where
  lower := equation588NearestNonemptyPredecessor
    NonemptyAt upper existsBelow
  upper := upper
  lower_lt_upper :=
    (equation588NearestNonemptyPredecessor_spec
      NonemptyAt upper existsBelow).2.1
  lower_nonempty :=
    (equation588NearestNonemptyPredecessor_spec
      NonemptyAt upper existsBelow).1
  upper_nonempty := upper_nonempty
  interior_empty := by
    intro middle lower_lt_middle middle_lt_upper middle_nonempty
    have middle_le_lower :=
      (equation588NearestNonemptyPredecessor_spec
        NonemptyAt upper existsBelow).2.2
        middle middle_nonempty middle_lt_upper
    exact (not_le_of_gt lower_lt_middle) middle_le_lower

@[simp] theorem equation588MaximalEmptyGapFromNonemptyLower_lower
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    (NonemptyAt : ι → Prop) [DecidablePred NonemptyAt]
    (lower : ι) (lower_nonempty : NonemptyAt lower)
    (existsAbove : ∃ upper, NonemptyAt upper ∧ lower < upper) :
    (equation588MaximalEmptyGapFromNonemptyLower
      NonemptyAt lower lower_nonempty existsAbove).lower = lower :=
  rfl

@[simp] theorem equation588MaximalEmptyGapFromNonemptyUpper_upper
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    (NonemptyAt : ι → Prop) [DecidablePred NonemptyAt]
    (upper : ι) (upper_nonempty : NonemptyAt upper)
    (existsBelow : ∃ lower, NonemptyAt lower ∧ lower < upper) :
    (equation588MaximalEmptyGapFromNonemptyUpper
      NonemptyAt upper upper_nonempty existsBelow).upper = upper :=
  rfl

/-- Two maximal gaps with the same lower endpoint have the same upper
endpoint, including when the endpoints are adjacent. -/
theorem equation588MaximalEmptyGap_upper_unique_of_lower_eq
    {ι : Type*} [LinearOrder ι] (NonemptyAt : ι → Prop)
    (first second : Equation588MaximalEmptyGap NonemptyAt)
    (lower_eq : first.lower = second.lower) :
    first.upper = second.upper := by
  apply le_antisymm
  · by_contra not_le
    have second_lt_first : second.upper < first.upper := lt_of_not_ge not_le
    have firstLower_lt_secondUpper : first.lower < second.upper := by
      rw [lower_eq]
      exact second.lower_lt_upper
    exact first.interior_empty second.upper
      firstLower_lt_secondUpper second_lt_first second.upper_nonempty
  · by_contra not_le
    have first_lt_second : first.upper < second.upper := lt_of_not_ge not_le
    have secondLower_lt_firstUpper : second.lower < first.upper := by
      rw [← lower_eq]
      exact first.lower_lt_upper
    exact second.interior_empty first.upper
      secondLower_lt_firstUpper first_lt_second first.upper_nonempty

/-- Two maximal gaps with the same upper endpoint have the same lower
endpoint. -/
theorem equation588MaximalEmptyGap_lower_unique_of_upper_eq
    {ι : Type*} [LinearOrder ι] (NonemptyAt : ι → Prop)
    (first second : Equation588MaximalEmptyGap NonemptyAt)
    (upper_eq : first.upper = second.upper) :
    first.lower = second.lower := by
  apply le_antisymm
  · by_contra not_le
    have second_lt_first : second.lower < first.lower := lt_of_not_ge not_le
    have firstLower_lt_secondUpper : first.lower < second.upper := by
      rw [← upper_eq]
      exact first.lower_lt_upper
    exact second.interior_empty first.lower
      second_lt_first firstLower_lt_secondUpper first.lower_nonempty
  · by_contra not_le
    have first_lt_second : first.lower < second.lower := lt_of_not_ge not_le
    have secondLower_lt_firstUpper : second.lower < first.upper := by
      rw [upper_eq]
      exact second.lower_lt_upper
    exact first.interior_empty second.lower
      first_lt_second secondLower_lt_firstUpper second.lower_nonempty

/-- A maximal gap is unique once its lower endpoint is fixed. -/
theorem equation588MaximalEmptyGap_unique_of_lower_eq
    {ι : Type*} [LinearOrder ι] (NonemptyAt : ι → Prop)
    (first second : Equation588MaximalEmptyGap NonemptyAt)
    (lower_eq : first.lower = second.lower) :
    first = second :=
  equation588MaximalEmptyGap_ext NonemptyAt first second lower_eq
    (equation588MaximalEmptyGap_upper_unique_of_lower_eq
      NonemptyAt first second lower_eq)

/-- A maximal gap is unique once its upper endpoint is fixed. -/
theorem equation588MaximalEmptyGap_unique_of_upper_eq
    {ι : Type*} [LinearOrder ι] (NonemptyAt : ι → Prop)
    (first second : Equation588MaximalEmptyGap NonemptyAt)
    (upper_eq : first.upper = second.upper) :
    first = second :=
  equation588MaximalEmptyGap_ext NonemptyAt first second
    (equation588MaximalEmptyGap_lower_unique_of_upper_eq
      NonemptyAt first second upper_eq) upper_eq

/-- Two existing occurrence-carrier compressions are equal once both literal
endpoint occurrences are equal. -/
theorem equation588MaximalEmptyRunCompression_ext
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    {owner : Equation588PushoutLine sequence}
    (first second : Equation588MaximalEmptyRunCompression sequence owner)
    (lower_eq : first.lower = second.lower)
    (upper_eq : first.upper = second.upper) :
    first = second := by
  rcases first with ⟨firstLower, firstUpper, firstOrder,
    firstLowerNonempty, firstUpperNonempty, firstInterior⟩
  rcases second with ⟨secondLower, secondUpper, secondOrder,
    secondLowerNonempty, secondUpperNonempty, secondInterior⟩
  change firstLower = secondLower at lower_eq
  change firstUpper = secondUpper at upper_eq
  subst secondLower
  subst secondUpper
  rfl

/-- Transport an existing occurrence-carrier compression to its exact
generic occurrence-index maximal gap. -/
noncomputable def equation588CompressionToMaximalEmptyGap
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (owner : Equation588PushoutLine sequence)
    (run : Equation588MaximalEmptyRunCompression sequence owner) :
    Equation588MaximalEmptyGap
      (Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner) where
  lower := equation588PushoutLineOccurrenceEquivIndex
    sequence owner run.lower
  upper := equation588PushoutLineOccurrenceEquivIndex
    sequence owner run.upper
  lower_lt_upper := by
    change
      (equation588PushoutLineOccurrenceEquivIndex
        sequence owner run.lower).1.1 <
      (equation588PushoutLineOccurrenceEquivIndex
        sequence owner run.upper).1.1
    rw [equation588PushoutLineOccurrenceEquivIndex_piece,
      equation588PushoutLineOccurrenceEquivIndex_piece]
    exact run.lower_lt_upper
  lower_nonempty := by
    unfold Equation588PushoutLineOccurrenceIndexIsNonempty
    simpa using run.lower_nonempty
  upper_nonempty := by
    unfold Equation588PushoutLineOccurrenceIndexIsNonempty
    simpa using run.upper_nonempty
  interior_empty := by
    intro middle lower_lt_middle middle_lt_upper middleNonempty
    have lowerOccurrence_lt_middle :
        run.lower.1.1.1 <
          (((equation588PushoutLineOccurrenceEquivIndex sequence owner).symm
            middle).1.1).1 := by
      have lowerOrder := lower_lt_middle
      change
        (equation588PushoutLineOccurrenceEquivIndex
          sequence owner run.lower).1.1 < middle.1.1 at lowerOrder
      rw [equation588PushoutLineOccurrenceEquivIndex_piece] at lowerOrder
      rw [equation588PushoutLineOccurrenceEquivIndex_symm_piece]
      exact lowerOrder
    have middle_lt_upperOccurrence :
        (((equation588PushoutLineOccurrenceEquivIndex sequence owner).symm
          middle).1.1).1 < run.upper.1.1.1 := by
      have upperOrder := middle_lt_upper
      change middle.1.1 <
        (equation588PushoutLineOccurrenceEquivIndex
          sequence owner run.upper).1.1 at upperOrder
      rw [equation588PushoutLineOccurrenceEquivIndex_piece] at upperOrder
      rw [equation588PushoutLineOccurrenceEquivIndex_symm_piece]
      exact upperOrder
    apply middleNonempty
    exact run.interior_empty
      ((equation588PushoutLineOccurrenceEquivIndex sequence owner).symm middle)
      lowerOccurrence_lt_middle middle_lt_upperOccurrence

@[simp] theorem equation588CompressionToMaximalEmptyGap_lower
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (owner : Equation588PushoutLine sequence)
    (run : Equation588MaximalEmptyRunCompression sequence owner) :
    (equation588CompressionToMaximalEmptyGap sequence owner run).lower =
      equation588PushoutLineOccurrenceEquivIndex sequence owner run.lower :=
  rfl

@[simp] theorem equation588CompressionToMaximalEmptyGap_upper
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (owner : Equation588PushoutLine sequence)
    (run : Equation588MaximalEmptyRunCompression sequence owner) :
    (equation588CompressionToMaximalEmptyGap sequence owner run).upper =
      equation588PushoutLineOccurrenceEquivIndex sequence owner run.upper :=
  rfl

/-- Explicit representation equivalence between generic index gaps and the
existing dependent occurrence-carrier compression. -/
noncomputable def equation588MaximalEmptyGapEquivCompression
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (owner : Equation588PushoutLine sequence) :
    Equation588MaximalEmptyGap
        (Equation588PushoutLineOccurrenceIndexIsNonempty sequence owner) ≃
      Equation588MaximalEmptyRunCompression sequence owner where
  toFun := equation588MaximalEmptyGapToCompression sequence owner
  invFun := equation588CompressionToMaximalEmptyGap sequence owner
  left_inv := by
    intro gap
    apply equation588MaximalEmptyGap_ext
    · simp
    · simp
  right_inv := by
    intro run
    apply equation588MaximalEmptyRunCompression_ext
    · simp
    · simp

end Section15StructuralEngine

/-! Compatibility API: original regular types and computational entry points
are retained; their proofs and implementation reuse the structural engine. -/

open Boltzmann.Molecule

noncomputable instance equation588PushoutLineOccurrenceIndexFintype :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          (owner :
              @Equation588PushoutLine parameters ell H
                sequence) →
            Fintype.{0}
              (@Equation588PushoutLineOccurrenceIndex parameters ell H
                sequence owner) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588PushoutLineOccurrenceIndexFintype parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588AllEmpty_iff_not_exists_nonempty.{u_1} :
  ∀ {ι : Type u_1} (NonemptyAt : ι → Prop), (∀ (x : ι), ¬NonemptyAt x) ↔ ¬Exists.{u_1 + 1} fun (x : ι) => NonemptyAt x :=
  @Section15StructuralEngine.equation588AllEmpty_iff_not_exists_nonempty.{u_1}

theorem equation588AllEmpty_or_exists_nonempty.{u_1} :
  ∀ {ι : Type u_1} [Fintype.{u_1} ι] (NonemptyAt : ι → Prop) [DecidablePred.{u_1 + 1} NonemptyAt],
    (∀ (x : ι), ¬NonemptyAt x) ∨ Exists.{u_1 + 1} fun (x : ι) => NonemptyAt x :=
  @Section15StructuralEngine.equation588AllEmpty_or_exists_nonempty.{u_1}

noncomputable abbrev Equation588EmptyPrefix.{u_1} :=
  @Section15StructuralEngine.Equation588EmptyPrefix.{u_1}

@[match_pattern] noncomputable abbrev Equation588EmptyPrefix.mk.{u_1} :
  {ι : Type u_1} →
    [inst : LinearOrder.{u_1} ι] →
      {NonemptyAt : ι → Prop} →
        {x : ι} →
          (upper : ι) →
            LT.lt.{u_1} x upper →
              NonemptyAt upper →
                (∀ (y : ι), LT.lt.{u_1} y upper → ¬NonemptyAt y) →
                  @Equation588EmptyPrefix.{u_1} ι inst NonemptyAt x :=
  @Section15StructuralEngine.Equation588EmptyPrefix.mk.{u_1}

noncomputable abbrev Equation588EmptyPrefix.upper.{u_1} :
  {ι : Type u_1} →
    [inst : LinearOrder.{u_1} ι] →
      {NonemptyAt : ι → Prop} → {x : ι} → @Equation588EmptyPrefix.{u_1} ι inst NonemptyAt x → ι :=
  @Section15StructuralEngine.Equation588EmptyPrefix.upper.{u_1}

theorem equation588EmptyPrefix_upper_unique.{u_1} :
  ∀ {ι : Type u_1} [inst : LinearOrder.{u_1} ι] (NonemptyAt : ι → Prop) (x : ι)
    (first second : @Equation588EmptyPrefix.{u_1} ι inst NonemptyAt x),
    Eq.{u_1 + 1} (@Equation588EmptyPrefix.upper.{u_1} ι inst NonemptyAt x first)
      (@Equation588EmptyPrefix.upper.{u_1} ι inst NonemptyAt x second) :=
  @Section15StructuralEngine.equation588EmptyPrefix_upper_unique.{u_1}

theorem Equation588EmptyPrefix.no_nonempty_before.{u_1} :
  ∀ {ι : Type u_1} [inst : LinearOrder.{u_1} ι] {NonemptyAt : ι → Prop} {x : ι}
    (self : @Equation588EmptyPrefix.{u_1} ι inst NonemptyAt x) (y : ι),
    LT.lt.{u_1} y (@Equation588EmptyPrefix.upper.{u_1} ι inst NonemptyAt x self) → ¬NonemptyAt y :=
  @Section15StructuralEngine.Equation588EmptyPrefix.no_nonempty_before.{u_1}

theorem Equation588EmptyPrefix.upper_nonempty.{u_1} :
  ∀ {ι : Type u_1} [inst : LinearOrder.{u_1} ι] {NonemptyAt : ι → Prop} {x : ι}
    (self : @Equation588EmptyPrefix.{u_1} ι inst NonemptyAt x),
    NonemptyAt (@Equation588EmptyPrefix.upper.{u_1} ι inst NonemptyAt x self) :=
  @Section15StructuralEngine.Equation588EmptyPrefix.upper_nonempty.{u_1}

theorem Equation588EmptyPrefix.x_lt_upper.{u_1} :
  ∀ {ι : Type u_1} [inst : LinearOrder.{u_1} ι] {NonemptyAt : ι → Prop} {x : ι}
    (self : @Equation588EmptyPrefix.{u_1} ι inst NonemptyAt x),
    LT.lt.{u_1} x (@Equation588EmptyPrefix.upper.{u_1} ι inst NonemptyAt x self) :=
  @Section15StructuralEngine.Equation588EmptyPrefix.x_lt_upper.{u_1}

noncomputable abbrev Equation588EmptyRunRegion.{u_1} :=
  @Section15StructuralEngine.Equation588EmptyRunRegion.{u_1}

noncomputable instance equation588EmptyRunRegionSubsingleton.{u_1} :
  ∀ {ι : Type u_1} [inst : LinearOrder.{u_1} ι] (NonemptyAt : ι → Prop) (x : ι),
    Subsingleton.{u_1 + 1} (@Equation588EmptyRunRegion.{u_1} ι inst NonemptyAt x) :=
  @Section15StructuralEngine.equation588EmptyRunRegionSubsingleton.{u_1}

@[match_pattern] noncomputable abbrev Equation588EmptyRunRegion.allEmpty.{u_1} :
  {ι : Type u_1} →
    [inst : LinearOrder.{u_1} ι] →
      {NonemptyAt : ι → Prop} →
        {x : ι} → (∀ (y : ι), ¬NonemptyAt y) → @Equation588EmptyRunRegion.{u_1} ι inst NonemptyAt x :=
  @Section15StructuralEngine.Equation588EmptyRunRegion.allEmpty.{u_1}

@[match_pattern] noncomputable abbrev Equation588EmptyRunRegion.beforeFirst.{u_1} :
  {ι : Type u_1} →
    [inst : LinearOrder.{u_1} ι] →
      {NonemptyAt : ι → Prop} →
        {x : ι} →
          @Equation588EmptyPrefix.{u_1} ι inst NonemptyAt x →
            @Equation588EmptyRunRegion.{u_1} ι inst NonemptyAt x :=
  @Section15StructuralEngine.Equation588EmptyRunRegion.beforeFirst.{u_1}

noncomputable abbrev equation588EmptyRunRegionOf.{u_1} :
  {ι : Type u_1} →
    [Fintype.{u_1} ι] →
      [inst : LinearOrder.{u_1} ι] →
        (NonemptyAt : ι → Prop) →
          [DecidablePred.{u_1 + 1} NonemptyAt] →
            (x : ι) → ¬NonemptyAt x → @Equation588EmptyRunRegion.{u_1} ι inst NonemptyAt x :=
  @Section15StructuralEngine.equation588EmptyRunRegionOf.{u_1}

noncomputable abbrev Equation588EmptySuffix.{u_1} :=
  @Section15StructuralEngine.Equation588EmptySuffix.{u_1}

@[match_pattern] noncomputable abbrev Equation588EmptyRunRegion.afterLast.{u_1} :
  {ι : Type u_1} →
    [inst : LinearOrder.{u_1} ι] →
      {NonemptyAt : ι → Prop} →
        {x : ι} →
          @Equation588EmptySuffix.{u_1} ι inst NonemptyAt x →
            @Equation588EmptyRunRegion.{u_1} ι inst NonemptyAt x :=
  @Section15StructuralEngine.Equation588EmptyRunRegion.afterLast.{u_1}

noncomputable abbrev Equation588EmptySuffix.lower.{u_1} :
  {ι : Type u_1} →
    [inst : LinearOrder.{u_1} ι] →
      {NonemptyAt : ι → Prop} → {x : ι} → @Equation588EmptySuffix.{u_1} ι inst NonemptyAt x → ι :=
  @Section15StructuralEngine.Equation588EmptySuffix.lower.{u_1}

theorem equation588EmptySuffix_lower_unique.{u_1} :
  ∀ {ι : Type u_1} [inst : LinearOrder.{u_1} ι] (NonemptyAt : ι → Prop) (x : ι)
    (first second : @Equation588EmptySuffix.{u_1} ι inst NonemptyAt x),
    Eq.{u_1 + 1} (@Equation588EmptySuffix.lower.{u_1} ι inst NonemptyAt x first)
      (@Equation588EmptySuffix.lower.{u_1} ι inst NonemptyAt x second) :=
  @Section15StructuralEngine.equation588EmptySuffix_lower_unique.{u_1}

theorem Equation588EmptySuffix.lower_lt_x.{u_1} :
  ∀ {ι : Type u_1} [inst : LinearOrder.{u_1} ι] {NonemptyAt : ι → Prop} {x : ι}
    (self : @Equation588EmptySuffix.{u_1} ι inst NonemptyAt x),
    LT.lt.{u_1} (@Equation588EmptySuffix.lower.{u_1} ι inst NonemptyAt x self) x :=
  @Section15StructuralEngine.Equation588EmptySuffix.lower_lt_x.{u_1}

theorem Equation588EmptySuffix.lower_nonempty.{u_1} :
  ∀ {ι : Type u_1} [inst : LinearOrder.{u_1} ι] {NonemptyAt : ι → Prop} {x : ι}
    (self : @Equation588EmptySuffix.{u_1} ι inst NonemptyAt x),
    NonemptyAt (@Equation588EmptySuffix.lower.{u_1} ι inst NonemptyAt x self) :=
  @Section15StructuralEngine.Equation588EmptySuffix.lower_nonempty.{u_1}

@[match_pattern] noncomputable abbrev Equation588EmptySuffix.mk.{u_1} :
  {ι : Type u_1} →
    [inst : LinearOrder.{u_1} ι] →
      {NonemptyAt : ι → Prop} →
        {x : ι} →
          (lower : ι) →
            LT.lt.{u_1} lower x →
              NonemptyAt lower →
                (∀ (y : ι), LT.lt.{u_1} lower y → ¬NonemptyAt y) →
                  @Equation588EmptySuffix.{u_1} ι inst NonemptyAt x :=
  @Section15StructuralEngine.Equation588EmptySuffix.mk.{u_1}

theorem Equation588EmptySuffix.no_nonempty_after.{u_1} :
  ∀ {ι : Type u_1} [inst : LinearOrder.{u_1} ι] {NonemptyAt : ι → Prop} {x : ι}
    (self : @Equation588EmptySuffix.{u_1} ι inst NonemptyAt x) (y : ι),
    LT.lt.{u_1} (@Equation588EmptySuffix.lower.{u_1} ι inst NonemptyAt x self) y → ¬NonemptyAt y :=
  @Section15StructuralEngine.Equation588EmptySuffix.no_nonempty_after.{u_1}

theorem equation588ExistsUnique_emptyRunRegion.{u_1} :
  ∀ {ι : Type u_1} [Fintype.{u_1} ι] [inst : LinearOrder.{u_1} ι] (NonemptyAt : ι → Prop)
    [DecidablePred.{u_1 + 1} NonemptyAt] (x : ι),
    ¬NonemptyAt x →
      ExistsUnique.{u_1 + 1} fun (_x : @Equation588EmptyRunRegion.{u_1} ι inst NonemptyAt x) => True :=
  @Section15StructuralEngine.equation588ExistsUnique_emptyRunRegion.{u_1}

noncomputable abbrev Equation588MaximalEmptyGap.{u_1} :=
  @Section15StructuralEngine.Equation588MaximalEmptyGap.{u_1}

noncomputable abbrev Equation588MaximalEmptyGap.lower.{u_1} :
  {ι : Type u_1} →
    [inst : LinearOrder.{u_1} ι] →
      {NonemptyAt : ι → Prop} → @Equation588MaximalEmptyGap.{u_1} ι inst NonemptyAt → ι :=
  @Section15StructuralEngine.Equation588MaximalEmptyGap.lower.{u_1}

theorem equation588MaximalEmptyGap_unique_of_lower_eq.{u_1} :
  ∀ {ι : Type u_1} [inst : LinearOrder.{u_1} ι] (NonemptyAt : ι → Prop)
    (first second : @Equation588MaximalEmptyGap.{u_1} ι inst NonemptyAt),
    Eq.{u_1 + 1} (@Equation588MaximalEmptyGap.lower.{u_1} ι inst NonemptyAt first)
        (@Equation588MaximalEmptyGap.lower.{u_1} ι inst NonemptyAt second) →
      Eq.{u_1 + 1} first second :=
  @Section15StructuralEngine.equation588MaximalEmptyGap_unique_of_lower_eq.{u_1}

theorem Equation588MaximalEmptyGap.lower_nonempty.{u_1} :
  ∀ {ι : Type u_1} [inst : LinearOrder.{u_1} ι] {NonemptyAt : ι → Prop}
    (self : @Equation588MaximalEmptyGap.{u_1} ι inst NonemptyAt),
    NonemptyAt (@Equation588MaximalEmptyGap.lower.{u_1} ι inst NonemptyAt self) :=
  @Section15StructuralEngine.Equation588MaximalEmptyGap.lower_nonempty.{u_1}

@[match_pattern] noncomputable abbrev Equation588MaximalEmptyGap.mk.{u_1} :
  {ι : Type u_1} →
    [inst : LinearOrder.{u_1} ι] →
      {NonemptyAt : ι → Prop} →
        (lower upper : ι) →
          LT.lt.{u_1} lower upper →
            NonemptyAt lower →
              NonemptyAt upper →
                (∀ (middle : ι), LT.lt.{u_1} lower middle → LT.lt.{u_1} middle upper → ¬NonemptyAt middle) →
                  @Equation588MaximalEmptyGap.{u_1} ι inst NonemptyAt :=
  @Section15StructuralEngine.Equation588MaximalEmptyGap.mk.{u_1}

noncomputable abbrev Equation588MaximalEmptyGap.upper.{u_1} :
  {ι : Type u_1} →
    [inst : LinearOrder.{u_1} ι] →
      {NonemptyAt : ι → Prop} → @Equation588MaximalEmptyGap.{u_1} ι inst NonemptyAt → ι :=
  @Section15StructuralEngine.Equation588MaximalEmptyGap.upper.{u_1}

theorem equation588EmptyIndex_region_coverage.{u_1} :
  ∀ {ι : Type u_1} [Fintype.{u_1} ι] [inst : LinearOrder.{u_1} ι] (NonemptyAt : ι → Prop)
    [DecidablePred.{u_1 + 1} NonemptyAt] (x : ι),
    ¬NonemptyAt x →
      (∀ (y : ι), ¬NonemptyAt y) ∨
        Nonempty.{u_1 + 1} (@Equation588EmptyPrefix.{u_1} ι inst NonemptyAt x) ∨
          (Exists.{u_1 + 1} fun (gap : @Equation588MaximalEmptyGap.{u_1} ι inst NonemptyAt) =>
              LT.lt.{u_1} (@Equation588MaximalEmptyGap.lower.{u_1} ι inst NonemptyAt gap) x ∧
                LT.lt.{u_1} x (@Equation588MaximalEmptyGap.upper.{u_1} ι inst NonemptyAt gap)) ∨
            Nonempty.{u_1 + 1} (@Equation588EmptySuffix.{u_1} ι inst NonemptyAt x) :=
  @Section15StructuralEngine.equation588EmptyIndex_region_coverage.{u_1}

@[match_pattern] noncomputable abbrev Equation588EmptyRunRegion.between.{u_1} :
  {ι : Type u_1} →
    [inst : LinearOrder.{u_1} ι] →
      {NonemptyAt : ι → Prop} →
        {x : ι} →
          (data : @Equation588MaximalEmptyGap.{u_1} ι inst NonemptyAt) →
            LT.lt.{u_1} (@Equation588MaximalEmptyGap.lower.{u_1} ι inst NonemptyAt data) x →
              LT.lt.{u_1} x (@Equation588MaximalEmptyGap.upper.{u_1} ι inst NonemptyAt data) →
                @Equation588EmptyRunRegion.{u_1} ι inst NonemptyAt x :=
  @Section15StructuralEngine.Equation588EmptyRunRegion.between.{u_1}

theorem equation588IndexedEdge_region_coverage.{u_1, u_2} :
  ∀ {ι : Type u_1} [Fintype.{u_1} ι] [inst : LinearOrder.{u_1} ι] (NonemptyAt : ι → Prop)
    [DecidablePred.{u_1 + 1} NonemptyAt] (Edge : ι → Type u_2) (edge : Sigma.{u_1, u_2} Edge),
    NonemptyAt (Sigma.fst.{u_1, u_2} edge) ∨
      ¬NonemptyAt (Sigma.fst.{u_1, u_2} edge) ∧
        ((∀ (y : ι), ¬NonemptyAt y) ∨
          Nonempty.{u_1 + 1}
              (@Equation588EmptyPrefix.{u_1} ι inst NonemptyAt (Sigma.fst.{u_1, u_2} edge)) ∨
            (Exists.{u_1 + 1} fun (gap : @Equation588MaximalEmptyGap.{u_1} ι inst NonemptyAt) =>
                LT.lt.{u_1} (@Equation588MaximalEmptyGap.lower.{u_1} ι inst NonemptyAt gap)
                    (Sigma.fst.{u_1, u_2} edge) ∧
                  LT.lt.{u_1} (Sigma.fst.{u_1, u_2} edge)
                    (@Equation588MaximalEmptyGap.upper.{u_1} ι inst NonemptyAt gap)) ∨
              Nonempty.{u_1 + 1}
                (@Equation588EmptySuffix.{u_1} ι inst NonemptyAt (Sigma.fst.{u_1, u_2} edge))) :=
  @Section15StructuralEngine.equation588IndexedEdge_region_coverage.{u_1, u_2}

theorem equation588MaximalEmptyGap_endpoints_unique_around.{u_1} :
  ∀ {ι : Type u_1} [inst : LinearOrder.{u_1} ι] (NonemptyAt : ι → Prop) (x : ι)
    (first second : @Equation588MaximalEmptyGap.{u_1} ι inst NonemptyAt),
    LT.lt.{u_1} (@Equation588MaximalEmptyGap.lower.{u_1} ι inst NonemptyAt first) x ∧
        LT.lt.{u_1} x (@Equation588MaximalEmptyGap.upper.{u_1} ι inst NonemptyAt first) →
      LT.lt.{u_1} (@Equation588MaximalEmptyGap.lower.{u_1} ι inst NonemptyAt second) x ∧
          LT.lt.{u_1} x (@Equation588MaximalEmptyGap.upper.{u_1} ι inst NonemptyAt second) →
        Eq.{u_1 + 1} (@Equation588MaximalEmptyGap.lower.{u_1} ι inst NonemptyAt first)
            (@Equation588MaximalEmptyGap.lower.{u_1} ι inst NonemptyAt second) ∧
          Eq.{u_1 + 1} (@Equation588MaximalEmptyGap.upper.{u_1} ι inst NonemptyAt first)
            (@Equation588MaximalEmptyGap.upper.{u_1} ι inst NonemptyAt second) :=
  @Section15StructuralEngine.equation588MaximalEmptyGap_endpoints_unique_around.{u_1}

theorem equation588MaximalEmptyGap_ext.{u_1} :
  ∀ {ι : Type u_1} [inst : LinearOrder.{u_1} ι] (NonemptyAt : ι → Prop)
    (first second : @Equation588MaximalEmptyGap.{u_1} ι inst NonemptyAt),
    Eq.{u_1 + 1} (@Equation588MaximalEmptyGap.lower.{u_1} ι inst NonemptyAt first)
        (@Equation588MaximalEmptyGap.lower.{u_1} ι inst NonemptyAt second) →
      Eq.{u_1 + 1} (@Equation588MaximalEmptyGap.upper.{u_1} ι inst NonemptyAt first)
          (@Equation588MaximalEmptyGap.upper.{u_1} ι inst NonemptyAt second) →
        Eq.{u_1 + 1} first second :=
  @Section15StructuralEngine.equation588MaximalEmptyGap_ext.{u_1}

theorem equation588MaximalEmptyGap_lower_unique_of_upper_eq.{u_1} :
  ∀ {ι : Type u_1} [inst : LinearOrder.{u_1} ι] (NonemptyAt : ι → Prop)
    (first second : @Equation588MaximalEmptyGap.{u_1} ι inst NonemptyAt),
    Eq.{u_1 + 1} (@Equation588MaximalEmptyGap.upper.{u_1} ι inst NonemptyAt first)
        (@Equation588MaximalEmptyGap.upper.{u_1} ι inst NonemptyAt second) →
      Eq.{u_1 + 1} (@Equation588MaximalEmptyGap.lower.{u_1} ι inst NonemptyAt first)
        (@Equation588MaximalEmptyGap.lower.{u_1} ι inst NonemptyAt second) :=
  @Section15StructuralEngine.equation588MaximalEmptyGap_lower_unique_of_upper_eq.{u_1}

theorem equation588MaximalEmptyGap_unique_of_upper_eq.{u_1} :
  ∀ {ι : Type u_1} [inst : LinearOrder.{u_1} ι] (NonemptyAt : ι → Prop)
    (first second : @Equation588MaximalEmptyGap.{u_1} ι inst NonemptyAt),
    Eq.{u_1 + 1} (@Equation588MaximalEmptyGap.upper.{u_1} ι inst NonemptyAt first)
        (@Equation588MaximalEmptyGap.upper.{u_1} ι inst NonemptyAt second) →
      Eq.{u_1 + 1} first second :=
  @Section15StructuralEngine.equation588MaximalEmptyGap_unique_of_upper_eq.{u_1}

theorem equation588MaximalEmptyGap_upper_unique_of_lower_eq.{u_1} :
  ∀ {ι : Type u_1} [inst : LinearOrder.{u_1} ι] (NonemptyAt : ι → Prop)
    (first second : @Equation588MaximalEmptyGap.{u_1} ι inst NonemptyAt),
    Eq.{u_1 + 1} (@Equation588MaximalEmptyGap.lower.{u_1} ι inst NonemptyAt first)
        (@Equation588MaximalEmptyGap.lower.{u_1} ι inst NonemptyAt second) →
      Eq.{u_1 + 1} (@Equation588MaximalEmptyGap.upper.{u_1} ι inst NonemptyAt first)
        (@Equation588MaximalEmptyGap.upper.{u_1} ι inst NonemptyAt second) :=
  @Section15StructuralEngine.equation588MaximalEmptyGap_upper_unique_of_lower_eq.{u_1}

theorem Equation588MaximalEmptyGap.interior_empty.{u_1} :
  ∀ {ι : Type u_1} [inst : LinearOrder.{u_1} ι] {NonemptyAt : ι → Prop}
    (self : @Equation588MaximalEmptyGap.{u_1} ι inst NonemptyAt) (middle : ι),
    LT.lt.{u_1} (@Equation588MaximalEmptyGap.lower.{u_1} ι inst NonemptyAt self) middle →
      LT.lt.{u_1} middle (@Equation588MaximalEmptyGap.upper.{u_1} ι inst NonemptyAt self) →
        ¬NonemptyAt middle :=
  @Section15StructuralEngine.Equation588MaximalEmptyGap.interior_empty.{u_1}

theorem Equation588MaximalEmptyGap.lower_lt_upper.{u_1} :
  ∀ {ι : Type u_1} [inst : LinearOrder.{u_1} ι] {NonemptyAt : ι → Prop}
    (self : @Equation588MaximalEmptyGap.{u_1} ι inst NonemptyAt),
    LT.lt.{u_1} (@Equation588MaximalEmptyGap.lower.{u_1} ι inst NonemptyAt self)
      (@Equation588MaximalEmptyGap.upper.{u_1} ι inst NonemptyAt self) :=
  @Section15StructuralEngine.Equation588MaximalEmptyGap.lower_lt_upper.{u_1}

theorem Equation588MaximalEmptyGap.upper_nonempty.{u_1} :
  ∀ {ι : Type u_1} [inst : LinearOrder.{u_1} ι] {NonemptyAt : ι → Prop}
    (self : @Equation588MaximalEmptyGap.{u_1} ι inst NonemptyAt),
    NonemptyAt (@Equation588MaximalEmptyGap.upper.{u_1} ι inst NonemptyAt self) :=
  @Section15StructuralEngine.Equation588MaximalEmptyGap.upper_nonempty.{u_1}

noncomputable abbrev equation588MaximalEmptyGapAround.{u_1} :
  {ι : Type u_1} →
    [Fintype.{u_1} ι] →
      [inst : LinearOrder.{u_1} ι] →
        (NonemptyAt : ι → Prop) →
          [DecidablePred.{u_1 + 1} NonemptyAt] →
            (x : ι) →
              ¬NonemptyAt x →
                (Exists.{u_1 + 1} fun (y : ι) => NonemptyAt y ∧ LT.lt.{u_1} y x) →
                  (Exists.{u_1 + 1} fun (y : ι) => NonemptyAt y ∧ LT.lt.{u_1} x y) →
                    @Equation588MaximalEmptyGap.{u_1} ι inst NonemptyAt :=
  @Section15StructuralEngine.equation588MaximalEmptyGapAround.{u_1}

noncomputable abbrev equation588MaximalEmptyGapFromNonemptyLower.{u_1} :
  {ι : Type u_1} →
    [Fintype.{u_1} ι] →
      [inst : LinearOrder.{u_1} ι] →
        (NonemptyAt : ι → Prop) →
          [DecidablePred.{u_1 + 1} NonemptyAt] →
            (lower : ι) →
              NonemptyAt lower →
                (Exists.{u_1 + 1} fun (upper : ι) => NonemptyAt upper ∧ LT.lt.{u_1} lower upper) →
                  @Equation588MaximalEmptyGap.{u_1} ι inst NonemptyAt :=
  @Section15StructuralEngine.equation588MaximalEmptyGapFromNonemptyLower.{u_1}

@[simp] theorem equation588MaximalEmptyGapFromNonemptyLower_lower.{u_1} :
  ∀ {ι : Type u_1} [inst : Fintype.{u_1} ι] [inst_1 : LinearOrder.{u_1} ι] (NonemptyAt : ι → Prop)
    [inst_2 : DecidablePred.{u_1 + 1} NonemptyAt] (lower : ι) (lower_nonempty : NonemptyAt lower)
    (existsAbove : Exists.{u_1 + 1} fun (upper : ι) => NonemptyAt upper ∧ LT.lt.{u_1} lower upper),
    Eq.{u_1 + 1}
      (@Equation588MaximalEmptyGap.lower.{u_1} ι inst_1 NonemptyAt
        (@equation588MaximalEmptyGapFromNonemptyLower.{u_1} ι inst inst_1 NonemptyAt inst_2 lower
          lower_nonempty existsAbove))
      lower :=
  @Section15StructuralEngine.equation588MaximalEmptyGapFromNonemptyLower_lower.{u_1}

noncomputable abbrev equation588MaximalEmptyGapFromNonemptyUpper.{u_1} :
  {ι : Type u_1} →
    [Fintype.{u_1} ι] →
      [inst : LinearOrder.{u_1} ι] →
        (NonemptyAt : ι → Prop) →
          [DecidablePred.{u_1 + 1} NonemptyAt] →
            (upper : ι) →
              NonemptyAt upper →
                (Exists.{u_1 + 1} fun (lower : ι) => NonemptyAt lower ∧ LT.lt.{u_1} lower upper) →
                  @Equation588MaximalEmptyGap.{u_1} ι inst NonemptyAt :=
  @Section15StructuralEngine.equation588MaximalEmptyGapFromNonemptyUpper.{u_1}

@[simp] theorem equation588MaximalEmptyGapFromNonemptyUpper_upper.{u_1} :
  ∀ {ι : Type u_1} [inst : Fintype.{u_1} ι] [inst_1 : LinearOrder.{u_1} ι] (NonemptyAt : ι → Prop)
    [inst_2 : DecidablePred.{u_1 + 1} NonemptyAt] (upper : ι) (upper_nonempty : NonemptyAt upper)
    (existsBelow : Exists.{u_1 + 1} fun (lower : ι) => NonemptyAt lower ∧ LT.lt.{u_1} lower upper),
    Eq.{u_1 + 1}
      (@Equation588MaximalEmptyGap.upper.{u_1} ι inst_1 NonemptyAt
        (@equation588MaximalEmptyGapFromNonemptyUpper.{u_1} ι inst inst_1 NonemptyAt inst_2 upper
          upper_nonempty existsBelow))
      upper :=
  @Section15StructuralEngine.equation588MaximalEmptyGapFromNonemptyUpper_upper.{u_1}

theorem equation588MaximalEmptyRunCompression_ext :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {owner :
      @Equation588PushoutLine parameters ell H
        sequence}
    (first second :
      @Equation588MaximalEmptyRunCompression parameters ell H
        sequence owner),
    Eq.{1}
        (@Equation588MaximalEmptyRunCompression.lower parameters ell H
          sequence owner first)
        (@Equation588MaximalEmptyRunCompression.lower parameters ell H
          sequence owner second) →
      Eq.{1}
          (@Equation588MaximalEmptyRunCompression.upper parameters ell H
            sequence owner first)
          (@Equation588MaximalEmptyRunCompression.upper parameters ell H
            sequence owner second) →
        Eq.{1} first second :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588MaximalEmptyRunCompression_ext parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588NearestNonemptyPredecessor.{u_1} :=
  @Section15StructuralEngine.equation588NearestNonemptyPredecessor.{u_1}

@[simp] theorem equation588MaximalEmptyGapAround_lower.{u_1} :
  ∀ {ι : Type u_1} [inst : Fintype.{u_1} ι] [inst_1 : LinearOrder.{u_1} ι] (NonemptyAt : ι → Prop)
    [inst_2 : DecidablePred.{u_1 + 1} NonemptyAt] (x : ι) (x_empty : ¬NonemptyAt x)
    (existsBelow : Exists.{u_1 + 1} fun (y : ι) => NonemptyAt y ∧ LT.lt.{u_1} y x)
    (existsAbove : Exists.{u_1 + 1} fun (y : ι) => NonemptyAt y ∧ LT.lt.{u_1} x y),
    Eq.{u_1 + 1}
      (@Equation588MaximalEmptyGap.lower.{u_1} ι inst_1 NonemptyAt
        (@equation588MaximalEmptyGapAround.{u_1} ι inst inst_1 NonemptyAt inst_2 x x_empty
          existsBelow existsAbove))
      (@equation588NearestNonemptyPredecessor.{u_1} ι inst inst_1 NonemptyAt inst_2 x existsBelow) :=
  @Section15StructuralEngine.equation588MaximalEmptyGapAround_lower.{u_1}

theorem equation588NearestNonemptyPredecessor_spec.{u_1} :
  ∀ {ι : Type u_1} [inst : Fintype.{u_1} ι] [inst_1 : LinearOrder.{u_1} ι] (NonemptyAt : ι → Prop)
    [inst_2 : DecidablePred.{u_1 + 1} NonemptyAt] (x : ι)
    (existsBelow : Exists.{u_1 + 1} fun (y : ι) => NonemptyAt y ∧ LT.lt.{u_1} y x),
    NonemptyAt
        (@equation588NearestNonemptyPredecessor.{u_1} ι inst inst_1 NonemptyAt inst_2 x
          existsBelow) ∧
      LT.lt.{u_1}
          (@equation588NearestNonemptyPredecessor.{u_1} ι inst inst_1 NonemptyAt inst_2 x
            existsBelow)
          x ∧
        ∀ (y : ι),
          NonemptyAt y →
            LT.lt.{u_1} y x →
              LE.le.{u_1} y
                (@equation588NearestNonemptyPredecessor.{u_1} ι inst inst_1 NonemptyAt inst_2 x
                  existsBelow) :=
  @Section15StructuralEngine.equation588NearestNonemptyPredecessor_spec.{u_1}

theorem equation588NearestNonemptyPredecessor_unique.{u_1} :
  ∀ {ι : Type u_1} [inst : Fintype.{u_1} ι] [inst_1 : LinearOrder.{u_1} ι] (NonemptyAt : ι → Prop)
    [inst_2 : DecidablePred.{u_1 + 1} NonemptyAt] (x : ι)
    (existsBelow : Exists.{u_1 + 1} fun (y : ι) => NonemptyAt y ∧ LT.lt.{u_1} y x) (candidate : ι),
    NonemptyAt candidate →
      LT.lt.{u_1} candidate x →
        (∀ (y : ι), NonemptyAt y → LT.lt.{u_1} y x → LE.le.{u_1} y candidate) →
          Eq.{u_1 + 1} candidate
            (@equation588NearestNonemptyPredecessor.{u_1} ι inst inst_1 NonemptyAt inst_2 x
              existsBelow) :=
  @Section15StructuralEngine.equation588NearestNonemptyPredecessor_unique.{u_1}

noncomputable abbrev equation588NearestNonemptySuccessor.{u_1} :=
  @Section15StructuralEngine.equation588NearestNonemptySuccessor.{u_1}

@[simp] theorem equation588MaximalEmptyGapAround_upper.{u_1} :
  ∀ {ι : Type u_1} [inst : Fintype.{u_1} ι] [inst_1 : LinearOrder.{u_1} ι] (NonemptyAt : ι → Prop)
    [inst_2 : DecidablePred.{u_1 + 1} NonemptyAt] (x : ι) (x_empty : ¬NonemptyAt x)
    (existsBelow : Exists.{u_1 + 1} fun (y : ι) => NonemptyAt y ∧ LT.lt.{u_1} y x)
    (existsAbove : Exists.{u_1 + 1} fun (y : ι) => NonemptyAt y ∧ LT.lt.{u_1} x y),
    Eq.{u_1 + 1}
      (@Equation588MaximalEmptyGap.upper.{u_1} ι inst_1 NonemptyAt
        (@equation588MaximalEmptyGapAround.{u_1} ι inst inst_1 NonemptyAt inst_2 x x_empty
          existsBelow existsAbove))
      (@equation588NearestNonemptySuccessor.{u_1} ι inst inst_1 NonemptyAt inst_2 x existsAbove) :=
  @Section15StructuralEngine.equation588MaximalEmptyGapAround_upper.{u_1}

theorem equation588NearestNonemptySuccessor_spec.{u_1} :
  ∀ {ι : Type u_1} [inst : Fintype.{u_1} ι] [inst_1 : LinearOrder.{u_1} ι] (NonemptyAt : ι → Prop)
    [inst_2 : DecidablePred.{u_1 + 1} NonemptyAt] (x : ι)
    (existsAbove : Exists.{u_1 + 1} fun (y : ι) => NonemptyAt y ∧ LT.lt.{u_1} x y),
    NonemptyAt
        (@equation588NearestNonemptySuccessor.{u_1} ι inst inst_1 NonemptyAt inst_2 x existsAbove) ∧
      LT.lt.{u_1} x
          (@equation588NearestNonemptySuccessor.{u_1} ι inst inst_1 NonemptyAt inst_2 x
            existsAbove) ∧
        ∀ (y : ι),
          NonemptyAt y →
            LT.lt.{u_1} x y →
              LE.le.{u_1}
                (@equation588NearestNonemptySuccessor.{u_1} ι inst inst_1 NonemptyAt inst_2 x
                  existsAbove)
                y :=
  @Section15StructuralEngine.equation588NearestNonemptySuccessor_spec.{u_1}

theorem equation588NearestNonemptySuccessor_unique.{u_1} :
  ∀ {ι : Type u_1} [inst : Fintype.{u_1} ι] [inst_1 : LinearOrder.{u_1} ι] (NonemptyAt : ι → Prop)
    [inst_2 : DecidablePred.{u_1 + 1} NonemptyAt] (x : ι)
    (existsAbove : Exists.{u_1 + 1} fun (y : ι) => NonemptyAt y ∧ LT.lt.{u_1} x y) (candidate : ι),
    NonemptyAt candidate →
      LT.lt.{u_1} x candidate →
        (∀ (y : ι), NonemptyAt y → LT.lt.{u_1} x y → LE.le.{u_1} candidate y) →
          Eq.{u_1 + 1} candidate
            (@equation588NearestNonemptySuccessor.{u_1} ι inst inst_1 NonemptyAt inst_2 x
              existsAbove) :=
  @Section15StructuralEngine.equation588NearestNonemptySuccessor_unique.{u_1}

theorem equation588Occurrence_region_coverage.{u_1} :
  ∀ {ι : Type u_1} [Fintype.{u_1} ι] [inst : LinearOrder.{u_1} ι] (NonemptyAt : ι → Prop)
    [DecidablePred.{u_1 + 1} NonemptyAt] (x : ι),
    NonemptyAt x ∨
      ¬NonemptyAt x ∧
        ((∀ (y : ι), ¬NonemptyAt y) ∨
          Nonempty.{u_1 + 1} (@Equation588EmptyPrefix.{u_1} ι inst NonemptyAt x) ∨
            (Exists.{u_1 + 1} fun (gap : @Equation588MaximalEmptyGap.{u_1} ι inst NonemptyAt) =>
                LT.lt.{u_1} (@Equation588MaximalEmptyGap.lower.{u_1} ι inst NonemptyAt gap) x ∧
                  LT.lt.{u_1} x (@Equation588MaximalEmptyGap.upper.{u_1} ι inst NonemptyAt gap)) ∨
              Nonempty.{u_1 + 1} (@Equation588EmptySuffix.{u_1} ι inst NonemptyAt x)) :=
  @Section15StructuralEngine.equation588Occurrence_region_coverage.{u_1}

noncomputable abbrev Equation588OrderedOccurrenceRegion.{u_1} :=
  @Section15StructuralEngine.Equation588OrderedOccurrenceRegion.{u_1}

noncomputable abbrev equation588IndexedEdgeRegionOf.{u_1, u_2} :
  {ι : Type u_1} →
    [Fintype.{u_1} ι] →
      [inst : LinearOrder.{u_1} ι] →
        (NonemptyAt : ι → Prop) →
          [DecidablePred.{u_1 + 1} NonemptyAt] →
            (Edge : ι → Type u_2) →
              (edge : Sigma.{u_1, u_2} Edge) →
                @Equation588OrderedOccurrenceRegion.{u_1} ι inst NonemptyAt
                  (Sigma.fst.{u_1, u_2} edge) :=
  @Section15StructuralEngine.equation588IndexedEdgeRegionOf.{u_1, u_2}

@[match_pattern] noncomputable abbrev Equation588OrderedOccurrenceRegion.emptyCase.{u_1} :
  {ι : Type u_1} →
    [inst : LinearOrder.{u_1} ι] →
      {NonemptyAt : ι → Prop} →
        {x : ι} →
          ¬NonemptyAt x →
            @Equation588EmptyRunRegion.{u_1} ι inst NonemptyAt x →
              @Equation588OrderedOccurrenceRegion.{u_1} ι inst NonemptyAt x :=
  @Section15StructuralEngine.Equation588OrderedOccurrenceRegion.emptyCase.{u_1}

@[match_pattern] noncomputable abbrev Equation588OrderedOccurrenceRegion.retained.{u_1} :
  {ι : Type u_1} →
    [inst : LinearOrder.{u_1} ι] →
      {NonemptyAt : ι → Prop} →
        {x : ι} → NonemptyAt x → @Equation588OrderedOccurrenceRegion.{u_1} ι inst NonemptyAt x :=
  @Section15StructuralEngine.Equation588OrderedOccurrenceRegion.retained.{u_1}

noncomputable abbrev equation588OrderedOccurrenceRegionOf.{u_1} :
  {ι : Type u_1} →
    [Fintype.{u_1} ι] →
      [inst : LinearOrder.{u_1} ι] →
        (NonemptyAt : ι → Prop) →
          [DecidablePred.{u_1 + 1} NonemptyAt] →
            (x : ι) → @Equation588OrderedOccurrenceRegion.{u_1} ι inst NonemptyAt x :=
  @Section15StructuralEngine.equation588OrderedOccurrenceRegionOf.{u_1}

@[simp] theorem equation588PushoutLineOccurrenceEquivIndex_symm_piece :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (index :
      @Equation588PushoutLineOccurrenceIndex parameters ell H
        sequence owner),
    Eq.{1}
      (Sigma.fst.{0, 0}
        (Subtype.val.{1}
          (DFunLike.coe.{1, 1, 1}
            (Equiv.symm.{1, 1}
              (@equation588PushoutLineOccurrenceEquivIndex parameters ell H
                sequence owner))
            index)))
      (Subtype.val.{1} index) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588PushoutLineOccurrenceEquivIndex_symm_piece parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588PushoutLineOccurrenceIndexEmptyRunRegion :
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
    @Section15StructuralEngine.Equation588PushoutLineOccurrenceIndexEmptyRunRegion parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588PushoutLineOccurrenceIndexIsNonempty :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          (owner :
              @Equation588PushoutLine parameters ell H
                sequence) →
            @Equation588PushoutLineOccurrenceIndex parameters ell H
                sequence owner →
              Prop :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable instance equation588PushoutLineOccurrenceIndexIsNonemptyDecidable :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          (owner :
              @Equation588PushoutLine parameters ell H
                sequence) →
            DecidablePred.{1}
              (@Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
                sequence owner) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588PushoutLineOccurrenceIndexIsNonemptyDecidable parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588CompressionToMaximalEmptyGap :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          (owner :
              @Equation588PushoutLine parameters ell H
                sequence) →
            @Equation588MaximalEmptyRunCompression parameters ell H
                sequence owner →
              @Equation588MaximalEmptyGap.{0}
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
                  sequence owner) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CompressionToMaximalEmptyGap parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588CompressionToMaximalEmptyGap_lower :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (run :
      @Equation588MaximalEmptyRunCompression parameters ell H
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
        (@equation588CompressionToMaximalEmptyGap parameters ell H
          sequence owner run))
      (DFunLike.coe.{1, 1, 1}
        (@equation588PushoutLineOccurrenceEquivIndex parameters ell H
          sequence owner)
        (@Equation588MaximalEmptyRunCompression.lower parameters ell H
          sequence owner run)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CompressionToMaximalEmptyGap_lower parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588CompressionToMaximalEmptyGap_upper :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (run :
      @Equation588MaximalEmptyRunCompression parameters ell H
        sequence owner),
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
        (@equation588CompressionToMaximalEmptyGap parameters ell H
          sequence owner run))
      (DFunLike.coe.{1, 1, 1}
        (@equation588PushoutLineOccurrenceEquivIndex parameters ell H
          sequence owner)
        (@Equation588MaximalEmptyRunCompression.upper parameters ell H
          sequence owner run)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CompressionToMaximalEmptyGap_upper parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588MaximalEmptyGapEquivCompression :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          (owner :
              @Equation588PushoutLine parameters ell H
                sequence) →
            Equiv.{1, 1}
              (@Equation588MaximalEmptyGap.{0}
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
                  sequence owner))
              (@Equation588MaximalEmptyRunCompression parameters ell H
                sequence owner) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588MaximalEmptyGapEquivCompression parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588MaximalEmptyGapToCompression :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          (owner :
              @Equation588PushoutLine parameters ell H
                sequence) →
            @Equation588MaximalEmptyGap.{0}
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
                  sequence owner) →
              @Equation588MaximalEmptyRunCompression parameters ell H
                sequence owner :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588MaximalEmptyGapToCompression parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588MaximalEmptyGapToCompression_lower :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (gap :
      @Equation588MaximalEmptyGap.{0}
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
          sequence owner)),
    Eq.{1}
      (@Equation588MaximalEmptyRunCompression.lower parameters ell H
        sequence owner
        (@equation588MaximalEmptyGapToCompression parameters ell H
          sequence owner gap))
      (DFunLike.coe.{1, 1, 1}
        (Equiv.symm.{1, 1}
          (@equation588PushoutLineOccurrenceEquivIndex parameters ell H
            sequence owner))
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
          gap)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588MaximalEmptyGapToCompression_lower parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588MaximalEmptyGapToCompression_lower_index :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (gap :
      @Equation588MaximalEmptyGap.{0}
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
          sequence owner)),
    Eq.{1}
      (DFunLike.coe.{1, 1, 1}
        (@equation588PushoutLineOccurrenceEquivIndex parameters ell H
          sequence owner)
        (@Equation588MaximalEmptyRunCompression.lower parameters ell H
          sequence owner
          (@equation588MaximalEmptyGapToCompression parameters ell H
            sequence owner gap)))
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
        gap) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588MaximalEmptyGapToCompression_lower_index parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588MaximalEmptyGapToCompression_upper :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (gap :
      @Equation588MaximalEmptyGap.{0}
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
          sequence owner)),
    Eq.{1}
      (@Equation588MaximalEmptyRunCompression.upper parameters ell H
        sequence owner
        (@equation588MaximalEmptyGapToCompression parameters ell H
          sequence owner gap))
      (DFunLike.coe.{1, 1, 1}
        (Equiv.symm.{1, 1}
          (@equation588PushoutLineOccurrenceEquivIndex parameters ell H
            sequence owner))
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
          gap)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588MaximalEmptyGapToCompression_upper parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588MaximalEmptyGapToCompression_upper_index :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (gap :
      @Equation588MaximalEmptyGap.{0}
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
          sequence owner)),
    Eq.{1}
      (DFunLike.coe.{1, 1, 1}
        (@equation588PushoutLineOccurrenceEquivIndex parameters ell H
          sequence owner)
        (@Equation588MaximalEmptyRunCompression.upper parameters ell H
          sequence owner
          (@equation588MaximalEmptyGapToCompression parameters ell H
            sequence owner gap)))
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
        gap) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588MaximalEmptyGapToCompression_upper_index parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588PushoutLineAllOccurrencesEmpty_iff_index_allEmpty :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence),
    @Equation588PushoutLineAllOccurrencesEmpty parameters ell H
        sequence owner ↔
      ∀
        (index :
          @Equation588PushoutLineOccurrenceIndex parameters ell H
            sequence owner),
        ¬@Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
            sequence owner index :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588PushoutLineAllOccurrencesEmpty_iff_index_allEmpty parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588PushoutLineOccurrenceIndex_region_coverage :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence)
    (index :
      @Equation588PushoutLineOccurrenceIndex parameters ell H
        sequence owner),
    @Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
        sequence owner index ∨
      ¬@Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
            sequence owner index ∧
        ((∀
            (other :
              @Equation588PushoutLineOccurrenceIndex parameters ell H
                sequence owner),
            ¬@Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
                sequence owner other) ∨
          Nonempty.{1}
              (@Equation588EmptyPrefix.{0}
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
                index) ∨
            (Exists.{1}
                fun
                  (gap :
                    @Equation588MaximalEmptyGap.{0}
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
                        sequence owner)) =>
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
                      gap)) ∨
              Nonempty.{1}
                (@Equation588EmptySuffix.{0}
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
                  index)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588PushoutLineOccurrenceIndex_region_coverage parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588PushoutLineOccurrenceIndexEmptyRunRegionOf :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          (owner :
              @Equation588PushoutLine parameters ell H
                sequence) →
            (index :
                @Equation588PushoutLineOccurrenceIndex parameters ell H
                  sequence owner) →
              ¬@Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
                    sequence owner index →
                @Equation588PushoutLineOccurrenceIndexEmptyRunRegion parameters ell H
                  sequence owner index :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588PushoutLineOccurrenceIndexEmptyRunRegionOf parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588PushoutLineOccurrenceIndexRegion :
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
    @Section15StructuralEngine.Equation588PushoutLineOccurrenceIndexRegion parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588PushoutLineOccurrenceIndexRegionOf :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          (owner :
              @Equation588PushoutLine parameters ell H
                sequence) →
            (index :
                @Equation588PushoutLineOccurrenceIndex parameters ell H
                  sequence owner) →
              @Equation588PushoutLineOccurrenceIndexRegion parameters ell H
                sequence owner index :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588PushoutLineOccurrenceIndexRegionOf parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588StrictNonemptyPredecessors.{u_1} :=
  @Section15StructuralEngine.equation588StrictNonemptyPredecessors.{u_1}

theorem equation588StrictNonemptyPredecessors_nonempty_iff.{u_1} :
  ∀ {ι : Type u_1} [inst : Fintype.{u_1} ι] [inst_1 : LinearOrder.{u_1} ι] (NonemptyAt : ι → Prop)
    [inst_2 : DecidablePred.{u_1 + 1} NonemptyAt] (x : ι),
    Finset.Nonempty.{u_1}
        (@equation588StrictNonemptyPredecessors.{u_1} ι inst inst_1 NonemptyAt inst_2 x) ↔
      Exists.{u_1 + 1} fun (y : ι) => NonemptyAt y ∧ LT.lt.{u_1} y x :=
  @Section15StructuralEngine.equation588StrictNonemptyPredecessors_nonempty_iff.{u_1}

noncomputable abbrev equation588StrictNonemptySuccessors.{u_1} :=
  @Section15StructuralEngine.equation588StrictNonemptySuccessors.{u_1}

theorem equation588StrictNonemptySuccessors_nonempty_iff.{u_1} :
  ∀ {ι : Type u_1} [inst : Fintype.{u_1} ι] [inst_1 : LinearOrder.{u_1} ι] (NonemptyAt : ι → Prop)
    [inst_2 : DecidablePred.{u_1 + 1} NonemptyAt] (x : ι),
    Finset.Nonempty.{u_1}
        (@equation588StrictNonemptySuccessors.{u_1} ι inst inst_1 NonemptyAt inst_2 x) ↔
      Exists.{u_1 + 1} fun (y : ι) => NonemptyAt y ∧ LT.lt.{u_1} x y :=
  @Section15StructuralEngine.equation588StrictNonemptySuccessors_nonempty_iff.{u_1}

end Boltzmann.HardSphere
