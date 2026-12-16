module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526SplitBoundary

/-!
# Conditional physical bijection boundary for equation (5.26)

The paper passes from the created molecule `M_F` in equation (5.25) to the
printed pair `(M, M')` in equation (5.26).  The existing strict physical
split boundary constructs such a pair from one explicit source, creation
trace, and retained/discarded restriction realization.  Different choices
must not produce different quotient indices, and every created class and
printed-pair class must occur, before this local construction becomes the
claimed one-to-one correspondence.

This file expresses that exact missing statement as a span.  An explicit
split boundary has two quotient-valued projections: its forgotten created
class and its printed-pair class.  The equation-(5.26) criterion says that
both projections are surjective and have exactly the same fibers.  This is
equivalent to existence of the compatible quotient bijection, including
choice independence.  Conditional on the criterion, the file constructs
the equivalence, identifies its graph with the split relation, and proves
the two recovery laws.

No inhabitant of the criterion is asserted.  In particular, this file does
not prove existence or uniqueness of retained/discarded restrictions, and
it does not identify the strict all-physical-label quotient with the later
Definition-3.3 quotient.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## The exact split span -/

/-- The created-molecule quotient class underlying one explicit physical
split boundary.  The schedule, trace, and restriction realization are
forgotten. -/
def definition510Equation526PhysicalSplitCreatedProjection
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (split : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N) :
    Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N :=
  definition510Equation525PhysicalForgetClass split.source

/-- The printed-pair quotient class produced by one explicit physical split
boundary. -/
def definition510Equation526PhysicalSplitPairProjection
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (split : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N) :
    Definition510Equation526PhysicalPairClass N ell s parameters :=
  split.physicalEquation526PairClass

@[simp]
theorem definition510Equation526PhysicalSplitCreatedProjection_eq
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (split : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N) :
    definition510Equation526PhysicalSplitCreatedProjection split =
      definition510Equation525PhysicalForgetClass split.source :=
  rfl

@[simp]
theorem definition510Equation526PhysicalSplitPairProjection_eq
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (split : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N) :
    definition510Equation526PhysicalSplitPairProjection split =
      split.physicalEquation526PairClass :=
  rfl

/-- The exact quotient-level split relation for equation (5.26).  A created
class and a pair class are related precisely when one explicit physical
split boundary projects to both of them.  All construction choices remain
existential witnesses in `Prop`. -/
def Definition510Equation526PhysicalSplitRelation
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (createdClass : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N)
    (pairClass : Definition510Equation526PhysicalPairClass
      N ell s parameters) : Prop :=
  ∃ split : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N,
    definition510Equation526PhysicalSplitCreatedProjection split =
        createdClass ∧
      definition510Equation526PhysicalSplitPairProjection split = pairClass

/-- Every explicit physical split boundary is an unconditional witness to
the split relation between its two projections. -/
theorem definition510Equation526PhysicalSplitRelation_of_boundary
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (split : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N) :
    Definition510Equation526PhysicalSplitRelation
      (definition510Equation526PhysicalSplitCreatedProjection split)
      (definition510Equation526PhysicalSplitPairProjection split) :=
  ⟨split, rfl, rfl⟩

/-! ## The exact missing criterion -/

/-- The raw split-span criterion for the physical equation-(5.26)
reindexing.

Both quotient carriers must be covered by explicit split boundaries, and
two boundaries must determine the same created class exactly when they
determine the same printed-pair class.  The forward implication of the
fiber equality is choice independence; the reverse implication is the
injectivity needed for a one-to-one correspondence. -/
def Definition510Equation526PhysicalSplitSpanCriterion
    (N ell s : ℕ) (parameters : Definition57Parameters)
    (s_le_N : s ≤ N) : Prop :=
  Function.Surjective
      (definition510Equation526PhysicalSplitCreatedProjection
        (N := N) (ell := ell) (s := s)
        (parameters := parameters) (s_le_N := s_le_N)) ∧
    Function.Surjective
      (definition510Equation526PhysicalSplitPairProjection
        (N := N) (ell := ell) (s := s)
        (parameters := parameters) (s_le_N := s_le_N)) ∧
    ∀ first second : Definition510Equation525526PhysicalSplitBoundary
        N ell s parameters s_le_N,
      definition510Equation526PhysicalSplitCreatedProjection first =
          definition510Equation526PhysicalSplitCreatedProjection second ↔
        definition510Equation526PhysicalSplitPairProjection first =
          definition510Equation526PhysicalSplitPairProjection second

/-- An extensional formulation of the missing equation-(5.26) statement:
the physical split relation is exactly the graph of some equivalence between
the two strict quotient carriers.

Unlike merely postulating an arbitrary equivalence of the carrier types,
the graph specification forces every image to be realized by an explicit
schedule, trace, and restriction boundary, while ensuring that those choices
are invisible in the quotient result. -/
def Definition510Equation526PhysicalCompatibleBijectionCriterion
    (N ell s : ℕ) (parameters : Definition57Parameters)
    (s_le_N : s ≤ N) : Prop :=
  ∃ correspondence :
      Definition510Equation525PhysicalCreatedClass
          N ell s parameters s_le_N ≃
        Definition510Equation526PhysicalPairClass N ell s parameters,
    ∀ createdClass pairClass,
      Definition510Equation526PhysicalSplitRelation
          createdClass pairClass ↔
        correspondence createdClass = pairClass

/-- The proposition-valued boundary for the strict physical equation-(5.26)
bijection.  It separates coverage, choice independence, and reverse
faithfulness so later proofs can consume exactly the clause they need.

No inhabitant is constructed in this file. -/
structure Definition510Equation526PhysicalBijectionBoundary
    (N ell s : ℕ) (parameters : Definition57Parameters)
    (s_le_N : s ≤ N) : Prop where
  created_surjective : Function.Surjective
    (definition510Equation526PhysicalSplitCreatedProjection
      (N := N) (ell := ell) (s := s)
      (parameters := parameters) (s_le_N := s_le_N))
  pair_surjective : Function.Surjective
    (definition510Equation526PhysicalSplitPairProjection
      (N := N) (ell := ell) (s := s)
      (parameters := parameters) (s_le_N := s_le_N))
  choice_independent :
    ∀ first second : Definition510Equation525526PhysicalSplitBoundary
        N ell s parameters s_le_N,
      definition510Equation526PhysicalSplitCreatedProjection first =
          definition510Equation526PhysicalSplitCreatedProjection second →
        definition510Equation526PhysicalSplitPairProjection first =
          definition510Equation526PhysicalSplitPairProjection second
  pair_faithful :
    ∀ first second : Definition510Equation525526PhysicalSplitBoundary
        N ell s parameters s_le_N,
      definition510Equation526PhysicalSplitPairProjection first =
          definition510Equation526PhysicalSplitPairProjection second →
        definition510Equation526PhysicalSplitCreatedProjection first =
          definition510Equation526PhysicalSplitCreatedProjection second

/-- The split-span criterion is exactly the four-clause physical bijection
boundary. -/
theorem
    definition510Equation526PhysicalSplitSpanCriterion_iff_bijectionBoundary
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} :
    Definition510Equation526PhysicalSplitSpanCriterion
        N ell s parameters s_le_N ↔
      Definition510Equation526PhysicalBijectionBoundary
        N ell s parameters s_le_N := by
  constructor
  · rintro ⟨created_surjective, pair_surjective, sameFiber⟩
    exact
      { created_surjective := created_surjective
        pair_surjective := pair_surjective
        choice_independent := fun first second =>
          (sameFiber first second).1
        pair_faithful := fun first second =>
          (sameFiber first second).2 }
  · intro boundary
    exact ⟨boundary.created_surjective, boundary.pair_surjective,
      fun first second =>
        ⟨boundary.choice_independent first second,
          boundary.pair_faithful first second⟩⟩

namespace Definition510Equation526PhysicalBijectionBoundary

variable {N ell s : ℕ} {parameters : Definition57Parameters}
  {s_le_N : s ≤ N}

/-- Package the exact split-span criterion as the named boundary.  This is
an implication from a supplied proof, not an assertion that the criterion
holds. -/
theorem ofSplitSpanCriterion
    (criterion : Definition510Equation526PhysicalSplitSpanCriterion
      N ell s parameters s_le_N) :
    Definition510Equation526PhysicalBijectionBoundary
      N ell s parameters s_le_N :=
  definition510Equation526PhysicalSplitSpanCriterion_iff_bijectionBoundary.mp
    criterion

/-- A supplied equivalence whose graph is exactly the physical split
relation provides every clause of the named boundary.  This direction is
useful for auditing an independently constructed equation-(5.26)
correspondence. -/
theorem ofCompatibleBijectionCriterion
    (criterion :
      Definition510Equation526PhysicalCompatibleBijectionCriterion
        N ell s parameters s_le_N) :
    Definition510Equation526PhysicalBijectionBoundary
      N ell s parameters s_le_N := by
  rcases criterion with ⟨correspondence, graph_spec⟩
  refine
    { created_surjective := ?_
      pair_surjective := ?_
      choice_independent := ?_
      pair_faithful := ?_ }
  · intro createdClass
    have related : Definition510Equation526PhysicalSplitRelation
        createdClass (correspondence createdClass) :=
      (graph_spec createdClass (correspondence createdClass)).2 rfl
    rcases related with ⟨split, created_eq, _⟩
    exact ⟨split, created_eq⟩
  · intro pairClass
    have related : Definition510Equation526PhysicalSplitRelation
        (correspondence.symm pairClass) pairClass :=
      (graph_spec (correspondence.symm pairClass) pairClass).2
        (correspondence.apply_symm_apply pairClass)
    rcases related with ⟨split, _, pair_eq⟩
    exact ⟨split, pair_eq⟩
  · intro first second created_eq
    have first_graph :=
      (graph_spec
        (definition510Equation526PhysicalSplitCreatedProjection first)
        (definition510Equation526PhysicalSplitPairProjection first)).1
        (definition510Equation526PhysicalSplitRelation_of_boundary first)
    have second_graph :=
      (graph_spec
        (definition510Equation526PhysicalSplitCreatedProjection second)
        (definition510Equation526PhysicalSplitPairProjection second)).1
        (definition510Equation526PhysicalSplitRelation_of_boundary second)
    calc
      definition510Equation526PhysicalSplitPairProjection first =
          correspondence
            (definition510Equation526PhysicalSplitCreatedProjection first) :=
        first_graph.symm
      _ = correspondence
          (definition510Equation526PhysicalSplitCreatedProjection second) :=
        congrArg correspondence created_eq
      _ = definition510Equation526PhysicalSplitPairProjection second :=
        second_graph
  · intro first second pair_eq
    apply correspondence.injective
    have first_graph :=
      (graph_spec
        (definition510Equation526PhysicalSplitCreatedProjection first)
        (definition510Equation526PhysicalSplitPairProjection first)).1
        (definition510Equation526PhysicalSplitRelation_of_boundary first)
    have second_graph :=
      (graph_spec
        (definition510Equation526PhysicalSplitCreatedProjection second)
        (definition510Equation526PhysicalSplitPairProjection second)).1
        (definition510Equation526PhysicalSplitRelation_of_boundary second)
    exact first_graph.trans (pair_eq.trans second_graph.symm)

/-- Recover the raw split-span formulation from the named boundary. -/
theorem splitSpanCriterion
    (boundary : Definition510Equation526PhysicalBijectionBoundary
      N ell s parameters s_le_N) :
    Definition510Equation526PhysicalSplitSpanCriterion
      N ell s parameters s_le_N :=
  definition510Equation526PhysicalSplitSpanCriterion_iff_bijectionBoundary.mpr
    boundary

/-! ## The conditional quotient equivalence -/

/-- A noncomputably selected explicit split above each created class.  Its
only observable use below is through the pair quotient, whose independence
of this choice follows from `choice_independent`. -/
private def selectedSplit
    (boundary : Definition510Equation526PhysicalBijectionBoundary
      N ell s parameters s_le_N)
    (createdClass : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N) :
    Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N :=
  Classical.choose (boundary.created_surjective createdClass)

private theorem selectedSplit_createdProjection
    (boundary : Definition510Equation526PhysicalBijectionBoundary
      N ell s parameters s_le_N)
    (createdClass : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N) :
    definition510Equation526PhysicalSplitCreatedProjection
        (boundary.selectedSplit createdClass) = createdClass :=
  Classical.choose_spec (boundary.created_surjective createdClass)

/-- The choice-independent forward map from a strict physical created class
to its strict physical printed-pair class. -/
def toPairClass
    (boundary : Definition510Equation526PhysicalBijectionBoundary
      N ell s parameters s_le_N)
    (createdClass : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N) :
    Definition510Equation526PhysicalPairClass N ell s parameters :=
  definition510Equation526PhysicalSplitPairProjection
    (boundary.selectedSplit createdClass)

/-- The forward map agrees with the pair produced by every explicit split
boundary, not merely with the noncomputably selected one.  This is the
precise quotient-level choice-independence law. -/
@[simp]
theorem toPairClass_split
    (boundary : Definition510Equation526PhysicalBijectionBoundary
      N ell s parameters s_le_N)
    (split : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N) :
    boundary.toPairClass
        (definition510Equation526PhysicalSplitCreatedProjection split) =
      definition510Equation526PhysicalSplitPairProjection split := by
  apply boundary.choice_independent
  exact boundary.selectedSplit_createdProjection
    (definition510Equation526PhysicalSplitCreatedProjection split)

/-- Reverse faithfulness of split boundaries makes the choice-independent
forward map injective. -/
theorem toPairClass_injective
    (boundary : Definition510Equation526PhysicalBijectionBoundary
      N ell s parameters s_le_N) :
    Function.Injective boundary.toPairClass := by
  intro firstClass secondClass pairClasses_eq
  let firstSplit := boundary.selectedSplit firstClass
  let secondSplit := boundary.selectedSplit secondClass
  have splitPairClasses_eq :
      definition510Equation526PhysicalSplitPairProjection firstSplit =
        definition510Equation526PhysicalSplitPairProjection secondSplit :=
    pairClasses_eq
  have splitCreatedClasses_eq :=
    boundary.pair_faithful firstSplit secondSplit splitPairClasses_eq
  exact (boundary.selectedSplit_createdProjection firstClass).symm.trans
    (splitCreatedClasses_eq.trans
      (boundary.selectedSplit_createdProjection secondClass))

/-- Coverage of printed-pair classes makes the choice-independent forward
map surjective. -/
theorem toPairClass_surjective
    (boundary : Definition510Equation526PhysicalBijectionBoundary
      N ell s parameters s_le_N) :
    Function.Surjective boundary.toPairClass := by
  intro pairClass
  rcases boundary.pair_surjective pairClass with ⟨split, split_eq⟩
  refine ⟨definition510Equation526PhysicalSplitCreatedProjection split, ?_⟩
  exact (boundary.toPairClass_split split).trans split_eq

/-- The exact strict-physical equivalence asserted by equation (5.26),
conditional on the explicit split-span boundary. -/
def equiv
    (boundary : Definition510Equation526PhysicalBijectionBoundary
      N ell s parameters s_le_N) :
    Definition510Equation525PhysicalCreatedClass
        N ell s parameters s_le_N ≃
      Definition510Equation526PhysicalPairClass N ell s parameters :=
  Equiv.ofBijective boundary.toPairClass
    ⟨boundary.toPairClass_injective, boundary.toPairClass_surjective⟩

/-- The forward map of the conditional equivalence is definitionally the
choice-independent map above. -/
@[simp]
theorem equiv_apply
    (boundary : Definition510Equation526PhysicalBijectionBoundary
      N ell s parameters s_le_N)
    (createdClass : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N) :
    boundary.equiv createdClass = boundary.toPairClass createdClass :=
  rfl

/-- Every explicit physical split boundary satisfies the semantic
specification of the conditional equivalence. -/
@[simp]
theorem equiv_split
    (boundary : Definition510Equation526PhysicalBijectionBoundary
      N ell s parameters s_le_N)
    (split : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N) :
    boundary.equiv
        (definition510Equation526PhysicalSplitCreatedProjection split) =
      definition510Equation526PhysicalSplitPairProjection split :=
  boundary.toPairClass_split split

/-! ## Exact graph and recovery laws -/

/-- Conditional on the boundary, the existential physical split relation is
exactly the graph of the quotient equivalence. -/
theorem splitRelation_iff_equiv_eq
    (boundary : Definition510Equation526PhysicalBijectionBoundary
      N ell s parameters s_le_N)
    (createdClass : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N)
    (pairClass : Definition510Equation526PhysicalPairClass
      N ell s parameters) :
    Definition510Equation526PhysicalSplitRelation createdClass pairClass ↔
      boundary.equiv createdClass = pairClass := by
  constructor
  · rintro ⟨split, created_eq, pair_eq⟩
    calc
      boundary.equiv createdClass =
          boundary.equiv
            (definition510Equation526PhysicalSplitCreatedProjection split) :=
        congrArg boundary.equiv created_eq.symm
      _ = definition510Equation526PhysicalSplitPairProjection split :=
        boundary.equiv_split split
      _ = pairClass := pair_eq
  · intro equiv_eq
    rcases boundary.created_surjective createdClass with
      ⟨split, created_eq⟩
    refine ⟨split, created_eq, ?_⟩
    calc
      definition510Equation526PhysicalSplitPairProjection split =
          boundary.equiv
            (definition510Equation526PhysicalSplitCreatedProjection split) :=
        (boundary.equiv_split split).symm
      _ = boundary.equiv createdClass := congrArg boundary.equiv created_eq
      _ = pairClass := equiv_eq

/-- The conditional equivalence and its exact graph theorem recover the
extensional compatible-bijection criterion. -/
theorem compatibleBijectionCriterion
    (boundary : Definition510Equation526PhysicalBijectionBoundary
      N ell s parameters s_le_N) :
    Definition510Equation526PhysicalCompatibleBijectionCriterion
      N ell s parameters s_le_N :=
  ⟨boundary.equiv, boundary.splitRelation_iff_equiv_eq⟩

/-- The split relation is the graph of a quotient equivalence if and only if
the exact physical equation-(5.26) boundary holds.  Thus the boundary does
not hide any stronger assertion than the missing bijection together with
choice-independent split semantics. -/
theorem compatibleBijectionCriterion_iff_bijectionBoundary :
    Definition510Equation526PhysicalCompatibleBijectionCriterion
        N ell s parameters s_le_N ↔
      Definition510Equation526PhysicalBijectionBoundary
        N ell s parameters s_le_N :=
  ⟨ofCompatibleBijectionCriterion,
    fun boundary => boundary.compatibleBijectionCriterion⟩

/-- Each created class is related to a unique printed-pair class. -/
theorem splitRelation_existsUnique_pair
    (boundary : Definition510Equation526PhysicalBijectionBoundary
      N ell s parameters s_le_N)
    (createdClass : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N) :
    ∃! pairClass : Definition510Equation526PhysicalPairClass
        N ell s parameters,
      Definition510Equation526PhysicalSplitRelation
        createdClass pairClass := by
  refine ⟨boundary.equiv createdClass, ?_, ?_⟩
  · exact (boundary.splitRelation_iff_equiv_eq
      createdClass (boundary.equiv createdClass)).2 rfl
  · intro pairClass related
    exact (boundary.splitRelation_iff_equiv_eq
      createdClass pairClass).1 related |>.symm

/-- Each printed-pair class is related to a unique created class. -/
theorem splitRelation_existsUnique_created
    (boundary : Definition510Equation526PhysicalBijectionBoundary
      N ell s parameters s_le_N)
    (pairClass : Definition510Equation526PhysicalPairClass
      N ell s parameters) :
    ∃! createdClass : Definition510Equation525PhysicalCreatedClass
        N ell s parameters s_le_N,
      Definition510Equation526PhysicalSplitRelation
        createdClass pairClass := by
  refine ⟨boundary.equiv.symm pairClass, ?_, ?_⟩
  · apply (boundary.splitRelation_iff_equiv_eq
      (boundary.equiv.symm pairClass) pairClass).2
    exact boundary.equiv.apply_symm_apply pairClass
  · intro createdClass related
    apply boundary.equiv.injective
    calc
      boundary.equiv createdClass = pairClass :=
        (boundary.splitRelation_iff_equiv_eq
          createdClass pairClass).1 related
      _ = boundary.equiv (boundary.equiv.symm pairClass) :=
        (boundary.equiv.apply_symm_apply pairClass).symm

/-- Recovering a created class from its conditional printed-pair image
returns that same created class. -/
@[simp]
theorem recoveredCreatedClass_eq
    (boundary : Definition510Equation526PhysicalBijectionBoundary
      N ell s parameters s_le_N)
    (createdClass : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N) :
    boundary.equiv.symm (boundary.equiv createdClass) = createdClass :=
  boundary.equiv.symm_apply_apply createdClass

/-- Recovering a printed-pair class from its conditional created preimage
returns that same printed-pair class. -/
@[simp]
theorem recoveredPairClass_eq
    (boundary : Definition510Equation526PhysicalBijectionBoundary
      N ell s parameters s_le_N)
    (pairClass : Definition510Equation526PhysicalPairClass
      N ell s parameters) :
    boundary.equiv (boundary.equiv.symm pairClass) = pairClass :=
  boundary.equiv.apply_symm_apply pairClass

/-- Representative-level spelling of the recovery law for an explicit
physical split boundary.  It is equality of quotient classes and asserts no
equality of schedules, traces, or restriction realizations. -/
@[simp]
theorem recoveredSplitCreatedClass_eq
    (boundary : Definition510Equation526PhysicalBijectionBoundary
      N ell s parameters s_le_N)
    (split : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N) :
    boundary.equiv.symm
        (definition510Equation526PhysicalSplitPairProjection split) =
      definition510Equation526PhysicalSplitCreatedProjection split := by
  rw [← boundary.equiv_split split]
  exact boundary.equiv.symm_apply_apply
    (definition510Equation526PhysicalSplitCreatedProjection split)

/-- The conditional equivalence is the unique quotient equivalence
compatible with every explicit split boundary. -/
theorem equiv_unique
    (boundary : Definition510Equation526PhysicalBijectionBoundary
      N ell s parameters s_le_N)
    (candidate :
      Definition510Equation525PhysicalCreatedClass
          N ell s parameters s_le_N ≃
        Definition510Equation526PhysicalPairClass N ell s parameters)
    (compatible : ∀ split :
        Definition510Equation525526PhysicalSplitBoundary
          N ell s parameters s_le_N,
      candidate
          (definition510Equation526PhysicalSplitCreatedProjection split) =
        definition510Equation526PhysicalSplitPairProjection split) :
    candidate = boundary.equiv := by
  ext createdClass
  rcases boundary.created_surjective createdClass with
    ⟨split, created_eq⟩
  calc
    candidate createdClass =
        candidate
          (definition510Equation526PhysicalSplitCreatedProjection split) :=
      congrArg candidate created_eq.symm
    _ = definition510Equation526PhysicalSplitPairProjection split :=
      compatible split
    _ = boundary.equiv
          (definition510Equation526PhysicalSplitCreatedProjection split) :=
      (boundary.equiv_split split).symm
    _ = boundary.equiv createdClass :=
      congrArg boundary.equiv created_eq

end Definition510Equation526PhysicalBijectionBoundary

end

end Boltzmann.HardSphere
