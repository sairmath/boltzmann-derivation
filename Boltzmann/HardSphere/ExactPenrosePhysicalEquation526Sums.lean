module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525Sums
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526BijectionBoundary

/-!
# Strict physical summation transport for equation (5.26)

Equation (5.26) reindexes strict physical created-molecule classes by strict
physical retained/discarded pair classes.  The exact correspondence remains
conditional on `Definition510Equation526PhysicalBijectionBoundary`.

This file makes summand descent and compatibility equally explicit.  A raw
pair summand must be invariant under componentwise all-label-preserving
isomorphism, while raw created and pair terms must agree on every certified
physical split boundary.  Under the supplied bijection boundary these facts
give the signed-series reindexing.

Nothing here constructs the split-span boundary or performs the later
Definition-3.3 non-root-label averaging.
-/

@[expose] public section

namespace Boltzmann.HardSphere

noncomputable section

/-! ## Descent of pair summands -/

/-- A real-valued equation-(5.26) pair summand is invariant under the exact
componentwise strict physical relation. -/
def Definition510Equation526PhysicalPairTermInvariant
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (pairTerm : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters → ℝ) : Prop :=
  ∀ first second,
    Definition510Equation526PhysicalPairEquivalent first second →
      pairTerm first = pairTerm second

/-- Descend an invariant raw pair summand to the strict pair quotient. -/
def definition510Equation526PhysicalPairClassTerm
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (pairTerm : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters → ℝ)
    (invariant : Definition510Equation526PhysicalPairTermInvariant
      pairTerm) :
    Definition510Equation526PhysicalPairClass N ell s parameters → ℝ :=
  fun pairClass ↦ Quotient.liftOn pairClass pairTerm invariant

/-- The descended pair term evaluates to the raw term on a displayed
representative. -/
@[simp]
theorem definition510Equation526PhysicalPairClassTerm_mk
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (pairTerm : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters → ℝ)
    (invariant : Definition510Equation526PhysicalPairTermInvariant pairTerm)
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters) :
    definition510Equation526PhysicalPairClassTerm pairTerm invariant
        (definition510Equation526PhysicalPairClass pair) = pairTerm pair :=
  rfl

/-! ## Split-compatible summands -/

/-- Class-level equation-(5.26) summands agree on every explicit certified
split boundary.  This formulation does not choose a split for a created
class. -/
def Definition510Equation526PhysicalSplitClassTermCompatibility
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (createdTerm : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N → ℝ)
    (pairTerm : Definition510Equation526PhysicalPairClass
      N ell s parameters → ℝ) : Prop :=
  ∀ split : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N,
    createdTerm
        (definition510Equation526PhysicalSplitCreatedProjection split) =
      pairTerm
        (definition510Equation526PhysicalSplitPairProjection split)

/-- Representative-level equation-(5.26) summands agree on the created
target and printed pair produced by every explicit certified split. -/
def Definition510Equation526PhysicalSplitRawTermCompatibility
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (createdTerm : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N → ℝ)
    (pairTerm : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters → ℝ) : Prop :=
  ∀ split : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N,
    createdTerm (definition510Equation525PhysicalForget split.source) =
      pairTerm split.physicalEquation526Pair

/-- Raw split compatibility descends to invariant created and pair quotient
summands. -/
theorem definition510Equation526PhysicalSplitClassTerm_compatible
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (createdTerm : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N → ℝ)
    (pairTerm : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters → ℝ)
    (createdInvariant :
      Definition510Equation525PhysicalCreatedTermInvariant createdTerm)
    (pairInvariant :
      Definition510Equation526PhysicalPairTermInvariant pairTerm)
    (compatible : Definition510Equation526PhysicalSplitRawTermCompatibility
      createdTerm pairTerm) :
    Definition510Equation526PhysicalSplitClassTermCompatibility
      (definition510Equation525PhysicalCreatedClassTerm
        createdTerm createdInvariant)
      (definition510Equation526PhysicalPairClassTerm
        pairTerm pairInvariant) := by
  intro split
  exact compatible split

/-! ## Conditional signed-series reindexing -/

/-- Signed summability and exact reindexing along the strict physical
equation-(5.26) equivalence.  Compatibility is stated on every explicit split
boundary so the theorem also records the intended graph semantics. -/
theorem definition510Equation526Physical_summable_and_tsum_eq
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (boundary : Definition510Equation526PhysicalBijectionBoundary
      N ell s parameters s_le_N)
    (createdTerm : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N → ℝ)
    (pairTerm : Definition510Equation526PhysicalPairClass
      N ell s parameters → ℝ)
    (compatible : Definition510Equation526PhysicalSplitClassTermCompatibility
      createdTerm pairTerm)
    (createdSummable : Summable createdTerm) :
    Summable pairTerm ∧
      (∑' createdClass, createdTerm createdClass) =
        ∑' pairClass, pairTerm pairClass := by
  have compatibleEquiv : ∀ createdClass,
      createdTerm createdClass = pairTerm (boundary.equiv createdClass) := by
    intro createdClass
    rcases boundary.created_surjective createdClass with
      ⟨split, splitCreated_eq⟩
    calc
      createdTerm createdClass =
          createdTerm
            (definition510Equation526PhysicalSplitCreatedProjection split) :=
        congrArg createdTerm splitCreated_eq.symm
      _ = pairTerm
          (definition510Equation526PhysicalSplitPairProjection split) :=
        compatible split
      _ = pairTerm (boundary.equiv createdClass) := by
        rw [← boundary.equiv_split split, splitCreated_eq]
  have composedSummable : Summable (pairTerm ∘ boundary.equiv) :=
    createdSummable.congr compatibleEquiv
  refine ⟨boundary.equiv.summable_iff.mp composedSummable, ?_⟩
  calc
    (∑' createdClass, createdTerm createdClass) =
        ∑' createdClass, pairTerm (boundary.equiv createdClass) :=
      tsum_congr compatibleEquiv
    _ = ∑' pairClass, pairTerm pairClass :=
      boundary.equiv.tsum_eq pairTerm

/-- Invariant raw created and pair terms supply the strict quotient-level
equation-(5.26) signed-series reindexing. -/
theorem definition510Equation526PhysicalRawTerms_summable_and_tsum_eq
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (boundary : Definition510Equation526PhysicalBijectionBoundary
      N ell s parameters s_le_N)
    (createdTerm : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N → ℝ)
    (pairTerm : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters → ℝ)
    (createdInvariant :
      Definition510Equation525PhysicalCreatedTermInvariant createdTerm)
    (pairInvariant :
      Definition510Equation526PhysicalPairTermInvariant pairTerm)
    (compatible : Definition510Equation526PhysicalSplitRawTermCompatibility
      createdTerm pairTerm)
    (createdSummable : Summable
      (definition510Equation525PhysicalCreatedClassTerm
        createdTerm createdInvariant)) :
    Summable
        (definition510Equation526PhysicalPairClassTerm
          pairTerm pairInvariant) ∧
      (∑' createdClass,
          definition510Equation525PhysicalCreatedClassTerm
            createdTerm createdInvariant createdClass) =
        ∑' pairClass,
          definition510Equation526PhysicalPairClassTerm
            pairTerm pairInvariant pairClass :=
  definition510Equation526Physical_summable_and_tsum_eq
    boundary
    (definition510Equation525PhysicalCreatedClassTerm
      createdTerm createdInvariant)
    (definition510Equation526PhysicalPairClassTerm pairTerm pairInvariant)
    (definition510Equation526PhysicalSplitClassTerm_compatible
      createdTerm pairTerm createdInvariant pairInvariant compatible)
    createdSummable

end

end Boltzmann.HardSphere
