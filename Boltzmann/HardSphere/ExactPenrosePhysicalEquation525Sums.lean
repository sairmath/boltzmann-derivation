module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525BijectionBoundary

/-!
# Strict physical summation transport for equation (5.25)

The physical equation-(5.25) source and created-target carriers are quotient
types.  Consequently a representative-level summand may be used on these
carriers only after its invariance under the corresponding strict physical
relation has been proved.

This file records those two descent obligations and the exact signed-series
reindexing obtained from a supplied
`Definition510Equation525PhysicalBijectionBoundary`.  The boundary is not
constructed here.  These are strict all-physical-label presentation sums;
they are not the later Definition-3.3 root-label class sum and contain no
non-root-label averaging argument.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## Descent of representative-level summands -/

/-- A real-valued source summand is invariant under the complete strict
source-presentation relation. -/
def Definition510Equation525PhysicalSourceTermInvariant
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (sourceTerm : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N → ℝ) : Prop :=
  ∀ first second,
    Definition510Equation525PhysicalSourceEquivalent first second →
      sourceTerm first = sourceTerm second

/-- A real-valued created-target summand is invariant under complete
physical-label-preserving molecule isomorphism. -/
def Definition510Equation525PhysicalCreatedTermInvariant
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (createdTerm : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N → ℝ) : Prop :=
  ∀ first second,
    PhysicalLabeledMoleculeEquivalent first.1 second.1 →
      createdTerm first = createdTerm second

/-- Descend an invariant raw source summand to the strict source quotient. -/
def definition510Equation525PhysicalSourceClassTerm
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (sourceTerm : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N → ℝ)
    (invariant : Definition510Equation525PhysicalSourceTermInvariant
      sourceTerm) :
    Definition510Equation525PhysicalSourceClass
        N ell s parameters s_le_N → ℝ :=
  fun sourceClass ↦ Quotient.liftOn sourceClass sourceTerm invariant

/-- The descended source summand evaluates to the raw summand on a displayed
representative. -/
@[simp]
theorem definition510Equation525PhysicalSourceClassTerm_mk
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (sourceTerm : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N → ℝ)
    (invariant : Definition510Equation525PhysicalSourceTermInvariant
      sourceTerm)
    (source : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N) :
    definition510Equation525PhysicalSourceClassTerm sourceTerm invariant
        (definition510Equation525PhysicalSourceClass source) =
      sourceTerm source :=
  rfl

/-- Descend an invariant raw created-target summand to the strict created
quotient. -/
def definition510Equation525PhysicalCreatedClassTerm
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (createdTerm : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N → ℝ)
    (invariant : Definition510Equation525PhysicalCreatedTermInvariant
      createdTerm) :
    Definition510Equation525PhysicalCreatedClass
        N ell s parameters s_le_N → ℝ :=
  fun createdClass ↦ Quotient.liftOn createdClass createdTerm invariant

/-- The descended created-target summand evaluates to the raw summand on a
displayed representative. -/
@[simp]
theorem definition510Equation525PhysicalCreatedClassTerm_mk
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (createdTerm : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N → ℝ)
    (invariant : Definition510Equation525PhysicalCreatedTermInvariant
      createdTerm)
    (target : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N) :
    definition510Equation525PhysicalCreatedClassTerm createdTerm invariant
        (definition510Equation525PhysicalCreatedClass target) =
      createdTerm target :=
  rfl

/-- The representative-level summand compatibility required by equation
(5.25): forgetting the base, forest, and creation certificate does not change
the summand. -/
def Definition510Equation525PhysicalRawTermCompatibility
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (sourceTerm : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N → ℝ)
    (createdTerm : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N → ℝ) : Prop :=
  ∀ source,
    sourceTerm source =
      createdTerm (definition510Equation525PhysicalForget source)

/-- Raw compatibility descends to the two strict quotient-class summands. -/
theorem definition510Equation525PhysicalClassTerm_compatible
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (sourceTerm : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N → ℝ)
    (createdTerm : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N → ℝ)
    (sourceInvariant :
      Definition510Equation525PhysicalSourceTermInvariant sourceTerm)
    (createdInvariant :
      Definition510Equation525PhysicalCreatedTermInvariant createdTerm)
    (compatible : Definition510Equation525PhysicalRawTermCompatibility
      sourceTerm createdTerm)
    (sourceClass : Definition510Equation525PhysicalSourceClass
      N ell s parameters s_le_N) :
    definition510Equation525PhysicalSourceClassTerm
        sourceTerm sourceInvariant sourceClass =
      definition510Equation525PhysicalCreatedClassTerm
        createdTerm createdInvariant
        (definition510Equation525PhysicalForgetSourceClass sourceClass) := by
  refine Quotient.inductionOn sourceClass ?_
  intro source
  exact compatible source

/-! ## Conditional signed-series reindexing -/

/-- Signed summability and exact reindexing along the strict physical
equation-(5.25) equivalence.  Both the bijection and summand compatibility
remain explicit hypotheses. -/
theorem definition510Equation525Physical_summable_and_tsum_eq
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (boundary : Definition510Equation525PhysicalBijectionBoundary
      N ell s parameters s_le_N)
    (sourceTerm : Definition510Equation525PhysicalSourceClass
      N ell s parameters s_le_N → ℝ)
    (createdTerm : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N → ℝ)
    (compatible : ∀ sourceClass,
      sourceTerm sourceClass =
        createdTerm
          (definition510Equation525PhysicalForgetSourceClass sourceClass))
    (sourceSummable : Summable sourceTerm) :
    Summable createdTerm ∧
      (∑' sourceClass, sourceTerm sourceClass) =
        ∑' createdClass, createdTerm createdClass := by
  have compatibleEquiv : ∀ sourceClass,
      sourceTerm sourceClass = createdTerm (boundary.equiv sourceClass) := by
    intro sourceClass
    simpa using compatible sourceClass
  have composedSummable : Summable (createdTerm ∘ boundary.equiv) :=
    sourceSummable.congr compatibleEquiv
  refine ⟨boundary.equiv.summable_iff.mp composedSummable, ?_⟩
  calc
    (∑' sourceClass, sourceTerm sourceClass) =
        ∑' sourceClass, createdTerm (boundary.equiv sourceClass) :=
      tsum_congr compatibleEquiv
    _ = ∑' createdClass, createdTerm createdClass :=
      boundary.equiv.tsum_eq createdTerm

/-- Representative-invariant raw terms supply the compatibility hypothesis
for the strict class-level signed-series reindexing. -/
theorem definition510Equation525PhysicalRawTerms_summable_and_tsum_eq
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (boundary : Definition510Equation525PhysicalBijectionBoundary
      N ell s parameters s_le_N)
    (sourceTerm : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N → ℝ)
    (createdTerm : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N → ℝ)
    (sourceInvariant :
      Definition510Equation525PhysicalSourceTermInvariant sourceTerm)
    (createdInvariant :
      Definition510Equation525PhysicalCreatedTermInvariant createdTerm)
    (compatible : Definition510Equation525PhysicalRawTermCompatibility
      sourceTerm createdTerm)
    (sourceSummable : Summable
      (definition510Equation525PhysicalSourceClassTerm
        sourceTerm sourceInvariant)) :
    Summable
        (definition510Equation525PhysicalCreatedClassTerm
          createdTerm createdInvariant) ∧
      (∑' sourceClass,
          definition510Equation525PhysicalSourceClassTerm
            sourceTerm sourceInvariant sourceClass) =
        ∑' createdClass,
          definition510Equation525PhysicalCreatedClassTerm
            createdTerm createdInvariant createdClass :=
  definition510Equation525Physical_summable_and_tsum_eq
    boundary
    (definition510Equation525PhysicalSourceClassTerm
      sourceTerm sourceInvariant)
    (definition510Equation525PhysicalCreatedClassTerm
      createdTerm createdInvariant)
    (definition510Equation525PhysicalClassTerm_compatible
      sourceTerm createdTerm sourceInvariant createdInvariant compatible)
    sourceSummable

end

end Boltzmann.HardSphere
