module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525ExtensionalSource
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525Sums

/-!
# Paper-facing strict summation transport for equation (5.25)

The paper-facing equation-(5.25) source quotient preserves the printed
structural `(M, F, prec)` data and ignores hidden schedule/trace proof spaces.
This file descends invariant source summands to that extensional quotient and
transports signed summability to strict physical created-target classes under
the explicit extensional bijection boundary.

The boundary remains uninhabited.  This is still the raw all-physical-label
stage of Proposition 5.10, not the later Definition-3.3 quotient and its
non-root-label averaging convention.
-/

@[expose] public section

namespace Boltzmann.HardSphere

noncomputable section

/-- A raw source summand is invariant under the paper-facing structural
source relation. -/
def Definition510Equation525PhysicalExtensionalSourceTermInvariant
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (sourceTerm : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N → ℝ) : Prop :=
  ∀ first second,
    Definition510Equation525PhysicalExtensionalSourceEquivalent first second →
      sourceTerm first = sourceTerm second

/-- Descend an invariant raw source term to paper-facing extensional source
classes. -/
def definition510Equation525PhysicalExtensionalSourceClassTerm
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (sourceTerm : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N → ℝ)
    (invariant :
      Definition510Equation525PhysicalExtensionalSourceTermInvariant
        sourceTerm) :
    Definition510Equation525PhysicalExtensionalSourceClass
        N ell s parameters s_le_N → ℝ :=
  fun sourceClass ↦ Quotient.liftOn sourceClass sourceTerm invariant

@[simp]
theorem definition510Equation525PhysicalExtensionalSourceClassTerm_mk
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (sourceTerm : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N → ℝ)
    (invariant :
      Definition510Equation525PhysicalExtensionalSourceTermInvariant
        sourceTerm)
    (source : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N) :
    definition510Equation525PhysicalExtensionalSourceClassTerm
        sourceTerm invariant
        (definition510Equation525PhysicalExtensionalSourceClass source) =
      sourceTerm source :=
  rfl

/-- Raw source/created compatibility descends to the paper-facing structural
source quotient and the strict created-target quotient. -/
theorem definition510Equation525PhysicalExtensionalClassTerm_compatible
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (sourceTerm : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N → ℝ)
    (createdTerm : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N → ℝ)
    (sourceInvariant :
      Definition510Equation525PhysicalExtensionalSourceTermInvariant
        sourceTerm)
    (createdInvariant :
      Definition510Equation525PhysicalCreatedTermInvariant createdTerm)
    (compatible : Definition510Equation525PhysicalRawTermCompatibility
      sourceTerm createdTerm)
    (sourceClass : Definition510Equation525PhysicalExtensionalSourceClass
      N ell s parameters s_le_N) :
    definition510Equation525PhysicalExtensionalSourceClassTerm
        sourceTerm sourceInvariant sourceClass =
      definition510Equation525PhysicalCreatedClassTerm
        createdTerm createdInvariant
        (definition510Equation525PhysicalForgetExtensionalSourceClass
          sourceClass) := by
  refine Quotient.inductionOn sourceClass ?_
  intro source
  exact compatible source

/-- Signed summability and exact equation-(5.25) reindexing at the
paper-facing structural source quotient. -/
theorem definition510Equation525PhysicalExtensional_summable_and_tsum_eq
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (boundary : Definition510Equation525PhysicalExtensionalBijectionBoundary
      N ell s parameters s_le_N)
    (sourceTerm : Definition510Equation525PhysicalExtensionalSourceClass
      N ell s parameters s_le_N → ℝ)
    (createdTerm : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N → ℝ)
    (compatible : ∀ sourceClass,
      sourceTerm sourceClass =
        createdTerm
          (definition510Equation525PhysicalForgetExtensionalSourceClass
            sourceClass))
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

/-- Fully representative-level paper-facing equation-(5.25) signed-series
reindexing. -/
theorem
    definition510Equation525PhysicalExtensionalRawTerms_summable_and_tsum_eq
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (boundary : Definition510Equation525PhysicalExtensionalBijectionBoundary
      N ell s parameters s_le_N)
    (sourceTerm : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N → ℝ)
    (createdTerm : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N → ℝ)
    (sourceInvariant :
      Definition510Equation525PhysicalExtensionalSourceTermInvariant
        sourceTerm)
    (createdInvariant :
      Definition510Equation525PhysicalCreatedTermInvariant createdTerm)
    (compatible : Definition510Equation525PhysicalRawTermCompatibility
      sourceTerm createdTerm)
    (sourceSummable : Summable
      (definition510Equation525PhysicalExtensionalSourceClassTerm
        sourceTerm sourceInvariant)) :
    Summable
        (definition510Equation525PhysicalCreatedClassTerm
          createdTerm createdInvariant) ∧
      (∑' sourceClass,
          definition510Equation525PhysicalExtensionalSourceClassTerm
            sourceTerm sourceInvariant sourceClass) =
        ∑' createdClass,
          definition510Equation525PhysicalCreatedClassTerm
            createdTerm createdInvariant createdClass :=
  definition510Equation525PhysicalExtensional_summable_and_tsum_eq
    boundary
    (definition510Equation525PhysicalExtensionalSourceClassTerm
      sourceTerm sourceInvariant)
    (definition510Equation525PhysicalCreatedClassTerm
      createdTerm createdInvariant)
    (definition510Equation525PhysicalExtensionalClassTerm_compatible
      sourceTerm createdTerm sourceInvariant createdInvariant compatible)
    sourceSummable

end

end Boltzmann.HardSphere
