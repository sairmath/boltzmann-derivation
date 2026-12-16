module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525ExtensionalSums
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526Sums

/-!
# Paper-facing composite strict reindexing for equations (5.25)--(5.26)

The structural equation-(5.25) source quotient composes with the conditional
equation-(5.26) created-to-pair equivalence.  This file records the resulting
paper-facing strict all-label source-to-pair equivalence and its signed-series
transport.

Both bijection boundaries and both term-compatibility obligations remain
explicit.  The result precedes the later Definition-3.3 quotient and
non-root-label averaging.
-/

@[expose] public section

namespace Boltzmann.HardSphere

noncomputable section

/-- Composite from paper-facing structural source classes to strict physical
printed pair classes. -/
def definition510Equation525526PhysicalExtensionalEquiv
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (equation525 :
      Definition510Equation525PhysicalExtensionalBijectionBoundary
        N ell s parameters s_le_N)
    (equation526 : Definition510Equation526PhysicalBijectionBoundary
      N ell s parameters s_le_N) :
    Definition510Equation525PhysicalExtensionalSourceClass
        N ell s parameters s_le_N ≃
      Definition510Equation526PhysicalPairClass N ell s parameters :=
  equation525.equiv.trans equation526.equiv

@[simp]
theorem definition510Equation525526PhysicalExtensionalEquiv_apply
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (equation525 :
      Definition510Equation525PhysicalExtensionalBijectionBoundary
        N ell s parameters s_le_N)
    (equation526 : Definition510Equation526PhysicalBijectionBoundary
      N ell s parameters s_le_N)
    (sourceClass : Definition510Equation525PhysicalExtensionalSourceClass
      N ell s parameters s_le_N) :
    definition510Equation525526PhysicalExtensionalEquiv
        equation525 equation526 sourceClass =
      equation526.equiv
        (definition510Equation525PhysicalForgetExtensionalSourceClass
          sourceClass) :=
  rfl

/-- Composite class-level signed-series reindexing through equations (5.25)
and (5.26). -/
theorem
    definition510Equation525526PhysicalExtensional_summable_and_tsum_eq
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (equation525 :
      Definition510Equation525PhysicalExtensionalBijectionBoundary
        N ell s parameters s_le_N)
    (equation526 : Definition510Equation526PhysicalBijectionBoundary
      N ell s parameters s_le_N)
    (sourceTerm : Definition510Equation525PhysicalExtensionalSourceClass
      N ell s parameters s_le_N → ℝ)
    (createdTerm : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N → ℝ)
    (pairTerm : Definition510Equation526PhysicalPairClass
      N ell s parameters → ℝ)
    (equation525Compatible : ∀ sourceClass,
      sourceTerm sourceClass =
        createdTerm
          (definition510Equation525PhysicalForgetExtensionalSourceClass
            sourceClass))
    (equation526Compatible :
      Definition510Equation526PhysicalSplitClassTermCompatibility
        createdTerm pairTerm)
    (sourceSummable : Summable sourceTerm) :
    Summable pairTerm ∧
      (∑' sourceClass, sourceTerm sourceClass) =
        ∑' pairClass, pairTerm pairClass := by
  rcases definition510Equation525PhysicalExtensional_summable_and_tsum_eq
      equation525 sourceTerm createdTerm equation525Compatible sourceSummable
    with ⟨createdSummable, equation525_eq⟩
  rcases definition510Equation526Physical_summable_and_tsum_eq
      equation526 createdTerm pairTerm equation526Compatible createdSummable
    with ⟨pairSummable, equation526_eq⟩
  exact ⟨pairSummable, equation525_eq.trans equation526_eq⟩

/-- Fully representative-level composite paper-facing signed-series
reindexing. -/
theorem
    definition510Equation525526PhysicalExtensionalRawTerms_summable_and_tsum_eq
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (equation525 :
      Definition510Equation525PhysicalExtensionalBijectionBoundary
        N ell s parameters s_le_N)
    (equation526 : Definition510Equation526PhysicalBijectionBoundary
      N ell s parameters s_le_N)
    (sourceTerm : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N → ℝ)
    (createdTerm : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N → ℝ)
    (pairTerm : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters → ℝ)
    (sourceInvariant :
      Definition510Equation525PhysicalExtensionalSourceTermInvariant
        sourceTerm)
    (createdInvariant :
      Definition510Equation525PhysicalCreatedTermInvariant createdTerm)
    (pairInvariant :
      Definition510Equation526PhysicalPairTermInvariant pairTerm)
    (equation525Compatible :
      Definition510Equation525PhysicalRawTermCompatibility
        sourceTerm createdTerm)
    (equation526Compatible :
      Definition510Equation526PhysicalSplitRawTermCompatibility
        createdTerm pairTerm)
    (sourceSummable : Summable
      (definition510Equation525PhysicalExtensionalSourceClassTerm
        sourceTerm sourceInvariant)) :
    Summable
        (definition510Equation526PhysicalPairClassTerm
          pairTerm pairInvariant) ∧
      (∑' sourceClass,
          definition510Equation525PhysicalExtensionalSourceClassTerm
            sourceTerm sourceInvariant sourceClass) =
        ∑' pairClass,
          definition510Equation526PhysicalPairClassTerm
            pairTerm pairInvariant pairClass := by
  rcases
      definition510Equation525PhysicalExtensionalRawTerms_summable_and_tsum_eq
        equation525 sourceTerm createdTerm sourceInvariant createdInvariant
        equation525Compatible sourceSummable
    with ⟨createdSummable, equation525_eq⟩
  rcases definition510Equation526PhysicalRawTerms_summable_and_tsum_eq
      equation526 createdTerm pairTerm createdInvariant pairInvariant
      equation526Compatible createdSummable
    with ⟨pairSummable, equation526_eq⟩
  exact ⟨pairSummable, equation525_eq.trans equation526_eq⟩

end

end Boltzmann.HardSphere
