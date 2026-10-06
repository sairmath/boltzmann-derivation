module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525Sums
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526Sums

/-!
# Composite strict physical reindexing for equations (5.25)--(5.26)

The two conditional strict physical equivalences compose from complete
equation-(5.25) source-presentation classes to the printed
retained/discarded pair classes of equation (5.26).  This file records that
composite and transports signed summability through both explicit summand
compatibility interfaces.

Both bijection boundaries, every representative-invariance proof, and both
summand compatibility statements remain hypotheses.  The result is still at
the strict all-physical-label presentation layer and does not perform the
later Definition-3.3 non-root-label averaging.
-/

@[expose] public section

namespace Boltzmann.HardSphere

noncomputable section

/-! ## Composite carrier equivalence -/

/-- The exact composite strict physical equivalence underlying the two
successive reindexings (5.25) and (5.26), conditional on both boundaries. -/
def definition510Equation525526PhysicalEquiv
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (equation525 : Definition510Equation525PhysicalBijectionBoundary
      N ell s parameters s_le_N)
    (equation526 : Definition510Equation526PhysicalBijectionBoundary
      N ell s parameters s_le_N) :
    Definition510Equation525PhysicalSourceClass
        N ell s parameters s_le_N ≃
      Definition510Equation526PhysicalPairClass N ell s parameters :=
  equation525.equiv.trans equation526.equiv

/-- The composite first forgets the strict source presentation and then
applies the conditional physical split equivalence. -/
@[simp]
theorem definition510Equation525526PhysicalEquiv_apply
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (equation525 : Definition510Equation525PhysicalBijectionBoundary
      N ell s parameters s_le_N)
    (equation526 : Definition510Equation526PhysicalBijectionBoundary
      N ell s parameters s_le_N)
    (sourceClass : Definition510Equation525PhysicalSourceClass
      N ell s parameters s_le_N) :
    definition510Equation525526PhysicalEquiv
        equation525 equation526 sourceClass =
      equation526.equiv
        (definition510Equation525PhysicalForgetSourceClass sourceClass) :=
  rfl

/-! ## Composite signed-series reindexing -/

/-- Transport signed summability and `tsum` through both strict physical
class reindexings.  The first compatibility uses the source forgetful map;
the second is required on every explicit certified split. -/
theorem definition510Equation525526Physical_summable_and_tsum_eq
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (equation525 : Definition510Equation525PhysicalBijectionBoundary
      N ell s parameters s_le_N)
    (equation526 : Definition510Equation526PhysicalBijectionBoundary
      N ell s parameters s_le_N)
    (sourceTerm : Definition510Equation525PhysicalSourceClass
      N ell s parameters s_le_N → ℝ)
    (createdTerm : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N → ℝ)
    (pairTerm : Definition510Equation526PhysicalPairClass
      N ell s parameters → ℝ)
    (equation525Compatible : ∀ sourceClass,
      sourceTerm sourceClass =
        createdTerm
          (definition510Equation525PhysicalForgetSourceClass sourceClass))
    (equation526Compatible :
      Definition510Equation526PhysicalSplitClassTermCompatibility
        createdTerm pairTerm)
    (sourceSummable : Summable sourceTerm) :
    Summable pairTerm ∧
      (∑' sourceClass, sourceTerm sourceClass) =
        ∑' pairClass, pairTerm pairClass := by
  rcases definition510Equation525Physical_summable_and_tsum_eq
      equation525 sourceTerm createdTerm equation525Compatible sourceSummable
    with ⟨createdSummable, equation525_eq⟩
  rcases definition510Equation526Physical_summable_and_tsum_eq
      equation526 createdTerm pairTerm equation526Compatible createdSummable
    with ⟨pairSummable, equation526_eq⟩
  exact ⟨pairSummable, equation525_eq.trans equation526_eq⟩

/-- Fully representative-level spelling of the composite strict physical
reindexing.  Every raw term has an explicit quotient-invariance proof, and
both paper reindexing steps have separate raw compatibility obligations. -/
theorem definition510Equation525526PhysicalRawTerms_summable_and_tsum_eq
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (equation525 : Definition510Equation525PhysicalBijectionBoundary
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
      Definition510Equation525PhysicalSourceTermInvariant sourceTerm)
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
      (definition510Equation525PhysicalSourceClassTerm
        sourceTerm sourceInvariant)) :
    Summable
        (definition510Equation526PhysicalPairClassTerm
          pairTerm pairInvariant) ∧
      (∑' sourceClass,
          definition510Equation525PhysicalSourceClassTerm
            sourceTerm sourceInvariant sourceClass) =
        ∑' pairClass,
          definition510Equation526PhysicalPairClassTerm
            pairTerm pairInvariant pairClass := by
  rcases definition510Equation525PhysicalRawTerms_summable_and_tsum_eq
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
