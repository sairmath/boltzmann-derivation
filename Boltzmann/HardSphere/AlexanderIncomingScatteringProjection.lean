module

public import Boltzmann.HardSphere.AlexanderIncomingScatteringMeasure

/-!
# The genuine raw regular projection is a Borel embedding

The raw incoming carrier uses the existing regular subtype and ambient Borel
structure. Its forward map is the literal physical quotient projection. The
strict incoming uniqueness theorem makes this map injective. Lusin--Souslin
therefore proves a measurable embedding, without asserting a continuous
incoming section or changing either topology. The actual raw and quotient
flows commute pointwise through this same projection.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open MeasureTheory Set

/-- The literal ordinary lift of a raw regular phase. Its underlying
configuration is definitionally the input, not a choice of quotient section. -/
def alexanderIncomingScatteringRegularOrdinary
    {d N : ℕ} {ε : ℝ} (positive : 0 < ε)
    (Z : OriginalRegularConfiguration d N ε (alexanderIncomingScatteringExceptionalSet positive)) :
    AlexanderOrdinaryConfiguration d N ε :=
  ⟨⟨Z.1, Z.2.1⟩, by
    obtain ⟨z, phase, _member⟩ :=
      (mem_originalRegularSet_incomingScattering_iff positive Z.1).mp Z.2
    change AlexanderOrdinaryCollisionState ε Z.1
    rw [← phase]
    exact z.2⟩

/-- The literal ordinary lift retains both the incoming orientation
and membership of its genuine class in the nonsimultaneous carrier. -/
theorem alexanderIncomingScatteringRegularOrdinary_mem
    {d N : ℕ} {ε : ℝ} (positive : 0 < ε)
    (Z : OriginalRegularConfiguration d N ε (alexanderIncomingScatteringExceptionalSet positive)) :
    alexanderIncomingScatteringRegularOrdinary positive Z ∈
      alexanderIncomingScatteringOrdinaryDomain positive := by
  obtain ⟨z, phase, member⟩ :=
    (mem_originalRegularSet_incomingScattering_iff positive Z.1).mp Z.2
  have same : alexanderIncomingScatteringRegularOrdinary positive Z = z :=
    Subtype.ext (Subtype.ext phase.symm)
  rw [same]
  exact member

/-- The unchanged physical projection of the existing raw regular
subtype into the full ordinary collision quotient. -/
def alexanderIncomingScatteringRegularProjection
    {d N : ℕ} {ε : ℝ} (positive : 0 < ε) :
    OriginalRegularConfiguration d N ε (alexanderIncomingScatteringExceptionalSet positive) →
      AlexanderCollisionQuotient d N ε positive :=
  fun Z => alexanderCollisionQuotientMk positive
    (alexanderIncomingScatteringRegularOrdinary positive Z)

/-- Only the FORWARD physical projection is continuous. -/
theorem continuous_alexanderIncomingScatteringRegularProjection
    {d N : ℕ} {ε : ℝ} (positive : 0 < ε) :
    Continuous (alexanderIncomingScatteringRegularProjection (d := d) (N := N) positive) := by
  apply (continuous_alexanderCollisionQuotientMk positive).comp
  apply Continuous.subtype_mk
  exact continuous_subtype_val.subtype_mk _

/-- Equality of genuine quotient classes recovers literal raw phases
by strict incoming uniqueness, not a cardinality argument. -/
theorem injective_alexanderIncomingScatteringRegularProjection
    {d N : ℕ} {ε : ℝ} (positive : 0 < ε) :
    Function.Injective (alexanderIncomingScatteringRegularProjection (d := d) (N := N) positive) := by
  intro Z W equal
  apply Subtype.ext
  exact congrArg (fun z : AlexanderOrdinaryConfiguration d N ε => z.1.1)
    (alexanderCollisionQuotientMk_injOn_strictIncoming positive
      (alexanderIncomingScatteringRegularOrdinary_mem positive Z).1
      (alexanderIncomingScatteringRegularOrdinary_mem positive W).1 equal)

/-- Lusin--Souslin applies to the EXISTING raw Borel subtype and
unchanged quotient Borel structure. The raw subset is standard Borel
because its exceptional set has been proved closed in ambient space. -/
theorem measurableEmbedding_alexanderIncomingScatteringRegularProjection
    {d N : ℕ} {ε : ℝ} (dimension : 2 ≤ d) (positive : 0 < ε) :
    MeasurableEmbedding (alexanderIncomingScatteringRegularProjection (d := d) (N := N) positive) := by
  letI : BorelSpace (AlexanderCollisionQuotient d N ε positive) :=
    borelSpace_alexanderCollisionQuotient positive
  letI : T1Space (AlexanderCollisionQuotient d N ε positive) :=
    t1Space_alexanderCollisionQuotient positive
  letI : SecondCountableTopology (AlexanderCollisionQuotient d N ε positive) :=
    secondCountableTopology_alexanderCollisionQuotient positive
  letI : StandardBorelSpace (Boltzmann.Configuration d N) :=
    ⟨inferInstance, inferInstance, inferInstance⟩
  letI : StandardBorelSpace (OriginalRegularConfiguration d N ε
      (alexanderIncomingScatteringExceptionalSet positive)) :=
    (measurableSet_originalRegularSet
      (isClosed_alexanderIncomingScatteringExceptionalSet dimension positive)).standardBorel
  exact (continuous_alexanderIncomingScatteringRegularProjection positive).measurable.measurableEmbedding
    (injective_alexanderIncomingScatteringRegularProjection positive)

/-- The actual raw flow and actual quotient flow commute POINTWISE
through this same embedding, at all real times including collisions. -/
theorem alexanderIncomingScatteringRegularProjection_flow
    {d N : ℕ} {ε : ℝ} (positive : 0 < ε) (t : ℝ)
    (Z : OriginalRegularConfiguration d N ε (alexanderIncomingScatteringExceptionalSet positive)) :
    alexanderIncomingScatteringRegularProjection positive
        ⟨alexanderOriginalRealTimeFlow positive t Z.1,
          alexanderIncomingScatteringRegularSet_mapsTo positive t Z.2⟩ =
      alexanderCollisionQuotientRealTimeFlow positive t
        (alexanderIncomingScatteringRegularProjection positive Z) := by
  obtain ⟨Γ, original, _unique, initial⟩ :=
    exists_original_of_mem_incomingScatteringRegularSet positive Z.2
  change alexanderCollisionQuotientMk positive _ =
    alexanderCollisionQuotientRealTimeFlow positive t
      (alexanderCollisionQuotientMk positive (alexanderIncomingScatteringRegularOrdinary positive Z))
  rw [original.quotientFlow_eq positive (alexanderIncomingScatteringRegularOrdinary positive Z) initial t]
  apply congrArg (alexanderCollisionQuotientMk positive)
  apply Subtype.ext
  apply Subtype.ext
  change alexanderOriginalRealTimeFlow positive t Z.1 = Γ t
  rw [← initial, original.rawFlow_eq positive t]

end Boltzmann.HardSphere
