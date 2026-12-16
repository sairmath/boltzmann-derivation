module

public import Boltzmann.HardSphere.Definition537RegularNormalizedRetainedProjection
public import Boltzmann.HardSphere.Proposition512Equation537PhysicalPaperRootRealizedSubsetFactorial

/-!
# Realized regular subset covariance from a pointwise family

The regular counterpart of the equation-(5.37) subset covariance is the
aggregate equality carried by
`Definition537PhysicalPaperRootRealizedRegularSubsetAggregateCovarianceBoundary`:
for every admissible tail subset, the series over its realized placement fiber
equals the series at one supplied representative subset.  This module reduces
that aggregate equality to a pointwise identity, exactly as was done on the
error branch.

Two facts make the reduction possible, and one obstacle has to be assumed.

The first fact is that the term the boundary is instantiated at,
`definition537PhysicalPaperRootSupportedFactorizedRetainedPlacementIntegral`,
depends on its placement only through the realized retained class: the
discarded complement has already been collapsed by the factorization boundary
into an operator indexed by that class.  The broad regular source tail term
does carry an extra discarded-complement coordinate and is indexed by a full
pair class, but the boundary never touches it, so the branches are parallel
here after all.

The second fact is that the regular placement-fiber correspondence over the
broad placement fiber is already available.

The obstacle is genuine and is the one place where the regular branch is
strictly harder than the error branch.  The realized placement fiber puts
support into the type, as a `Set.range` membership of its retained class, while
the error boundary keeps support in a premise that its reduction passes through
untouched.  So the transported realized placement cannot even be written down
without knowing that the ambient label action preserves that range membership.
`Definition537PhysicalPaperRootRealizedRegularNormalizationSupport` records
that as a named hypothesis.  It is not proved here; discharging it would need
an ambient label action on the equation-(5.25) created classes together with
functoriality of the chosen equation-(5.26) split under relabeling.

This is a change of shape and it increases the assumption count from one to
two.  Nothing becomes unconditional.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

set_option autoImplicit false

noncomputable section

/-! ## The support-transport hypothesis -/

/-- The ambient label action preserves realized paper-root support of a
regular retained class.

The realized placement fiber is cut out of the broad one by exactly this
membership, so the transport of a realized placement needs it.  Stating it
without reference to a tail subset makes one hypothesis serve both directions
of the round trip.

Not proved here.  Discharging it needs an ambient label action on the
equation-(5.25) paper-root created classes and functoriality of the chosen
equation-(5.26) split under relabeling.  Both are now carried out:
`definition537PhysicalPaperRootRealizedRegularNormalizationSupport_of_createdTransport`
derives this condition from the creation-trace transport obligation, which is
more primitive but is still an assumption. -/
def Definition537PhysicalPaperRootRealizedRegularNormalizationSupport
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {n : ℕ} {s_le_ambient : s ≤ s + n}
    (source : Definition536Equation517PhysicalAmbientSourceData
      data i family (s + n) s_le_ambient) : Prop :=
  ∀ (retained : Definition510Equation517PhysicalRegularRetainedClass
      (s + n) (i.1 + 1) s (parameters.definition57ParametersAt i))
    (sigma : Equiv.Perm ℕ)
    (admissible :
      Definition537AmbientNormalizationPermutation (s + n) s sigma),
    retained ∈ Set.range
        (definition510Equation517PhysicalPaperRootRealizedRegularPairToRetained
          (s_le_N := s_le_ambient) source.core.two_le_Lambda) →
      (⟨Definition510Equation517PhysicalRetainedClass.normalize retained.1
            sigma admissible,
          definition510Equation517PhysicalRetainedClassIsRegular_normalize
            retained.1 sigma admissible retained.2⟩ :
        Definition510Equation517PhysicalRegularRetainedClass
          (s + n) (i.1 + 1) s (parameters.definition57ParametersAt i)) ∈
        Set.range
          (definition510Equation517PhysicalPaperRootRealizedRegularPairToRetained
            (s_le_N := s_le_ambient) source.core.two_le_Lambda)

/-! ## The realized placement-fiber correspondence -/

/-- Move a realized regular placement over the first admissible tail subset to
one over the second.

The underlying broad transport is the already available regular one; the
support component is exactly the assumed transport hypothesis. -/
def definition537PhysicalPaperRootRealizedRegularTailPlacementFiberNormalize
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {n : ℕ} {s_le_ambient : s ≤ s + n}
    {source : Definition536Equation517PhysicalAmbientSourceData
      data i family (s + n) s_le_ambient}
    (support :
      Definition537PhysicalPaperRootRealizedRegularNormalizationSupport source)
    {definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s}
    (first second : Definition537PhysicalRegularAdmissibleTailSubset
      n definition511Class)
    (placement :
      Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
        source first) :
    Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
      source second :=
  ⟨definition537PhysicalRegularTailPlacementFiberNormalize first second
      placement.1,
    support placement.1.1.1
      (definition537TailSubsetNormalizationNatPermutation s first second)
      (definition537TailSubsetNormalizationNatPermutation_admissible s first
        second)
      placement.2⟩

/-- The realized regular placement fibers over any two admissible tail subsets
are equivalent, given the support-transport hypothesis.

The round trip is the common retained-quotient one, so the two directions are
mutually inverse for the same reason as on the broad fiber; the support
components are propositions and never obstruct extensionality. -/
def definition537PhysicalPaperRootRealizedRegularTailPlacementFiberNormalizeEquiv
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {n : ℕ} {s_le_ambient : s ≤ s + n}
    {source : Definition536Equation517PhysicalAmbientSourceData
      data i family (s + n) s_le_ambient}
    (support :
      Definition537PhysicalPaperRootRealizedRegularNormalizationSupport source)
    {definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s}
    (first second : Definition537PhysicalRegularAdmissibleTailSubset
      n definition511Class) :
    Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
        source first ≃
      Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
        source second where
  toFun placement :=
    definition537PhysicalPaperRootRealizedRegularTailPlacementFiberNormalize
      support first second placement
  invFun placement :=
    definition537PhysicalPaperRootRealizedRegularTailPlacementFiberNormalize
      support second first placement
  left_inv placement := by
    refine Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext ?_)))
    exact Definition510Equation517PhysicalRetainedClass.normalize_roundTrip
      placement.1.1.1.1 first second (congrArg Subtype.val placement.1.2)
  right_inv placement := by
    refine Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext ?_)))
    exact Definition510Equation517PhysicalRetainedClass.normalize_roundTrip
      placement.1.1.1.1 second first (congrArg Subtype.val placement.1.2)

/-! ## The pointwise covariance interface -/

/-- Pointwise covariance of the supported factorized retained placement
integrand between two admissible tail subsets.

The two sides use the same tail configuration; only the realized placement
moves, along the correspondence above. -/
def Definition537PhysicalPaperRootRealizedRegularSubsetPointwiseCovariance
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s) (n : ℕ)
    (penroseBlock : Definition510Equation517PhysicalRegularRetainedClass
        (s + n) (i.1 + 1) s (parameters.definition57ParametersAt i) →
      Definition57LinearOperator (Definition51FullConfiguration d (s + n)))
    (factorization :
      Definition537PhysicalPaperRootRealizedRegularSourceFactorizationFamilyBoundary
        data i family sources n penroseBlock)
    (support :
      Definition537PhysicalPaperRootRealizedRegularNormalizationSupport
        (sources (s + n) (by omega)))
    {definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s}
    (subset target : Definition537PhysicalRegularAdmissibleTailSubset
      n definition511Class) : Prop :=
  ∀ (placement :
      Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
        (sources (s + n) (by omega)) subset)
    (tail : Boltzmann.Configuration d n),
    definition537PhysicalPaperRootSupportedFactorizedRetainedSourceTailTerm
        data i family sources z n penroseBlock factorization placement tail =
      definition537PhysicalPaperRootSupportedFactorizedRetainedSourceTailTerm
        data i family sources z n penroseBlock factorization
        (definition537PhysicalPaperRootRealizedRegularTailPlacementFiberNormalize
          support subset target placement)
        tail

/-! ## The aggregate equality and the boundary -/

/-- Pointwise covariance transports the complete realized placement series.

The placement index is changed by the realized correspondence, and the
integrands are then equal by hypothesis. -/
theorem definition537PhysicalPaperRootSupportedFactorizedRetainedPlacementIntegral_tsum_eq_of_pointwiseCovariance
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s) (n : ℕ)
    (penroseBlock : Definition510Equation517PhysicalRegularRetainedClass
        (s + n) (i.1 + 1) s (parameters.definition57ParametersAt i) →
      Definition57LinearOperator (Definition51FullConfiguration d (s + n)))
    (factorization :
      Definition537PhysicalPaperRootRealizedRegularSourceFactorizationFamilyBoundary
        data i family sources n penroseBlock)
    (support :
      Definition537PhysicalPaperRootRealizedRegularNormalizationSupport
        (sources (s + n) (by omega)))
    {definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s}
    (subset target : Definition537PhysicalRegularAdmissibleTailSubset
      n definition511Class)
    (covariance :
      Definition537PhysicalPaperRootRealizedRegularSubsetPointwiseCovariance
        data i family sources z n penroseBlock factorization support subset
        target) :
    (∑' placement :
        Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
          (sources (s + n) (by omega)) subset,
      definition537PhysicalPaperRootSupportedFactorizedRetainedPlacementIntegral
        data i family sources z n penroseBlock factorization subset
        placement) =
      ∑' placement :
          Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
            (sources (s + n) (by omega)) target,
        definition537PhysicalPaperRootSupportedFactorizedRetainedPlacementIntegral
          data i family sources z n penroseBlock factorization target
          placement := by
  classical
  have reindexed :=
    (definition537PhysicalPaperRootRealizedRegularTailPlacementFiberNormalizeEquiv
      support subset target).tsum_eq
      (fun placement :
          Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
            (sources (s + n) (by omega)) target ↦
        definition537PhysicalPaperRootSupportedFactorizedRetainedPlacementIntegral
          data i family sources z n penroseBlock factorization target
          placement)
  refine Eq.trans ?_ reindexed
  refine tsum_congr fun placement ↦ ?_
  exact congrArg
    (fun integrand : Boltzmann.Configuration d n → ℝ ↦
      ∫ tail, integrand tail ∂volume)
    (funext fun tail ↦ covariance placement tail)

/-- Construct the realized regular subset aggregate covariance boundary from
the pointwise covariance family.

Only the shape of the assumption changes, and the assumption count goes from
one to two: the aggregate equality is replaced by a pointwise family together
with the support-transport hypothesis.  Neither is proved. -/
theorem Definition537PhysicalPaperRootRealizedRegularSubsetAggregateCovarianceBoundary.of_pointwiseCovariance
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    {z : Boltzmann.Configuration d s} {n : ℕ}
    {penroseBlock : Definition510Equation517PhysicalRegularRetainedClass
        (s + n) (i.1 + 1) s (parameters.definition57ParametersAt i) →
      Definition57LinearOperator (Definition51FullConfiguration d (s + n))}
    {factorization :
      Definition537PhysicalPaperRootRealizedRegularSourceFactorizationFamilyBoundary
        data i family sources n penroseBlock}
    (support :
      Definition537PhysicalPaperRootRealizedRegularNormalizationSupport
        (sources (s + n) (by omega)))
    {definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s}
    (representativeSubset : Definition537PhysicalRegularAdmissibleTailSubset
      n definition511Class)
    (covariance : ∀ subset : Definition537PhysicalRegularAdmissibleTailSubset
        n definition511Class,
      Definition537PhysicalPaperRootRealizedRegularSubsetPointwiseCovariance
        data i family sources z n penroseBlock factorization support subset
        representativeSubset) :
    Definition537PhysicalPaperRootRealizedRegularSubsetAggregateCovarianceBoundary
      (sources (s + n) (by omega)) definition511Class representativeSubset
      (definition537PhysicalPaperRootSupportedFactorizedRetainedPlacementIntegral
        data i family sources z n penroseBlock factorization) where
  subset_tsum_eq_representative subset :=
    definition537PhysicalPaperRootSupportedFactorizedRetainedPlacementIntegral_tsum_eq_of_pointwiseCovariance
      data i family sources z n penroseBlock factorization support subset
      representativeSubset (covariance subset)

end

end Boltzmann.HardSphere
