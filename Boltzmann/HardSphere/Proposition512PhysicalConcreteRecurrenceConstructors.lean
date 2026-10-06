module

public import Boltzmann.HardSphere.Proposition512PhysicalConcreteRecurrence
public import Boltzmann.HardSphere.ExactPenroseEquation529CarrierExactNaturality
public import Boltzmann.HardSphere.Proposition512Equation533DensityCovariance

/-!
# Constructors for the physical Proposition 5.12 recurrence boundary

This file connects the carrier-exact equation-(5.29) presentation to the
concrete recurrence boundary for Proposition 5.12.  The Penrose family is
fixed to the literal artificial operator assembled from the presentation.
Global carrier equation-(5.15) covariance is derived from component
naturality and then projected to the normalized exact-regular physical
boundary consumed by the recurrence.  The existing direct upper-class
summability constructor performs the complete upper-orbit summability
argument.

At the first positive paper layer, finite-coordinate covariance of the
preceding truncated density is also derived from the initial-density
permutation symmetry.  The regular integrability premise is stated for the
chart-conjugated physical equation-(5.32) term, so no raw-index chart
compatibility is required.  The constructors below therefore remove only
hypotheses already supplied by proved naturality theorems; all geometric,
dynamical, integrability, and source-assembly inputs remain explicit.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

namespace Definition512PhysicalConcreteRecurrenceBoundary

variable {d s : ℕ} {parameters : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters}
  {decomposition : Definition48GrandCanonicalDecompositionBoundary data}
  {analytic : Definition48CorrelationAnalyticBoundary data decomposition}
  {compatibility : Definition48GrandCanonicalPositiveSignedCompatibility data}
  {realBoundary : Definition48Equation535RealCorrelationBoundary data}
  {i : Fin parameters.L}
  {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
  {sources : Definition536Equation517PhysicalAmbientSourceFamily
    (s := s) data i family}
  {unsignedBlocks :
    Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
      (s := s) data i}
  {realizations :
    Definition57ExactFErrorEquation532UpperRealizationFamily
      d (i.1 + 1) (parameters.definition57ParametersAt i) s
      parameters.epsilon parameters.positiveLayerWidth}
  {actualAssembly :
    Definition538Equation517PhysicalActualErrorPostL1TonelliAssemblyBoundary
      data i family sources unsignedBlocks realizations}

/-- Construct the uniform Proposition-5.12 recurrence boundary with the
Penrose family fixed to the carrier-exact artificial operator of equation
(5.29).

Only component naturality is required: global equation (5.15) is supplied by
`artificialPenroseOperator_equation515` and projected to the recurrence-local
boundary.  The conversion from direct upper-class summability to upper-orbit
summability is delegated unchanged to
`Definition512PhysicalConcreteRecurrenceBoundary.of_upperClassSummable`. -/
def of_equation529CarrierExact_upperClassSummable
    (presentation : Definition510Equation529CarrierExactPresentation
      d (i.1 + 1))
    (componentNaturality :
      Definition510Equation529CarrierExactComponentNaturality presentation)
    (sourceAssembly : ∀ z : PaperConfiguration d s,
      Definition539PhysicalConcreteSourceOrbitAssemblyBoundary data
        decomposition analytic compatibility realBoundary i family sources
          presentation.artificialPenroseOperator unsignedBlocks realizations
            actualAssembly z)
    (densityFinInvariant : Definition57RealDensityFinEquivInvariant
      (definition533PreviousTruncatedDensity data decomposition analytic i))
    (regularIntegrableFamily :
      Definition57ExactFEquation532PhysicalChartedSignedIntegrableFamily
        (parameters.definition57ParametersAt i) s
        presentation.artificialPenroseOperator
        parameters.positiveLayerWidth
        (definition533PreviousTruncatedDensity data decomposition analytic i))
    (upperNaturality : Definition57ExactFErrorEquation532UpperNaturalityFamily
      d (i.1 + 1) (parameters.definition57ParametersAt i) s realizations)
    (upperIntegrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s realizations
        (definition533PreviousTruncatedDensity data decomposition analytic i))
    (upperClassSummable : ∀ z : PaperConfiguration d s,
      Definition511FErrorEquation532UpperSummable
        (parameters.definition57ParametersAt i) s realizations
        upperNaturality
        (definition533PreviousTruncatedDensity data decomposition analytic i)
        (definition57RealDensityMoleculeDataIsoInvariant_of_finEquivInvariant
          (definition533PreviousTruncatedDensity
            data decomposition analytic i)
          densityFinInvariant)
        upperIntegrableFamily z) :
    Definition512PhysicalConcreteRecurrenceBoundary data decomposition
      analytic compatibility realBoundary i family sources
        presentation.artificialPenroseOperator unsignedBlocks realizations
          actualAssembly :=
  Definition512PhysicalConcreteRecurrenceBoundary.of_upperClassSummable
    sourceAssembly
    (definition57ExactFNormalizedPhysicalEquation515_of_carrierExact
      (parameters.definition57ParametersAt i) s
      componentNaturality.artificialPenroseOperator_equation515)
    densityFinInvariant regularIntegrableFamily upperNaturality
    upperIntegrableFamily upperClassSummable

/-- First-positive-layer version of
`of_equation529CarrierExact_upperClassSummable`.

When `i.1 = 0`, the preceding truncated density is the initial density from
equation (1.7).  Its covariance under every finite-coordinate equivalence is
therefore derived by
`definition533PreviousTruncatedDensity_finEquivInvariant_of_firstLayer` and
is not an input to this constructor.  The molecule-data covariance used by
the unsigned upper series is then obtained from this same finite-coordinate
certificate. -/
def of_equation529CarrierExact_upperClassSummable_firstLayer
    (presentation : Definition510Equation529CarrierExactPresentation
      d (i.1 + 1))
    (componentNaturality :
      Definition510Equation529CarrierExactComponentNaturality presentation)
    (firstLayer : i.1 = 0)
    (sourceAssembly : ∀ z : PaperConfiguration d s,
      Definition539PhysicalConcreteSourceOrbitAssemblyBoundary data
        decomposition analytic compatibility realBoundary i family sources
          presentation.artificialPenroseOperator unsignedBlocks realizations
            actualAssembly z)
    (regularIntegrableFamily :
      Definition57ExactFEquation532PhysicalChartedSignedIntegrableFamily
        (parameters.definition57ParametersAt i) s
        presentation.artificialPenroseOperator
        parameters.positiveLayerWidth
        (definition533PreviousTruncatedDensity data decomposition analytic i))
    (upperNaturality : Definition57ExactFErrorEquation532UpperNaturalityFamily
      d (i.1 + 1) (parameters.definition57ParametersAt i) s realizations)
    (upperIntegrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s realizations
        (definition533PreviousTruncatedDensity data decomposition analytic i))
    (upperClassSummable : ∀ z : PaperConfiguration d s,
      Definition511FErrorEquation532UpperSummable
        (parameters.definition57ParametersAt i) s realizations
        upperNaturality
        (definition533PreviousTruncatedDensity data decomposition analytic i)
        (definition57RealDensityMoleculeDataIsoInvariant_of_finEquivInvariant
          (definition533PreviousTruncatedDensity
            data decomposition analytic i)
          (definition533PreviousTruncatedDensity_finEquivInvariant_of_firstLayer
            data decomposition analytic i firstLayer))
        upperIntegrableFamily z) :
    Definition512PhysicalConcreteRecurrenceBoundary data decomposition
      analytic compatibility realBoundary i family sources
        presentation.artificialPenroseOperator unsignedBlocks realizations
          actualAssembly :=
  of_equation529CarrierExact_upperClassSummable presentation
    componentNaturality sourceAssembly
    (definition533PreviousTruncatedDensity_finEquivInvariant_of_firstLayer
      data decomposition analytic i firstLayer)
    regularIntegrableFamily upperNaturality upperIntegrableFamily
    upperClassSummable

end Definition512PhysicalConcreteRecurrenceBoundary

end

end Boltzmann.HardSphere
