module

public import Boltzmann.HardSphere.Proposition512PhysicalConcreteRecurrenceConstructors
public import Boltzmann.HardSphere.Proposition512Equation533DensityTransportNaturality

/-!
# Dynamics-natural constructors for Proposition 5.12

This file removes the general-layer density-covariance input from the
carrier-exact Proposition-5.12 constructor when every selected truncated
point map commutes with particle relabeling.  The implication is routed
through equation (4.14) and the preceding truncated correlation to
finite-coordinate covariance.  Molecule-data covariance for the unsigned
upper series is derived from that certificate, while the chart-conjugated
regular term requires no raw-index chart compatibility.  No symmetry of an
arbitrary selected flow is asserted without the explicit equivariance
boundary.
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

/-- Construct the uniform physical recurrence boundary at an arbitrary layer
from carrier-exact equation-(5.29) component naturality, direct upper-class
summability, and permutation equivariance of every selected truncated flow.

The latter premise supplies the preceding-density finite-coordinate
covariance field through the ordered equation-(4.14) product. -/
def of_equation529CarrierExact_permutationEquivariant_upperClassSummable
    (presentation : Definition510Equation529CarrierExactPresentation
      d (i.1 + 1))
    (componentNaturality :
      Definition510Equation529CarrierExactComponentNaturality presentation)
    (dynamicsEquivariance :
      Definition48GrandCanonicalTruncatedDynamicsPermutationEquivariance data)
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
          (dynamicsEquivariance.previousTruncatedDensity_finEquivInvariant
            data decomposition analytic i))
        upperIntegrableFamily z) :
    Definition512PhysicalConcreteRecurrenceBoundary data decomposition
      analytic compatibility realBoundary i family sources
        presentation.artificialPenroseOperator unsignedBlocks realizations
          actualAssembly :=
  of_equation529CarrierExact_upperClassSummable presentation
    componentNaturality sourceAssembly
    (dynamicsEquivariance.previousTruncatedDensity_finEquivInvariant
      data decomposition analytic i)
    regularIntegrableFamily upperNaturality upperIntegrableFamily
    upperClassSummable

end Definition512PhysicalConcreteRecurrenceBoundary

end

end Boltzmann.HardSphere
