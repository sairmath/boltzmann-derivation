module

public import Boltzmann.HardSphere.ExactPenroseEquation529CarrierExactFlowNaturality
public import Boltzmann.HardSphere.Proposition512PhysicalConcreteRecurrenceDynamicsConstructors

/-!
# Factorized equation-(5.29) constructors for Proposition 5.12

The carrier-exact recurrence constructor can consume the factorized
equation-(5.29) realization directly.  Its equation-(5.15) certificate is
derived from prescribed-flow conjugacy and factorwise naturality of the
equation-(5.10) and `AL'(F)` products.  At a general layer, permutation
equivariance of the selected truncated Section-4 flows also supplies the
preceding-density covariance field.

No carrier-exact factor family, flow conjugacy, integrability, or source
assembly is constructed here; all such data remain explicit.  The regular
Definition-5.11 chart descent is supplied downstream by equation (5.15) and
finite-coordinate density covariance.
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

/-- Construct the uniform physical recurrence boundary from the factorized
carrier-exact equation-(5.29) data, its non-circular flow/factor naturality,
selected truncated-flow permutation equivariance, and the remaining source
and analytic inputs.

The Penrose family in every dependent premise is definitionally the literal
artificial operator of `factorized.toPresentation`.  Regular integrability
is imposed on the chart-conjugated physical equation-(5.32) term, and the
selected-flow symmetry supplies finite-coordinate covariance directly; no
raw-index chart compatibility premise remains. -/
def of_equation529Factorized_permutationEquivariant_upperClassSummable
    (factorized :
      Definition510Equation529CarrierExactFactorizedRealization
        d (i.1 + 1) parameters.epsilon parameters.positiveLayerWidth)
    (factorNaturality :
      Definition510Equation529CarrierExactFactorizedNaturality factorized)
    (dynamicsEquivariance :
      Definition48GrandCanonicalTruncatedDynamicsPermutationEquivariance data)
    (sourceAssembly : ∀ z : PaperConfiguration d s,
      Definition539PhysicalConcreteSourceOrbitAssemblyBoundary data
        decomposition analytic compatibility realBoundary i family sources
          factorized.toPresentation.artificialPenroseOperator unsignedBlocks
            realizations actualAssembly z)
    (regularIntegrableFamily :
      Definition57ExactFEquation532PhysicalChartedSignedIntegrableFamily
        (parameters.definition57ParametersAt i) s
        factorized.toPresentation.artificialPenroseOperator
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
        factorized.toPresentation.artificialPenroseOperator unsignedBlocks
          realizations actualAssembly :=
  of_equation529CarrierExact_permutationEquivariant_upperClassSummable
    factorized.toPresentation factorNaturality.toComponentNaturality
    dynamicsEquivariance sourceAssembly regularIntegrableFamily
    upperNaturality upperIntegrableFamily upperClassSummable

end Definition512PhysicalConcreteRecurrenceBoundary

end

end Boltzmann.HardSphere
