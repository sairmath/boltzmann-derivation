module

public import Boltzmann.HardSphere.ExactPenroseEquation529CarrierExactFlowNaturality
public import Boltzmann.HardSphere.Proposition512Equation533DensityTransportNaturality
public import Boltzmann.HardSphere.Proposition512PhysicalConcreteRecurrenceCanonicalBoundedConstructors
public import Boltzmann.HardSphere.Proposition512PhysicalConcreteRecurrenceFiniteSummability

/-!
# High-level finite-summability constructors for Proposition 5.12

The finite exact Definition-5.11 error quotient removes the separate upper
class summability premise from the three theorem-facing equation-(5.29)
recurrence routes: a factorized carrier-exact realization, a general family
of exact particle-number sectors, and the canonical bounded exact-sector
construction.

These adapters preserve every source-assembly, covariance, naturality, and
integrability input of the corresponding legacy constructors.  They delegate
directly to `Definition512PhysicalConcreteRecurrenceBoundary.of_finiteErrorClasses`;
only the former uniform upper-class summability premise is absent.  The
existing `proposition512_physicalRecurrence` theorem remains the endpoint, so
no duplicate Proposition-5.12 conclusion is introduced here.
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

/-! ## Factorized carrier-exact route -/

/-- Construct the uniform physical recurrence boundary from factorized
carrier-exact equation-(5.29) data without a separate upper-class
summability premise.

Factor naturality still supplies carrier-exact equation (5.15), and selected
truncated-flow permutation equivariance still supplies finite-coordinate
covariance of the preceding density.  The source assembly and both regular
and upper analytic families remain explicit. -/
def of_equation529Factorized_permutationEquivariant_finiteErrorClasses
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
        (definition533PreviousTruncatedDensity data decomposition analytic i)) :
    Definition512PhysicalConcreteRecurrenceBoundary data decomposition
      analytic compatibility realBoundary i family sources
        factorized.toPresentation.artificialPenroseOperator unsignedBlocks
          realizations actualAssembly :=
  Definition512PhysicalConcreteRecurrenceBoundary.of_finiteErrorClasses
    sourceAssembly
    (definition57ExactFNormalizedPhysicalEquation515_of_carrierExact
      (parameters.definition57ParametersAt i) s
      factorNaturality.toComponentNaturality.artificialPenroseOperator_equation515)
    (dynamicsEquivariance.previousTruncatedDensity_finEquivInvariant
      data decomposition analytic i)
    regularIntegrableFamily upperNaturality upperIntegrableFamily

/-! ## General exact-sector route -/

/-- Construct the recurrence boundary from bounded equation-(5.29)
presentations and component naturality in every exact particle-number sector,
without a separate upper-class summability premise.

The resulting Penrose family remains the literal total exact-sector
extension.  No global carrier covariance, cross-sector equality, or
cross-sector stabilization law is added. -/
def of_equation529ExactSectors_finiteErrorClasses
    (presentation :
      Definition510Equation529NIndexedBoundedCarrierExactPresentation
        d (i.1 + 1))
    (natural : ∀ N : ℕ,
      Definition510Equation529BoundedCarrierExactComponentNaturality
        (presentation N))
    (sourceAssembly : ∀ z : PaperConfiguration d s,
      Definition539PhysicalConcreteSourceOrbitAssemblyBoundary data
        decomposition analytic compatibility realBoundary i family sources
          (definition57NIndexedBoundedPenroseExactSectorExtension
            (definition510Equation529NIndexedBoundedArtificialPenroseFamily
              presentation))
          unsignedBlocks realizations actualAssembly z)
    (densityFinInvariant : Definition57RealDensityFinEquivInvariant
      (definition533PreviousTruncatedDensity data decomposition analytic i))
    (regularIntegrableFamily :
      Definition57ExactFEquation532PhysicalChartedSignedIntegrableFamily
        (parameters.definition57ParametersAt i) s
        (definition57NIndexedBoundedPenroseExactSectorExtension
          (definition510Equation529NIndexedBoundedArtificialPenroseFamily
            presentation))
        parameters.positiveLayerWidth
        (definition533PreviousTruncatedDensity data decomposition analytic i))
    (upperNaturality : Definition57ExactFErrorEquation532UpperNaturalityFamily
      d (i.1 + 1) (parameters.definition57ParametersAt i) s realizations)
    (upperIntegrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s realizations
        (definition533PreviousTruncatedDensity data decomposition analytic i)) :
    Definition512PhysicalConcreteRecurrenceBoundary data decomposition
      analytic compatibility realBoundary i family sources
        (definition57NIndexedBoundedPenroseExactSectorExtension
          (definition510Equation529NIndexedBoundedArtificialPenroseFamily
            presentation))
        unsignedBlocks realizations actualAssembly :=
  Definition512PhysicalConcreteRecurrenceBoundary.of_finiteErrorClasses
    sourceAssembly
    (definition57ExactFNormalizedPhysicalEquation515_of_equation529ExactSectors
      (parameters.definition57ParametersAt i) s presentation natural)
    densityFinInvariant regularIntegrableFamily upperNaturality
    upperIntegrableFamily

/-! ## Canonical bounded exact-sector route -/

/-- Construct the recurrence boundary directly from the canonical bounded
equation-(5.29) construction in every exact particle-number sector, without a
separate upper-class summability premise.

All canonical deletion, docking, dynamics, transport, and factor naturality
data remain inside `sector`.  Its sectorwise equation-(5.15) theorem supplies
the exact normalized physical covariance consumed by the recurrence. -/
def of_canonicalBoundedExactSectors_finiteErrorClasses
    (sector : Definition510Equation529CanonicalBoundedExactSectorFamily
      d (i.1 + 1) parameters.epsilon parameters.positiveLayerWidth
      (parameters.definition57ParametersAt i).Lambda
      (parameters.definition57ParametersAt i).Gamma)
    (sourceAssembly : ∀ z : PaperConfiguration d s,
      Definition539PhysicalConcreteSourceOrbitAssemblyBoundary data
        decomposition analytic compatibility realBoundary i family sources
          (definition57NIndexedBoundedPenroseExactSectorExtension
            sector.penrose)
          unsignedBlocks realizations actualAssembly z)
    (densityFinInvariant : Definition57RealDensityFinEquivInvariant
      (definition533PreviousTruncatedDensity data decomposition analytic i))
    (regularIntegrableFamily :
      Definition57ExactFEquation532PhysicalChartedSignedIntegrableFamily
        (parameters.definition57ParametersAt i) s
        (definition57NIndexedBoundedPenroseExactSectorExtension
          sector.penrose)
        parameters.positiveLayerWidth
        (definition533PreviousTruncatedDensity data decomposition analytic i))
    (upperNaturality : Definition57ExactFErrorEquation532UpperNaturalityFamily
      d (i.1 + 1) (parameters.definition57ParametersAt i) s realizations)
    (upperIntegrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s realizations
        (definition533PreviousTruncatedDensity data decomposition analytic i)) :
    Definition512PhysicalConcreteRecurrenceBoundary data decomposition
      analytic compatibility realBoundary i family sources
        (definition57NIndexedBoundedPenroseExactSectorExtension
          sector.penrose)
        unsignedBlocks realizations actualAssembly :=
  Definition512PhysicalConcreteRecurrenceBoundary.of_finiteErrorClasses
    sourceAssembly
    (sector.normalizedPhysicalEquation515
      (parameters.definition57ParametersAt i) s)
    densityFinInvariant regularIntegrableFamily upperNaturality
    upperIntegrableFamily

end Definition512PhysicalConcreteRecurrenceBoundary

end

end Boltzmann.HardSphere
