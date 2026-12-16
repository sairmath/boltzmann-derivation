module

public import Boltzmann.HardSphere.Proposition512PhysicalConcreteRecurrenceConstructors
public import Boltzmann.HardSphere.Proposition512PhysicalConcreteRecurrenceDynamicsConstructors
public import Boltzmann.HardSphere.Proposition512PhysicalConcreteRecurrenceHighLevelFiniteSummability
public import Boltzmann.HardSphere.Proposition512PhysicalConcreteRecurrenceSectorConstructors

/-!
# The carrier-exact recurrence routes without an upper-class summability premise

Three routes to the Proposition-5.12 recurrence boundary run through the
carrier-exact equation-(5.29) presentation: the general one, its
first-positive-layer specialization, and the one whose preceding-density
covariance comes from permutation equivariance of the selected truncated
flows.  All three ask the caller for direct upper-class summability at every
paper root.

That premise is a consequence of finiteness of the Definition-5.11 error
quotient, which is how `of_finiteErrorClasses` builds the same boundary.  The
factorized route already had its twin without the premise; the carrier-exact
routes did not.  This module supplies all three.

A fourth route is in the same position: the bounded-factorized exact-sector
route, which assembles each sector's presentation pointwise from an associated
transport and two finite factor products.  Its twin is supplied here as well.

These are removals of a hypothesis, not changes of shape.  Every other input is
carried through verbatim, the Penrose family stays the carrier-exact artificial
operator of equation (5.29), and each conclusion is the same boundary at the
same arguments as the route it mirrors.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

set_option autoImplicit false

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

/-- The general carrier-exact route, with no upper-class summability
premise. -/
def of_equation529CarrierExact_finiteErrorClasses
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
        (definition533PreviousTruncatedDensity data decomposition analytic i)) :
    Definition512PhysicalConcreteRecurrenceBoundary data decomposition
      analytic compatibility realBoundary i family sources
        presentation.artificialPenroseOperator unsignedBlocks realizations
          actualAssembly :=
  Definition512PhysicalConcreteRecurrenceBoundary.of_finiteErrorClasses
    sourceAssembly
    (definition57ExactFNormalizedPhysicalEquation515_of_carrierExact
      (parameters.definition57ParametersAt i) s
      componentNaturality.artificialPenroseOperator_equation515)
    densityFinInvariant regularIntegrableFamily upperNaturality
    upperIntegrableFamily

/-- The first-positive-layer carrier-exact route, with neither a
density-covariance premise nor an upper-class summability premise. -/
def of_equation529CarrierExact_finiteErrorClasses_firstLayer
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
        (definition533PreviousTruncatedDensity data decomposition analytic i)) :
    Definition512PhysicalConcreteRecurrenceBoundary data decomposition
      analytic compatibility realBoundary i family sources
        presentation.artificialPenroseOperator unsignedBlocks realizations
          actualAssembly :=
  of_equation529CarrierExact_finiteErrorClasses presentation
    componentNaturality sourceAssembly
    (definition533PreviousTruncatedDensity_finEquivInvariant_of_firstLayer
      data decomposition analytic i firstLayer)
    regularIntegrableFamily upperNaturality upperIntegrableFamily

/-- The permutation-equivariant carrier-exact route at an arbitrary layer, with
no upper-class summability premise. -/
def of_equation529CarrierExact_permutationEquivariant_finiteErrorClasses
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
        (definition533PreviousTruncatedDensity data decomposition analytic i)) :
    Definition512PhysicalConcreteRecurrenceBoundary data decomposition
      analytic compatibility realBoundary i family sources
        presentation.artificialPenroseOperator unsignedBlocks realizations
          actualAssembly :=
  of_equation529CarrierExact_finiteErrorClasses presentation
    componentNaturality sourceAssembly
    (dynamicsEquivariance.previousTruncatedDensity_finEquivInvariant
      data decomposition analytic i)
    regularIntegrableFamily upperNaturality upperIntegrableFamily

/-- The bounded-factorized exact-sector route, with no upper-class summability
premise.

Flow-map conjugacy and factorwise naturality are still required independently
in each exact sector, and still impose no relation between different values of
`N`. -/
def of_equation529BoundedFactorizedExactSectors_finiteErrorClasses
    (associated : ∀ N : ℕ,
      (M : Definition57BoundedOneLayerMolecule N (i.1 + 1)) →
        Definition57AssociatedTransportRealization d (i.1 + 1) M.1
          parameters.epsilon parameters.positiveLayerWidth)
    (truncatedFactors : ∀ N : ℕ,
      Definition510Equation529BoundedCarrierExactFactorFamily
        d N (i.1 + 1))
    (allowedPrimeFactors : ∀ N : ℕ,
      Definition510Equation529BoundedCarrierExactFactorFamily
        d N (i.1 + 1))
    (flowMap_covariant : ∀
      (N : ℕ)
      (source target : Definition57BoundedOneLayerMolecule N (i.1 + 1))
      (relabeling : Definition57BoundedOrderPreservingNonrootRelabeling
        source target)
      (targetZ : Boltzmann.Configuration d
        target.1.molecule.data.incidence.lineCount),
      definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso
          ((associated N target).flow.flowMap
            parameters.positiveLayerWidth.1 targetZ) =
        (associated N source).flow.flowMap
          parameters.positiveLayerWidth.1
          (definition57MoleculeDataIsoConfigurationEquiv (d := d)
            relabeling.dataIso targetZ))
    (truncated_natural : ∀ N : ℕ,
      Definition510Equation529BoundedCarrierExactFactorNaturality
        (truncatedFactors N))
    (allowedPrime_natural : ∀ N : ℕ,
      Definition510Equation529BoundedCarrierExactFactorNaturality
        (allowedPrimeFactors N))
    (sourceAssembly : ∀ z : PaperConfiguration d s,
      Definition539PhysicalConcreteSourceOrbitAssemblyBoundary data
        decomposition analytic compatibility realBoundary i family sources
          (definition57NIndexedBoundedPenroseExactSectorExtension
            (definition510Equation529NIndexedBoundedArtificialPenroseFamily
              (fun N ↦
                definition510Equation529BoundedFactorizedPresentation
                  (associated N) (truncatedFactors N)
                    (allowedPrimeFactors N))))
          unsignedBlocks realizations actualAssembly z)
    (densityFinInvariant : Definition57RealDensityFinEquivInvariant
      (definition533PreviousTruncatedDensity data decomposition analytic i))
    (regularIntegrableFamily :
      Definition57ExactFEquation532PhysicalChartedSignedIntegrableFamily
        (parameters.definition57ParametersAt i) s
        (definition57NIndexedBoundedPenroseExactSectorExtension
          (definition510Equation529NIndexedBoundedArtificialPenroseFamily
            (fun N ↦
              definition510Equation529BoundedFactorizedPresentation
                (associated N) (truncatedFactors N)
                  (allowedPrimeFactors N))))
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
            (fun N ↦
              definition510Equation529BoundedFactorizedPresentation
                (associated N) (truncatedFactors N)
                  (allowedPrimeFactors N))))
        unsignedBlocks realizations actualAssembly :=
  of_equation529ExactSectors_finiteErrorClasses
    (fun N ↦
      definition510Equation529BoundedFactorizedPresentation
        (associated N) (truncatedFactors N) (allowedPrimeFactors N))
    (fun N ↦
      definition510Equation529BoundedComponentNaturality_ofFactorized
        (flowMap_covariant N) (truncated_natural N)
          (allowedPrime_natural N))
    sourceAssembly densityFinInvariant regularIntegrableFamily
    upperNaturality upperIntegrableFamily

end Definition512PhysicalConcreteRecurrenceBoundary

end

end Boltzmann.HardSphere
