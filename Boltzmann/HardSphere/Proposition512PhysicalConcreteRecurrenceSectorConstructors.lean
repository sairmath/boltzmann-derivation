module

public import Boltzmann.HardSphere.Proposition512PhysicalConcreteRecurrence
public import Boltzmann.HardSphere.Proposition512Equation515BoundedSectorBridge
public import Boltzmann.HardSphere.ExactPenroseEquation529BoundedFactorizedWiring

/-!
# Exact-sector equation-(5.29) constructors for Proposition 5.12

The regular Proposition-5.12 recurrence uses equation (5.15) only on
normalized exact representatives.  Such a representative selects its exact
particle-number sector `N = |M|_p`.  This module therefore connects a bounded
equation-(5.29) presentation in every sector directly to the recurrence-local
covariance boundary.  The total Penrose family is the exact-sector extension
of the pointwise artificial operators; its zero fallback is unreachable on
the normalized representatives consumed by the recurrence.

Only sectorwise component naturality is used.  No global carrier equation
(5.15), equality between distinct sectors, or cross-`N` stabilization law is
assumed.  The source assembly, preceding-density covariance, regular
integrability, and upper-orbit naturality, integrability, and summability
premises remain explicit inputs.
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

/-- Construct the physical Proposition-5.12 recurrence boundary from
bounded equation-(5.29) presentations and component naturality in every
exact particle-number sector.

The Penrose family in the result and in every dependent premise is exactly
the total exact-sector extension of the pointwise artificial operators.  The
sector bridge supplies the normalized physical equation-(5.15) boundary
directly; it does not first assemble the stronger global carrier boundary. -/
def of_equation529ExactSectors_upperClassSummable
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
        (definition57NIndexedBoundedPenroseExactSectorExtension
          (definition510Equation529NIndexedBoundedArtificialPenroseFamily
            presentation))
        unsignedBlocks realizations actualAssembly :=
  Definition512PhysicalConcreteRecurrenceBoundary.of_upperClassSummable
    sourceAssembly
    (definition57ExactFNormalizedPhysicalEquation515_of_equation529ExactSectors
      (parameters.definition57ParametersAt i) s presentation natural)
    densityFinInvariant regularIntegrableFamily upperNaturality
    upperIntegrableFamily upperClassSummable

/-- Specialize `of_equation529ExactSectors_upperClassSummable` to bounded
equation-(5.29) presentations assembled pointwise from an associated
transport and two finite factor products.

Flow-map conjugacy and factorwise naturality are required independently in
each exact sector.  They imply component naturality of that sector's
factorized presentation, without imposing any relation between different
values of `N`. -/
def of_equation529BoundedFactorizedExactSectors_upperClassSummable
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
        (definition57NIndexedBoundedPenroseExactSectorExtension
          (definition510Equation529NIndexedBoundedArtificialPenroseFamily
            (fun N ↦
              definition510Equation529BoundedFactorizedPresentation
                (associated N) (truncatedFactors N)
                  (allowedPrimeFactors N))))
        unsignedBlocks realizations actualAssembly :=
  of_equation529ExactSectors_upperClassSummable
    (fun N ↦
      definition510Equation529BoundedFactorizedPresentation
        (associated N) (truncatedFactors N) (allowedPrimeFactors N))
    (fun N ↦
      definition510Equation529BoundedComponentNaturality_ofFactorized
        (flowMap_covariant N) (truncated_natural N)
          (allowedPrime_natural N))
    sourceAssembly densityFinInvariant regularIntegrableFamily
    upperNaturality upperIntegrableFamily upperClassSummable

end Definition512PhysicalConcreteRecurrenceBoundary

end

end Boltzmann.HardSphere
