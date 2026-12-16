module

public import Boltzmann.HardSphere.Proposition512PhysicalConcreteRecurrenceSectorConstructors
public import Boltzmann.HardSphere.ExactPenroseEquation510CanonicalBoundedOrientedDocking

/-!
# Canonical bounded exact-sector constructors for Proposition 5.12

This module packages the complete conditional equation-(5.10)-to-(5.29)
construction separately in every exact particle-number sector.  Unlike the
generic factorized interface, the truncated dynamics and associated transport
use the same epsilon and layer width.  Endpoint-local normal-form witnesses,
rather than the stronger global normal-form criterion, are the exact geometric
input.  The existing criterion selector is one sufficient way to construct
those witnesses.

Sectorwise canonical coherence and factor naturality derive bounded equation
(5.15), which supplies the normalized physical covariance used by Proposition
5.12.  No cross-sector equality is required.  The concrete source assembly,
density covariance, regular integrability, and upper-error summability remain
explicit inputs to the final recurrence constructor.  This is still the
certified equation-(5.10) factorization: identifying its order factor with the
literal paper `1_prec`, and identifying the candidate `allowedPrime` family
with the paper-specific `AL'(F)` factors, remain separate obligations.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- The complete sectorwise input for the canonical bounded equation-(5.29)
construction at one layer.

Every existence or naturality fact remains a field: bounded all-O deletions,
endpoint normal-form witnesses, partial-dynamics and local-governing
covariance, associated transports and flow conjugacy, and the complete
candidate `AL'(F)` factor family with its factorwise naturality.  The factor
family type alone does not assert the paper-specific `AL'(F)` identification. -/
structure Definition510Equation529CanonicalBoundedExactSectorFamily
    (d ell : ℕ) (epsilon : ℝ) (tau : PositiveLayerWidth)
    (Lambda Gamma : ℕ) where
  rule : (N : ℕ) → Definition51ModifiedEvolutionRule d N epsilon
  truncated : (N : ℕ) →
    Definition53TruncatedPartialDynamicsRealization d N epsilon tau.1
      Lambda Gamma (rule N)
  globalDeletion : (N : ℕ) →
    (M : Definition57BoundedOneLayerMolecule N ell) →
      AllODeletedCMolecule M.1.molecule.data
  associated : (N : ℕ) →
    (M : Definition57BoundedOneLayerMolecule N ell) →
      Definition57AssociatedTransportRealization d ell M.1 epsilon tau
  allowedPrime : (N : ℕ) →
    Definition510Equation529BoundedCarrierExactFactorFamily d N ell
  dockingWitness : (N : ℕ) → ∀
    (source target : Definition57BoundedOneLayerMolecule N ell)
    (relabeling : Definition57BoundedOrderPreservingNonrootRelabeling
      source target),
    Definition57ExactCanonicalDockingWitnessAt
      (globalDeletion N source) (globalDeletion N target) relabeling
  hcovariant : (N : ℕ) → Definition51PartialDynamicsRelabelCovariance
    (truncated N).partialDynamics
  localGoverning : (N : ℕ) →
    Definition57ExactEquation510LocalGoverningEquivariance
      (ell := ell) (truncated N) (hcovariant N)
  flowMap_covariant : ∀
    (N : ℕ)
    (source target : Definition57BoundedOneLayerMolecule N ell)
    (relabeling : Definition57BoundedOrderPreservingNonrootRelabeling
      source target)
    (targetZ : Boltzmann.Configuration d
      target.1.molecule.data.incidence.lineCount),
    definition57MoleculeDataIsoConfigurationEquiv (d := d)
        relabeling.dataIso
        ((associated N target).flow.flowMap tau.1 targetZ) =
      (associated N source).flow.flowMap tau.1
        (definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso targetZ)
  allowedPrime_natural : (N : ℕ) →
    Definition510Equation529BoundedCarrierExactFactorNaturality
      (allowedPrime N)

namespace Definition510Equation529CanonicalBoundedExactSectorFamily

/-- The equation-(5.29) presentation selected in each exact particle-number
sector. -/
def presentation
    {d ell : ℕ} {epsilon : ℝ} {tau : PositiveLayerWidth}
    {Lambda Gamma : ℕ}
    (sector : Definition510Equation529CanonicalBoundedExactSectorFamily
      d ell epsilon tau Lambda Gamma) :
    Definition510Equation529NIndexedBoundedCarrierExactPresentation d ell :=
  fun N ↦
    definition510Equation529BoundedFactorizedPresentation_ofUniform
      (sector.truncated N)
      (definition57ExactCanonicalBoundedUniformCarrierBoundaryFamily
        (sector.globalDeletion N))
      (sector.associated N) (sector.allowedPrime N)

/-- The pointwise artificial Penrose operators of the selected sectors. -/
def penrose
    {d ell : ℕ} {epsilon : ℝ} {tau : PositiveLayerWidth}
    {Lambda Gamma : ℕ}
    (sector : Definition510Equation529CanonicalBoundedExactSectorFamily
      d ell epsilon tau Lambda Gamma) :
    Definition57NIndexedBoundedCarrierExactPenroseFamily d ell :=
  definition510Equation529NIndexedBoundedArtificialPenroseFamily
    sector.presentation

/-- Endpoint witnesses, local event covariance, flow conjugacy, and factor
naturality prove equation (5.15) independently in every bounded sector. -/
theorem equation515
    {d ell : ℕ} {epsilon : ℝ} {tau : PositiveLayerWidth}
    {Lambda Gamma : ℕ}
    (sector : Definition510Equation529CanonicalBoundedExactSectorFamily
      d ell epsilon tau Lambda Gamma)
    (N : ℕ) :
    Definition57BoundedEquation515CarrierExact d N ell
      (sector.penrose N) := by
  simpa [penrose, presentation,
    definition510Equation529NIndexedBoundedArtificialPenroseFamily] using
    (definition510Equation529Bounded_equation515_ofPermutedAmbientCoherence
      (definition57ExactCanonicalBoundedPermutedAmbientCoherenceBoundary
        (sector.globalDeletion N) (sector.hcovariant N)
        (sector.localGoverning N) (sector.dockingWitness N))
      (sector.flowMap_covariant N) (sector.allowedPrime_natural N))

/-- The sectorwise canonical construction supplies the exact normalized
physical covariance consumed by Proposition 5.12. -/
theorem normalizedPhysicalEquation515
    {d ell : ℕ} {epsilon : ℝ} {tau : PositiveLayerWidth}
    {Lambda Gamma : ℕ}
    (sector : Definition510Equation529CanonicalBoundedExactSectorFamily
      d ell epsilon tau Lambda Gamma)
    (parameters : Definition57Parameters) (s : ℕ) :
    Definition57ExactFNormalizedPhysicalEquation515 parameters s
      (definition57NIndexedBoundedPenroseExactSectorExtension
        sector.penrose) :=
  definition57ExactFNormalizedPhysicalEquation515_of_exactSectorFamily
    parameters s sector.penrose sector.equation515

end Definition510Equation529CanonicalBoundedExactSectorFamily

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

/-- Construct the Proposition-5.12 recurrence boundary directly from the
canonical bounded construction in every exact particle-number sector.

The Penrose family in the result and every dependent premise is the literal
exact-sector extension of `sector.penrose`.  Sectorwise equation (5.15) is
derived internally; no global carrier covariance or cross-`N` stability is a
premise. -/
def of_canonicalBoundedExactSectors_upperClassSummable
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
          sector.penrose)
        unsignedBlocks realizations actualAssembly :=
  Definition512PhysicalConcreteRecurrenceBoundary.of_upperClassSummable
    sourceAssembly
    (sector.normalizedPhysicalEquation515
      (parameters.definition57ParametersAt i) s)
    densityFinInvariant regularIntegrableFamily upperNaturality
    upperIntegrableFamily upperClassSummable

end Definition512PhysicalConcreteRecurrenceBoundary

end

end Boltzmann.HardSphere
