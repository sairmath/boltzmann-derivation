module

public import Boltzmann.HardSphere.Section5GeometricWeightedLinearOperator
public import Boltzmann.HardSphere.Section5ActualAEGeometricOperatorPresentation

/-!
# Concrete body operators on the existing physical source quotient

Choose a representative of the existing extensional source class and use
its literal original geometric operator. Existing finite supported fibers
make this a genuine real linear map at every output. Its readbacks to ANY
original representative hold on one output conull set before all densities.
The original raw sum remains absolutely summable there. No pointwise
representative invariance or new source relation is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open Definition322323GeometricDynamicsIntegral
open scoped NNReal
noncomputable section

variable {d N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (two : 2 ≤ parameters.Lambda) (tau : PositiveLayerWidth)

/-- The complete body source supplies an actual original geometric linear
operator, including its forest sign, all paper factors and entire AL weight. -/
def physicalSourceGeometricLinearOperator
    (source : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N) :
    Definition57LinearOperator (Definition51FullConfiguration d N) :=
  geometricWeightedPullbackLinearOperator
    (definition510PhysicalCreatedCanonicalCarrierBoundary
      (definition510Equation525PhysicalForget source)).clusters.globalDeletion
    Identity.equivFin hd positive tau
    (definition510PhysicalCreatedCanonicalInputEquiv
      (definition510Equation525PhysicalForget source) d).toEquiv
    (physicalSourceWeight hd positive two tau.1 source)

/-- A concrete linear operator on the EXISTING physical extensional source
class. The following AE readbacks prove independence of this representative
choice in the exact output sense already established for the raw source. -/
def physicalSourceClassOperator
    (sourceClass : Definition510Equation525PhysicalExtensionalSourceClass N ell s parameters s_le_N) :
    Definition57LinearOperator (Definition51FullConfiguration d N) :=
  physicalSourceGeometricLinearOperator hd positive two tau sourceClass.out

/-- Each original representative reads as the class operator on one output
conull set before every density, retaining its own canonical deletion/chart. -/
theorem ae_physicalSourceClassOperator_eq_geometric
    (source : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        physicalSourceClassOperator hd positive two tau
            (definition510Equation525PhysicalExtensionalSourceClass source) density output =
          physicalSourceGeometricLinearOperator hd positive two tau source density output := by
  obtain ⟨iso⟩ := Quotient.mk_out
    (s := definition510Equation525PhysicalExtensionalSourceRepresentativeSetoid N ell s parameters s_le_N) source
  exact ae_physicalSourceWeight_geometricOperator_presentation_eq hd positive two tau iso

/-- On one output conull set before all densities, the concrete class
operator is the full original physical raw source sum, which is absolutely
summable. No classwise invariance or convergence hypothesis is supplied. -/
theorem ae_physicalSourceClassOperator_eq_raw
    (source : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N) :
    let target := definition510Equation525PhysicalForget source
    let boundary := definition510PhysicalCreatedCanonicalCarrierBoundary target
    let M := definition510Equation525PhysicalCreatedTargetOneLayerMolecule target
    let product := ambientComposedPartialFlowMap hd positive parameters.Lambda parameters.Gamma
      (definition57PhysicalClusterSubsets M boundary.toExactBoundary) tau.1
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        Summable (fun initial : {initial // product initial = output} =>
          |physicalSourceWeight hd positive two tau.1 source initial.1 * density initial.1|) ∧
        physicalSourceClassOperator hd positive two tau
            (definition510Equation525PhysicalExtensionalSourceClass source) density output =
          ∑' initial : {initial // product initial = output},
            physicalSourceWeight hd positive two tau.1 source initial.1 * density initial.1 := by
  filter_upwards [ae_physicalSourceClassOperator_eq_geometric hd positive two tau source,
    ae_physicalSourceWeight_geometricUnsignedOperator hd positive two tau source]
    with output presentation raw
  intro density
  exact ⟨(raw density).1, (presentation density).trans (raw density).2.symm⟩

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
