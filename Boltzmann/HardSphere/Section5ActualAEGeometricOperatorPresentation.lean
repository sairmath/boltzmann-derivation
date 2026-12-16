module

public import Boltzmann.HardSphere.Section5ActualAESourceOutputPresentation
public import Boltzmann.HardSphere.Section5ActualAESourceGeometricOperator

/-!
# Original geometric source operator on physical presentations

The actual weighted raw-fiber comparison and the original mixed-indicator
operator readback give equality of the two original geometric operators.
Each uses its own canonical deletion, physical input chart and full signed
source weight. Both body and stronger source consumers use their proved
raw-output and original-indicator readbacks. The forest sign occurs exactly
once, inside that weight.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE
open Classical MeasureTheory Boltzmann.Molecule
open Definition322323GeometricDynamicsIntegral
open scoped NNReal
noncomputable section

/-- One physical OUTPUT conull set precedes every density in the original
mixed-indicator geometric operator identity. Complete signed source weights,
independently canonical deletions and both original physical charts remain. -/
theorem ae_physicalSourceWeight_geometricOperator_presentation_eq
    {d N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (two : 2 ≤ parameters.Lambda) (tau : PositiveLayerWidth)
    {first second : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N}
    (iso : Definition510Equation525PhysicalExtensionalSourcePresentationIso first second) :
    let firstTarget := definition510Equation525PhysicalForget first
    let secondTarget := definition510Equation525PhysicalForget second
    let firstBoundary := definition510PhysicalCreatedCanonicalCarrierBoundary firstTarget
    let secondBoundary := definition510PhysicalCreatedCanonicalCarrierBoundary secondTarget
    let firstChart := definition510PhysicalCreatedCanonicalInputEquiv firstTarget d
    let secondChart := definition510PhysicalCreatedCanonicalInputEquiv secondTarget d
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        geometricUnsignedOperator firstBoundary.clusters.globalDeletion Identity.equivFin hd positive tau
            (fun initial => physicalSourceWeight hd positive two tau.1 first (firstChart.symm initial) *
              density (firstChart.symm initial)) (firstChart output) =
          geometricUnsignedOperator secondBoundary.clusters.globalDeletion Identity.equivFin hd positive tau
            (fun initial => physicalSourceWeight hd positive two tau.1 second (secondChart.symm initial) *
              density (secondChart.symm initial)) (secondChart output) := by
  dsimp only
  filter_upwards [ae_physicalSourceWeight_raw_fibers_presentation_eq hd positive two tau iso tau.1 le_rfl,
    ae_physicalSourceWeight_geometricUnsignedOperator hd positive two tau first,
    ae_physicalSourceWeight_geometricUnsignedOperator hd positive two tau second]
    with output raw firstRead secondRead
  intro density
  exact (firstRead density).2.symm.trans ((raw density).2.2.trans (secondRead density).2)

namespace Topological

/-- One physical OUTPUT conull set precedes every density in the original
mixed-indicator geometric operator identity. Complete signed source weights,
independently canonical deletions and both original physical charts remain. -/
theorem ae_physicalSourceWeight_geometricOperator_presentation_eq
    {d N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (two : 2 ≤ parameters.Lambda) (tau : PositiveLayerWidth)
    {first second : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N}
    (iso : Definition510Equation525PhysicalExtensionalSourcePresentationIso first second) :
    let firstTarget := definition510Equation525PhysicalForget first
    let secondTarget := definition510Equation525PhysicalForget second
    let firstBoundary := definition510PhysicalCreatedCanonicalCarrierBoundary firstTarget
    let secondBoundary := definition510PhysicalCreatedCanonicalCarrierBoundary secondTarget
    let firstChart := definition510PhysicalCreatedCanonicalInputEquiv firstTarget d
    let secondChart := definition510PhysicalCreatedCanonicalInputEquiv secondTarget d
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        geometricUnsignedOperator firstBoundary.clusters.globalDeletion Identity.equivFin hd positive tau
            (fun initial => physicalSourceWeight hd positive two tau.1 first (firstChart.symm initial) *
              density (firstChart.symm initial)) (firstChart output) =
          geometricUnsignedOperator secondBoundary.clusters.globalDeletion Identity.equivFin hd positive tau
            (fun initial => physicalSourceWeight hd positive two tau.1 second (secondChart.symm initial) *
              density (secondChart.symm initial)) (secondChart output) := by
  dsimp only
  filter_upwards [ae_physicalSourceWeight_raw_fibers_presentation_eq hd positive two tau iso tau.1 le_rfl,
    ae_physicalSourceWeight_geometricUnsignedOperator hd positive two tau first,
    ae_physicalSourceWeight_geometricUnsignedOperator hd positive two tau second]
    with output raw firstRead secondRead
  intro density
  exact (firstRead density).2.symm.trans ((raw density).2.2.trans (secondRead density).2)

end Topological

end
end Boltzmann.HardSphere.Section5ActualAE
