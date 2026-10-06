module

public import Boltzmann.HardSphere.Section5ActualAESourceGeometricFibers
public import Boltzmann.HardSphere.Section5TopologicalPenroseSource

/-!
# Complete actual BODY-source weighted raw output fibers

The existing C1003 body paper weight retains all three factors, its forest
sign and entire AL multiplier. Its nonzero support supplies the actual body
cluster factor. The shared actual null-image and raw-fiber theorem applies
directly, deriving one physical output conull set before every density.
No stronger Footnote-7 event or target flow identity is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open Definition317ActualGeometricDynamics
open scoped NNReal
noncomputable section

/-- Both complete original BODY-source raw endpoint series are absolutely
summable and equal on one OUTPUT conull set before ALL densities, at any
fixed query in the original closed layer. Every source factor is retained. -/
theorem ae_physicalSourceWeight_geometric_raw_fibers
    {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (two : 2 ≤ parameters.Lambda) (tau : PositiveLayerWidth)
    (source : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N)
    (query : ℝ≥0) (bounded : query ≤ tau.1) :
    let target := definition510Equation525PhysicalForget source
    let boundary := definition510PhysicalCreatedCanonicalCarrierBoundary target
    let M := definition510Equation525PhysicalCreatedTargetOneLayerMolecule target
    let chart := definition510PhysicalCreatedCanonicalInputEquiv target d
    let weight := physicalSourceWeight hd positive two tau.1 source
    let product := ambientComposedPartialFlowMap hd positive parameters.Lambda parameters.Gamma
      (definition57PhysicalClusterSubsets M boundary.toExactBoundary) query
    let geometric := fun initial => geometricTrajectory boundary.clusters.globalDeletion
      Identity.equivFin hd positive tau initial query
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        Summable (fun initial : {initial // product initial = output} =>
          |weight initial.1 * density initial.1|) ∧
        Summable (fun initial : {initial // geometric initial = chart output} =>
          |weight (chart.symm initial.1) * density (chart.symm initial.1)|) ∧
        (∑' initial : {initial // product initial = output}, weight initial.1 * density initial.1) =
          ∑' initial : {initial // geometric initial = chart output},
            weight (chart.symm initial.1) * density (chart.symm initial.1) := by
  dsimp only
  apply Section5ActualAE.ae_physicalCreatedWeight_geometric_raw_fibers_of_topological hd positive tau
    (definition510Equation525PhysicalForget source) (physicalSourceWeight hd positive two tau.1 source) _ query bounded
  intro initial active
  have paperNonzero := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp active).1).2
  exact paperWeight_ne_zero_clusterSupport _ _ hd positive parameters.Lambda parameters.Gamma
    tau.1 initial _ paperNonzero

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
