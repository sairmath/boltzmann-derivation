module

public import Boltzmann.HardSphere.Section5ActualAEProductPresentation
public import Boltzmann.HardSphere.Section5ActualAESourcePresentation
public import Boltzmann.HardSphere.Section5TopologicalSourcePresentation
public import Boltzmann.HardSphere.Section5TopologicalSourceGeometricFibers

/-!
# Original weighted source output fibers on physical presentations

The actual cluster products agree pointwise, including exceptional inputs.
Both already proved supported null-image laws remove the initial weight
disagreement from every raw preimage on one output conull set. The existing
actual geometric-fiber result supplies absolute summability. Every original
preimage and the complete signed source weight are retained. The body and
stronger consumers share the same raw-preimage disagreement exclusion proof.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- Shared raw-preimage comparison after excluding both supported images. -/
theorem raw_fibers_eq_of_avoids_weight_disagreement
    {X : Type*} (firstProduct secondProduct : X → X) (firstWeight secondWeight : X → ℝ)
    (products : firstProduct = secondProduct) (output : X)
    (avoidsFirst : output ∉ firstProduct ''
      {initial | firstWeight initial ≠ secondWeight initial ∧ firstWeight initial ≠ 0})
    (avoidsSecond : output ∉ secondProduct ''
      {initial | firstWeight initial ≠ secondWeight initial ∧ secondWeight initial ≠ 0})
    (density : X → ℝ) :
    (∑' initial : {initial // firstProduct initial = output}, firstWeight initial.1 * density initial.1) =
      ∑' initial : {initial // secondProduct initial = output}, secondWeight initial.1 * density initial.1 := by
  rw [← products]
  apply tsum_congr
  intro initial
  have same : firstWeight initial.1 = secondWeight initial.1 := by
    by_contra different
    by_cases firstActive : firstWeight initial.1 ≠ 0
    · exact avoidsFirst ⟨initial.1, ⟨different, firstActive⟩, initial.2⟩
    · have secondActive : secondWeight initial.1 ≠ 0 := by
        intro zero
        exact different ((not_not.mp firstActive).trans zero.symm)
      exact avoidsSecond ⟨initial.1, ⟨different, secondActive⟩, by rw [← products]; exact initial.2⟩
  rw [same]


/-- Complete actual weighted source sums agree under physical presentation
isomorphism on one OUTPUT conull set before ALL real densities. Both original
series are absolutely summable. The fixed query may be anywhere in the
original closed layer, including its endpoints. -/
theorem ae_physicalSourceWeight_raw_fibers_presentation_eq
    {d N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (two : 2 ≤ parameters.Lambda) (tau : PositiveLayerWidth)
    {first second : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N}
    (iso : Definition510Equation525PhysicalExtensionalSourcePresentationIso first second)
    (query : ℝ≥0) (bounded : query ≤ tau.1) :
    let firstTarget := definition510Equation525PhysicalForget first
    let secondTarget := definition510Equation525PhysicalForget second
    let firstProduct := ambientComposedPartialFlowMap hd positive parameters.Lambda parameters.Gamma
      (definition57PhysicalClusterSubsets (definition510Equation525PhysicalCreatedTargetOneLayerMolecule firstTarget)
        (definition510PhysicalCreatedCanonicalCarrierBoundary firstTarget).toExactBoundary) query
    let secondProduct := ambientComposedPartialFlowMap hd positive parameters.Lambda parameters.Gamma
      (definition57PhysicalClusterSubsets (definition510Equation525PhysicalCreatedTargetOneLayerMolecule secondTarget)
        (definition510PhysicalCreatedCanonicalCarrierBoundary secondTarget).toExactBoundary) query
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        Summable (fun initial : {initial // firstProduct initial = output} =>
          |physicalSourceWeight hd positive two tau.1 first initial.1 * density initial.1|) ∧
        Summable (fun initial : {initial // secondProduct initial = output} =>
          |physicalSourceWeight hd positive two tau.1 second initial.1 * density initial.1|) ∧
        (∑' initial : {initial // firstProduct initial = output},
          physicalSourceWeight hd positive two tau.1 first initial.1 * density initial.1) =
          ∑' initial : {initial // secondProduct initial = output},
            physicalSourceWeight hd positive two tau.1 second initial.1 * density initial.1 := by
  dsimp only
  let firstTarget := definition510Equation525PhysicalForget first
  let secondTarget := definition510Equation525PhysicalForget second
  let firstProduct := ambientComposedPartialFlowMap hd positive parameters.Lambda parameters.Gamma
    (definition57PhysicalClusterSubsets (definition510Equation525PhysicalCreatedTargetOneLayerMolecule firstTarget)
      (definition510PhysicalCreatedCanonicalCarrierBoundary firstTarget).toExactBoundary) query
  let secondProduct := ambientComposedPartialFlowMap hd positive parameters.Lambda parameters.Gamma
    (definition57PhysicalClusterSubsets (definition510Equation525PhysicalCreatedTargetOneLayerMolecule secondTarget)
      (definition510PhysicalCreatedCanonicalCarrierBoundary secondTarget).toExactBoundary) query
  let firstWeight := physicalSourceWeight hd positive two tau.1 first
  let secondWeight := physicalSourceWeight hd positive two tau.1 second
  let bad := {initial | firstWeight initial ≠ secondWeight initial}
  have badNull : volume bad = 0 := ae_iff.mp (ae_physicalSourceWeight_presentation_eq hd positive two tau.1 iso)
  have products : firstProduct = secondProduct := by
    funext initial
    exact physicalCreatedClusterProduct_presentation_eq (first := firstTarget) (second := secondTarget)
      hd positive parameters.Lambda parameters.Gamma iso.targetIso query initial
  have firstNull : volume (firstProduct '' (bad ∩ {initial | firstWeight initial ≠ 0})) = 0 :=
    volume_physicalSourceWeight_supported_image_eq_zero hd positive two first tau.1 query ⟨zero_le, bounded⟩ bad badNull
  have secondNull : volume (secondProduct '' (bad ∩ {initial | secondWeight initial ≠ 0})) = 0 :=
    volume_physicalSourceWeight_supported_image_eq_zero hd positive two second tau.1 query ⟨zero_le, bounded⟩ bad badNull
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp firstNull, measure_eq_zero_iff_ae_notMem.mp secondNull,
    ae_physicalSourceWeight_geometric_raw_fibers hd positive two tau first query bounded,
    ae_physicalSourceWeight_geometric_raw_fibers hd positive two tau second query bounded]
    with output avoidsFirst avoidsSecond firstSummable secondSummable
  intro density
  refine ⟨(firstSummable density).1, (secondSummable density).1, ?_⟩
  exact raw_fibers_eq_of_avoids_weight_disagreement firstProduct secondProduct
    firstWeight secondWeight products output avoidsFirst avoidsSecond density

namespace Topological

/-- The full body source has the same raw output invariance and both absolute
summability statements, before all densities on one output conull set. -/
theorem ae_physicalSourceWeight_raw_fibers_presentation_eq
    {d N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (two : 2 ≤ parameters.Lambda) (tau : PositiveLayerWidth)
    {first second : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N}
    (iso : Definition510Equation525PhysicalExtensionalSourcePresentationIso first second)
    (query : ℝ≥0) (bounded : query ≤ tau.1) :
    let firstTarget := definition510Equation525PhysicalForget first
    let secondTarget := definition510Equation525PhysicalForget second
    let firstProduct := ambientComposedPartialFlowMap hd positive parameters.Lambda parameters.Gamma
      (definition57PhysicalClusterSubsets (definition510Equation525PhysicalCreatedTargetOneLayerMolecule firstTarget)
        (definition510PhysicalCreatedCanonicalCarrierBoundary firstTarget).toExactBoundary) query
    let secondProduct := ambientComposedPartialFlowMap hd positive parameters.Lambda parameters.Gamma
      (definition57PhysicalClusterSubsets (definition510Equation525PhysicalCreatedTargetOneLayerMolecule secondTarget)
        (definition510PhysicalCreatedCanonicalCarrierBoundary secondTarget).toExactBoundary) query
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        Summable (fun initial : {initial // firstProduct initial = output} =>
          |physicalSourceWeight hd positive two tau.1 first initial.1 * density initial.1|) ∧
        Summable (fun initial : {initial // secondProduct initial = output} =>
          |physicalSourceWeight hd positive two tau.1 second initial.1 * density initial.1|) ∧
        (∑' initial : {initial // firstProduct initial = output},
          physicalSourceWeight hd positive two tau.1 first initial.1 * density initial.1) =
          ∑' initial : {initial // secondProduct initial = output},
            physicalSourceWeight hd positive two tau.1 second initial.1 * density initial.1 := by
  dsimp only
  let firstTarget := definition510Equation525PhysicalForget first
  let secondTarget := definition510Equation525PhysicalForget second
  let firstProduct := ambientComposedPartialFlowMap hd positive parameters.Lambda parameters.Gamma
    (definition57PhysicalClusterSubsets (definition510Equation525PhysicalCreatedTargetOneLayerMolecule firstTarget)
      (definition510PhysicalCreatedCanonicalCarrierBoundary firstTarget).toExactBoundary) query
  let secondProduct := ambientComposedPartialFlowMap hd positive parameters.Lambda parameters.Gamma
    (definition57PhysicalClusterSubsets (definition510Equation525PhysicalCreatedTargetOneLayerMolecule secondTarget)
      (definition510PhysicalCreatedCanonicalCarrierBoundary secondTarget).toExactBoundary) query
  let firstWeight := physicalSourceWeight hd positive two tau.1 first
  let secondWeight := physicalSourceWeight hd positive two tau.1 second
  let bad := {initial | firstWeight initial ≠ secondWeight initial}
  have badNull : volume bad = 0 := ae_iff.mp (ae_physicalSourceWeight_presentation_eq hd positive two tau.1 iso)
  have products : firstProduct = secondProduct := by
    funext initial
    exact physicalCreatedClusterProduct_presentation_eq (first := firstTarget) (second := secondTarget)
      hd positive parameters.Lambda parameters.Gamma iso.targetIso query initial
  have firstNull : volume (firstProduct '' (bad ∩ {initial | firstWeight initial ≠ 0})) = 0 :=
    volume_physicalSourceWeight_supported_image_eq_zero hd positive two first tau.1 query ⟨zero_le, bounded⟩ bad badNull
  have secondNull : volume (secondProduct '' (bad ∩ {initial | secondWeight initial ≠ 0})) = 0 :=
    volume_physicalSourceWeight_supported_image_eq_zero hd positive two second tau.1 query ⟨zero_le, bounded⟩ bad badNull
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp firstNull, measure_eq_zero_iff_ae_notMem.mp secondNull,
    ae_physicalSourceWeight_geometric_raw_fibers hd positive two tau first query bounded,
    ae_physicalSourceWeight_geometric_raw_fibers hd positive two tau second query bounded]
    with output avoidsFirst avoidsSecond firstSummable secondSummable
  intro density
  refine ⟨(firstSummable density).1, (secondSummable density).1, ?_⟩
  exact raw_fibers_eq_of_avoids_weight_disagreement firstProduct secondProduct
    firstWeight secondWeight products output avoidsFirst avoidsSecond density

end Topological

end
end Boltzmann.HardSphere.Section5ActualAE
