module

public import Boltzmann.HardSphere.Section5ActualAEClusterNullImage
public import Boltzmann.HardSphere.Section5TopologicalPenroseSource

/-!
# Full physical null images of the actual created source support

The original created-target input chart reads the ACTUAL ambient composed
subset flow at every time. Its volume preservation and the pointwise
supported cluster null-image theorem therefore apply to the original full
ambient carrier. The literal complete source weight implies this same
cluster support, retaining its forest sign and full AL multiplier.

These are forward-null-image results on ALL supported inputs. No initial
exception is deleted from a raw fiber and no mixed reduction is assumed at
exceptional inputs. They supply the required premise for subsequent output
comparisons, not an operator identity by themselves.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE

open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)

/-- The original full physical chart reads the actual ambient cluster flow
on every original line and at every time, including exceptional inputs. -/
theorem physicalCreatedCanonicalInputEquiv_clusterProduct
    (target : Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N)
    (initial : Definition51FullConfiguration d N) (query : ℝ≥0) :
    let boundary := definition510PhysicalCreatedCanonicalCarrierBoundary target
    let M := definition510Equation525PhysicalCreatedTargetOneLayerMolecule target
    definition510PhysicalCreatedCanonicalInputEquiv target d
        (ambientComposedPartialFlowMap hd positive parameters.Lambda parameters.Gamma
          (definition57PhysicalClusterSubsets M boundary.toExactBoundary) query initial) =
      physicalClusterProductTrajectory M boundary.toExactBoundary hd positive
        parameters.Lambda parameters.Gamma initial query := by
  dsimp only
  funext particle
  obtain ⟨line, rfl⟩ := (Identity.equivFin : target.1.data.incidence.Line ≃
    Fin target.1.data.incidence.lineCount).surjective particle
  rw [definition510PhysicalCreatedCanonicalInputEquiv_apply_line]
  simp only [physicalClusterProductTrajectory]
  rfl

namespace Topological

/-- Every outer-null set in the original full physical carrier has a null
image under the actual product on its entire original first-factor support.
All simultaneous inter-cluster event clocks and empty lines are covered. -/
theorem volume_physicalCreatedClusterSupport_image_eq_zero
    (target : Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N)
    (tau query : ℝ≥0) (inWindow : query ∈ Set.Icc 0 tau)
    (bad : Set (Definition51FullConfiguration d N)) (badNull : volume bad = 0) :
    let boundary := definition510PhysicalCreatedCanonicalCarrierBoundary target
    let M := definition510Equation525PhysicalCreatedTargetOneLayerMolecule target
    volume ((ambientComposedPartialFlowMap hd positive parameters.Lambda parameters.Gamma
        (definition57PhysicalClusterSubsets M boundary.toExactBoundary) query) ''
      (bad ∩ {initial | clusterSupportIndicator M boundary.toExactBoundary hd positive
        parameters.Lambda parameters.Gamma tau initial ≠ 0})) = 0 := by
  dsimp only
  let boundary := definition510PhysicalCreatedCanonicalCarrierBoundary target
  let M := definition510Equation525PhysicalCreatedTargetOneLayerMolecule target
  let chart := definition510PhysicalCreatedCanonicalInputEquiv target d
  have preserving := measurePreserving_definition510PhysicalCreatedCanonicalInputEquiv target d
  have inputNull : volume (chart '' bad) = 0 := by
    rw [chart.image_eq_preimage_symm]
    exact (preserving.symm chart).quasiMeasurePreserving.preimage_null badNull
  have reachedNull := volume_physicalClusterProduct_topological_supported_image_eq_zero
    M boundary.toExactBoundary hd positive parameters.Lambda parameters.Gamma
    query inWindow (chart '' bad) inputNull
  have outputNull := preserving.quasiMeasurePreserving.preimage_null reachedNull
  apply measure_mono_null ?_ outputNull
  rintro output ⟨initial, ⟨exceptional, active⟩, rfl⟩
  refine ⟨initial, (clusterSupportIndicator_ne_zero_iff M boundary.toExactBoundary hd positive
    parameters.Lambda parameters.Gamma tau initial).mp active, ?_, ?_⟩
  · have initialized : physicalClusterProductTrajectory M boundary.toExactBoundary hd positive
        parameters.Lambda parameters.Gamma initial 0 = chart initial := by
      have read := physicalCreatedCanonicalInputEquiv_clusterProduct hd positive target initial 0
      dsimp only at read
      rw [ambientComposedPartialFlowMap_zero] at read
      exact read.symm
    rw [initialized]
    exact ⟨initial, exceptional, rfl⟩
  · exact physicalCreatedCanonicalInputEquiv_clusterProduct hd positive target initial query

/-- The complete actual physical source has the required supported null
image on the original ambient carrier. No forest sign, paper factor or AL
factor is removed from the support defining this image. -/
theorem volume_physicalSourceWeight_supported_image_eq_zero
    (two : 2 ≤ parameters.Lambda)
    (source : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N)
    (tau query : ℝ≥0) (inWindow : query ∈ Set.Icc 0 tau)
    (bad : Set (Definition51FullConfiguration d N)) (badNull : volume bad = 0) :
    let target := definition510Equation525PhysicalForget source
    let boundary := definition510PhysicalCreatedCanonicalCarrierBoundary target
    let M := definition510Equation525PhysicalCreatedTargetOneLayerMolecule target
    volume ((ambientComposedPartialFlowMap hd positive parameters.Lambda parameters.Gamma
        (definition57PhysicalClusterSubsets M boundary.toExactBoundary) query) ''
      (bad ∩ {initial | physicalSourceWeight hd positive two tau source initial ≠ 0})) = 0 := by
  dsimp only
  apply measure_mono_null ?_ (volume_physicalCreatedClusterSupport_image_eq_zero hd positive
    (definition510Equation525PhysicalForget source) tau query inWindow bad badNull)
  apply Set.image_mono
  rintro initial ⟨exceptional, active⟩
  refine ⟨exceptional, ?_⟩
  have paperNonzero := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp active).1).2
  exact paperWeight_ne_zero_clusterSupport _ _ hd positive parameters.Lambda parameters.Gamma
    tau initial _ paperNonzero


end Topological

/-- Retained stronger-event support embeds into the body support. -/
theorem volume_physicalCreatedClusterSupport_image_eq_zero
    (target : Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N)
    (tau query : ℝ≥0) (inWindow : query ∈ Set.Icc 0 tau)
    (bad : Set (Definition51FullConfiguration d N)) (badNull : volume bad = 0) :
    let boundary := definition510PhysicalCreatedCanonicalCarrierBoundary target
    let M := definition510Equation525PhysicalCreatedTargetOneLayerMolecule target
    volume ((ambientComposedPartialFlowMap hd positive parameters.Lambda parameters.Gamma
        (definition57PhysicalClusterSubsets M boundary.toExactBoundary) query) ''
      (bad ∩ {initial | clusterSupportIndicator M boundary.toExactBoundary hd positive
        parameters.Lambda parameters.Gamma tau initial ≠ 0})) = 0 := by
  dsimp only
  apply measure_mono_null ?_ (Topological.volume_physicalCreatedClusterSupport_image_eq_zero
    hd positive target tau query inWindow bad badNull)
  apply Set.image_mono
  rintro initial ⟨exceptional, active⟩
  refine ⟨exceptional, ?_⟩
  apply (Topological.clusterSupportIndicator_ne_zero_iff _ _ hd positive
    parameters.Lambda parameters.Gamma tau initial).mpr
  have supported := (clusterSupportIndicator_ne_zero_iff _ _ hd positive
    parameters.Lambda parameters.Gamma tau initial).mp active
  intro cluster
  exact actualTopologicalMoleculeEvent_of_footnoteEvent hd positive (supported cluster)

/-- The complete actual physical source has the required supported null
image on the original ambient carrier. No forest sign, paper factor or AL
factor is removed from the support defining this image. -/
theorem volume_physicalSourceWeight_supported_image_eq_zero
    (two : 2 ≤ parameters.Lambda)
    (source : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N)
    (tau query : ℝ≥0) (inWindow : query ∈ Set.Icc 0 tau)
    (bad : Set (Definition51FullConfiguration d N)) (badNull : volume bad = 0) :
    let target := definition510Equation525PhysicalForget source
    let boundary := definition510PhysicalCreatedCanonicalCarrierBoundary target
    let M := definition510Equation525PhysicalCreatedTargetOneLayerMolecule target
    volume ((ambientComposedPartialFlowMap hd positive parameters.Lambda parameters.Gamma
        (definition57PhysicalClusterSubsets M boundary.toExactBoundary) query) ''
      (bad ∩ {initial | physicalSourceWeight hd positive two tau source initial ≠ 0})) = 0 := by
  dsimp only
  apply measure_mono_null ?_ (volume_physicalCreatedClusterSupport_image_eq_zero hd positive
    (definition510Equation525PhysicalForget source) tau query inWindow bad badNull)
  apply Set.image_mono
  rintro initial ⟨exceptional, active⟩
  refine ⟨exceptional, ?_⟩
  have paperNonzero := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp active).1).2
  exact paperWeight_ne_zero_clusterSupport _ _ hd positive parameters.Lambda parameters.Gamma
    tau initial _ paperNonzero

end

end Boltzmann.HardSphere.Section5ActualAE
