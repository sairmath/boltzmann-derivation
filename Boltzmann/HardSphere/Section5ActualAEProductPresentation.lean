module

public import Boltzmann.HardSphere.Section5ActualAECanonicalPresentation

/-!
# Actual cluster-product flow on physical created presentations

Existing canonical cluster docking identifies the literal physical subsets.
The actual disjoint product therefore uses the same selected subset path
at every particle, including exceptional inputs and every query time.
No molecule-event support, total flow certificate or AE replacement is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE
open Classical Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- Equal physical particle sets read the same actual selected partial value. -/
theorem partial_value_congr
    {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (first second : Definition51ParticleSubset N)
    (same : first = second) (time : ℝ≥0) (initial : Definition51FullConfiguration d N)
    (label : Definition46ParticleLabel N) (left : label ∈ first) (right : label ∈ second) :
    partialTrajectory hd positive Lambda Gamma first (definition51RestrictConfiguration first initial)
        time ⟨label, left⟩ =
      partialTrajectory hd positive Lambda Gamma second (definition51RestrictConfiguration second initial)
        time ⟨label, right⟩ := by
  subst second
  rfl

/-- Reindex an actual disjoint partial product by identical physical subsets. -/
theorem product_reindex
    {d N k j : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (first : Definition51DisjointParticleSubsets N k)
    (second : Definition51DisjointParticleSubsets N j) (indices : Fin k ≃ Fin j)
    (subsets : ∀ index, first.subset index = second.subset (indices index))
    (time : ℝ≥0) (initial : Definition51FullConfiguration d N) :
    ambientComposedPartialFlowMap hd positive Lambda Gamma first time initial =
      ambientComposedPartialFlowMap hd positive Lambda Gamma second time initial := by
  funext label
  by_cases active : ∃ index, label ∈ first.subset index
  · obtain ⟨index, member⟩ := active
    have targetMember : label ∈ second.subset (indices index) := subsets index ▸ member
    rw [ambientComposedPartialFlowMap_apply_mem hd positive Lambda Gamma first time initial index label member,
      ambientComposedPartialFlowMap_apply_mem hd positive Lambda Gamma second time initial (indices index) label targetMember]
    exact partial_value_congr hd positive Lambda Gamma _ _ (subsets index) time initial label member targetMember
  · have inactive : ¬ ∃ index, label ∈ second.subset index := by
      rintro ⟨index, member⟩
      obtain ⟨source, rfl⟩ := indices.surjective index
      exact active ⟨source, (subsets source).symm ▸ member⟩
    simp only [ambientComposedPartialFlowMap, dite_eq_right active, dite_eq_right inactive]

/-- The original ambient actual cluster products are equal at every input
and time under a complete physical-label presentation isomorphism.
Independently chosen deletions and all isolated particle lines are retained. -/
theorem physicalCreatedClusterProduct_presentation_eq
    {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {first second : Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N}
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (iso : PhysicalLabeledMoleculeIso first.1 second.1)
    (time : ℝ≥0) (initial : Definition51FullConfiguration d N) :
    ambientComposedPartialFlowMap hd positive Lambda Gamma
        (definition57PhysicalClusterSubsets
          (definition510Equation525PhysicalCreatedTargetOneLayerMolecule first)
          (definition510PhysicalCreatedCanonicalCarrierBoundary first).toExactBoundary) time initial =
      ambientComposedPartialFlowMap hd positive Lambda Gamma
        (definition57PhysicalClusterSubsets
          (definition510Equation525PhysicalCreatedTargetOneLayerMolecule second)
          (definition510PhysicalCreatedCanonicalCarrierBoundary second).toExactBoundary) time initial := by
  let clusters := iso.dataIso.incidenceIso.deletedClusterEquiv
  let firstM := definition510Equation525PhysicalCreatedTargetOneLayerMolecule first
  let secondM := definition510Equation525PhysicalCreatedTargetOneLayerMolecule second
  let indices := (Fintype.equivFin (Definition57ExactCluster firstM.molecule)).symm.trans
    (clusters.trans (Fintype.equivFin (Definition57ExactCluster secondM.molecule)))
  apply product_reindex hd positive Lambda Gamma _ _ indices _ time initial
  intro index
  let cluster := (Fintype.equivFin (Definition57ExactCluster firstM.molecule)).symm index
  have same := (physicalCreatedClusterDocking iso cluster).particleSet_eq
  rw [physicalCreatedInducedPermutation_eq_refl iso] at same
  have image : Finset.image (Equiv.refl (Definition46ParticleLabel N))
      ((definition510PhysicalCreatedCanonicalCarrierBoundary first).toExactBoundary.clusters.molecule cluster).particleSet =
      ((definition510PhysicalCreatedCanonicalCarrierBoundary first).toExactBoundary.clusters.molecule cluster).particleSet := by
    exact Finset.image_id
  rw [image] at same
  change ((definition510PhysicalCreatedCanonicalCarrierBoundary first).toExactBoundary.clusters.molecule cluster).particleSet =
    ((definition510PhysicalCreatedCanonicalCarrierBoundary second).toExactBoundary.clusters.molecule
      ((Fintype.equivFin (Definition57ExactCluster secondM.molecule)).symm
        ((Fintype.equivFin (Definition57ExactCluster secondM.molecule)) (clusters cluster)))).particleSet
  rw [Equiv.symm_apply_apply]
  exact same.symm

end
end Boltzmann.HardSphere.Section5ActualAE
