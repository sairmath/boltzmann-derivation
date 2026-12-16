module

public import Boltzmann.HardSphere.Section5RetainedCanonicalGeometricHistory
public import Boltzmann.HardSphere.Section5RetainedCanonicalFlow

/-!
# The retained molecule's geometric update in the full physical space

Use the existing injected geometric flow with the literal physical inclusion.
The old closed history comparison and retained-only component comparison give
the desired update on one original input conull set.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open Definition317ActualGeometricDynamics Definition322323GeometricDynamicsIntegral
open scoped NNReal
noncomputable section

variable {N ell : ℕ} (M : Definition57OneLayerMolecule ell)
  (deleted : AllODeletedCMolecule M.molecule.data)
  (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

/-- The actual molecule flow updates exactly its unchanged physical labels. -/
def canonicalGeometricUpdate (query : ℝ≥0) (initial : Definition51FullConfiguration d N) :
    Definition51FullConfiguration d N :=
  (definition51FullConfigurationEquiv d N).symm
    (Section5GeometricFlowInjection.injectedFlow deleted Identity.equivFin hd positive tau query
      (canonicalPhysicalInputEmbedding M bounds) (definition51FullConfigurationEquiv d N initial))

/-- Every selected particle reads the molecule's own geometric trajectory. -/
theorem canonicalGeometricUpdate_line (query : ℝ≥0) (initial : Definition51FullConfiguration d N)
    (line : M.molecule.data.incidence.Line) :
    canonicalGeometricUpdate M deleted bounds hd positive tau query initial
        ⟨M.molecule.labels line, bounds line⟩ =
      geometricTrajectory deleted Identity.equivFin hd positive tau
        (canonicalPhysicalInput M bounds initial) query (Identity.equivFin line) := by
  change Section5GeometricFlowInjection.injectedFlow deleted Identity.equivFin hd positive tau query
    (canonicalPhysicalInputEmbedding M bounds) (definition51FullConfigurationEquiv d N initial)
    (definition46ParticleLabelEquivFin N ⟨M.molecule.labels line, bounds line⟩) = _
  have inputEq : (fun p => definition51FullConfigurationEquiv d N initial
      (canonicalPhysicalInputEmbedding M bounds p)) = canonicalPhysicalInput M bounds initial := by
    funext particle
    exact congrArg initial ((definition46ParticleLabelEquivFin N).symm_apply_apply _)
  have labelEq : canonicalPhysicalInputEmbedding M bounds (Identity.equivFin line) =
      definition46ParticleLabelEquivFin N ⟨M.molecule.labels line, bounds line⟩ := by
    simp only [canonicalPhysicalInputEmbedding, Function.Embedding.coeFn_mk, Equiv.symm_apply_apply]
  have read := Section5GeometricFlowInjection.injectedFlow_on deleted Identity.equivFin hd positive tau query
    (canonicalPhysicalInputEmbedding M bounds) (definition51FullConfigurationEquiv d N initial)
    (Identity.equivFin line)
  rw [geometricAllOTrajectory_eq, inputEq, labelEq] at read
  exact read

/-- Every particle outside the actual molecule is unchanged. -/
theorem canonicalGeometricUpdate_outside (query : ℝ≥0) (initial : Definition51FullConfiguration d N)
    (label : Definition46ParticleLabel N) (absent : label.1 ∉ M.molecule.labels.labelSet) :
    canonicalGeometricUpdate M deleted bounds hd positive tau query initial label = initial label := by
  have outside : definition46ParticleLabelEquivFin N label ∉ Set.range (canonicalPhysicalInputEmbedding M bounds) := by
    rintro ⟨particle, same⟩
    have labels := (definition46ParticleLabelEquivFin N).injective same
    exact absent ((M.molecule.labels.mem_labelSet _).mpr
      ⟨Identity.equivFin.symm particle, congrArg Subtype.val labels⟩)
  change Section5GeometricFlowInjection.injectedFlow deleted Identity.equivFin hd positive tau query
    (canonicalPhysicalInputEmbedding M bounds) (definition51FullConfigurationEquiv d N initial)
    (definition46ParticleLabelEquivFin N label) = _
  rw [Section5GeometricFlowInjection.injectedFlow, dite_eq_right outside]
  exact congrArg initial ((definition46ParticleLabelEquivFin N).symm_apply_apply label)

/-- A trajectory comparison identifies the complete ambient update,
including the original untouched complementary coordinates. -/
theorem canonicalGeometricUpdate_eq_partial_of_history
    (query : ℝ≥0) (initial : Definition51FullConfiguration d N)
    (Lambda Gamma : ℕ)
    (same : geometricTrajectory deleted Identity.equivFin hd positive tau
        (canonicalPhysicalInput M bounds initial) query =
      physicalClusterProductTrajectory M
        (definition57ExactCanonicalCarrierBoundary_of_labels M deleted bounds M.molecule.labels.injective)
        hd positive Lambda Gamma initial query) :
    canonicalGeometricUpdate M deleted bounds hd positive tau query initial =
      ambientComposedPartialFlowMap hd positive Lambda Gamma
        (definition57PhysicalClusterSubsets M
          (definition57ExactCanonicalCarrierBoundary_of_labels M deleted bounds M.molecule.labels.injective))
        query initial := by
  let boundary := definition57ExactCanonicalCarrierBoundary_of_labels M deleted bounds M.molecule.labels.injective
  funext label
  by_cases member : label.1 ∈ M.molecule.labels.labelSet
  · obtain ⟨line, lineEq⟩ := (M.molecule.labels.mem_labelSet _).mp member
    have labelEq : (⟨M.molecule.labels line, bounds line⟩ : Definition46ParticleLabel N) = label := Subtype.ext lineEq
    rw [← labelEq, canonicalGeometricUpdate_line, same]
    change ambientComposedPartialFlowMap hd positive Lambda Gamma
      (definition57PhysicalClusterSubsets M boundary) query initial
      (boundary.ambient.lineLabelEquiv (Identity.equivFin.symm (Identity.equivFin line))).1 = _
    rw [Equiv.symm_apply_apply]
    rfl
  · rw [canonicalGeometricUpdate_outside M deleted bounds hd positive tau query initial label member]
    have inactive : ¬ ∃ index, label ∈ (definition57PhysicalClusterSubsets M boundary).subset index := by
      rintro ⟨index, inCluster⟩
      let cluster := (Fintype.equivFin (Definition57ExactCluster M.molecule)).symm index
      obtain ⟨line, lineEq⟩ := (boundary.clusters.molecule cluster).lineLabelEquiv.surjective ⟨label, inCluster⟩
      have physical := congrArg (fun x => x.1.1) lineEq
      have original := (boundary.clusters.realizes cluster).label_eq line
      exact member ((M.molecule.labels.mem_labelSet _).mpr
        ⟨((boundary.clusters.realizes cluster).lineEquiv line).1, original.symm.trans physical⟩)
    change _ = ambientComposedPartialFlowMap hd positive Lambda Gamma
      (definition57PhysicalClusterSubsets M boundary) query initial label
    rw [ambientComposedPartialFlowMap, dite_eq_right inactive]

variable {s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)

/-- On retained BODY support, the retained molecule's own geometric update
is the original retained factor, before every query in the closed layer. -/
theorem ae_retainedCanonicalGeometricUpdate_eq_sourceRetained :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      clusterSupportIndicator (retainedCanonicalOneLayer split) (retainedCanonicalBoundary split)
        hd positive parameters.Lambda parameters.Gamma tau.1 initial ≠ 0 →
      ∀ query ≤ tau.1,
        canonicalGeometricUpdate (retainedCanonicalOneLayer split) (retainedCanonicalDeletion split)
          (retainedCanonical_labelBounds split) hd positive tau query initial =
        sourceRetainedGeometricFlow hd positive tau split.source query initial := by
  filter_upwards [ae_retainedCanonical_geometric_history split hd positive tau,
    ae_retainedCanonical_partialProduct_eq_sourceGeometric split hd positive tau] with initial history product
  intro active query bounded
  exact (canonicalGeometricUpdate_eq_partial_of_history (retainedCanonicalOneLayer split)
    (retainedCanonicalDeletion split) (retainedCanonical_labelBounds split) hd positive tau query initial
    parameters.Lambda parameters.Gamma (history active query bounded)).trans (product active query bounded)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
