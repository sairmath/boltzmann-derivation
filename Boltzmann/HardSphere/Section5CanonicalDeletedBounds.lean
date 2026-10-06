module

public import Boltzmann.HardSphere.Section5RetainedCanonicalCaps
public import Boltzmann.HardSphere.ODeletionExactClusterRecollision
public import Boltzmann.HardSphere.ExactPenroseEquation510ClusterCAtomChain
public import Boltzmann.HardSphere.AlexanderExactClusterExcess

/-!
# Original printed cluster bounds imply canonical terminal caps

Transport the original exact cluster particle counts through the existing
line equivalence and recollision ranks through the existing one-step graph
isomorphism. Thus every original error or regular representative's printed
cluster bounds supply the canonical geometric-history caps, independently
of whether the representative lies in a creation-image carrier.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule
noncomputable section

private theorem allO_cluster_rank {source target : MoleculeData}
    (deletion : AllODeletion source target) :
    ∀ (sourceLabels : LineLabeling source.incidence ℕ) (targetLabels : LineLabeling target.incidence ℕ)
      (cluster : source.incidence.DeletedCluster),
      definition57ExactClusterRecollisionNumber ⟨source, deletion.source_wellFormed, sourceLabels⟩ cluster =
        definition57ExactClusterRecollisionNumber ⟨target, deletion.target_wellFormed, targetLabels⟩
          (definition57AllODeletionClusterEquiv deletion cluster) := by
  induction deletion with
  | done data wf isC => intro sourceLabels targetLabels cluster; rfl
  | @step src mid tgt first rest ih =>
      intro sourceLabels targetLabels cluster
      exact (ODeletion.exactClusterRecollisionNumber_eq
        (source := ⟨src, first.sourceWellFormed, sourceLabels⟩)
        (target := ⟨mid, first.targetWellFormed, definition57CanonicalJunkLineLabeling mid.incidence⟩)
        first cluster).trans
        (ih (definition57CanonicalJunkLineLabeling mid.incidence) targetLabels (first.deletedClusterEquiv cluster))

/-- The genuine all-O terminal collision graph obeys the paper's original
particle and recollision caps whenever every original exact cluster does. -/
theorem canonicalDeleted_componentCaps_of_exactBounds
    {ell : ℕ} (M : Definition57OneLayerMolecule ell) (deleted : AllODeletedCMolecule M.molecule.data)
    (parameters : Definition57Parameters)
    (bounds : Definition57ExactEveryClusterWithinBounds parameters M.molecule) :
    (deleted.target.incidence.lineCollisionGraph deleted.wellFormed.atomsHaveTwoBottomPorts).Section4ComponentCaps
      parameters.Lambda parameters.Gamma := by
  let terminal := deleted.deletion.physicalLabeledTarget M.molecule
  let clusters := definition57AllODeletionClusterEquiv deleted.deletion
  have terminalBounds (cluster : Definition57ExactCluster terminal) :
      definition57ExactClusterParticleNumber terminal cluster ≤ parameters.Lambda ∧
        definition57ExactClusterRecollisionNumber terminal cluster ≤ (parameters.Gamma : ℤ) := by
    let original := clusters.symm cluster
    have mapped : clusters original = cluster := clusters.apply_symm_apply cluster
    let lines : ↥(definition57ExactClusterLines M.molecule original) ≃
        ↥(definition57ExactClusterLines terminal (clusters original)) :=
      (Equiv.subtypeEquivRight (definition57_mem_exactClusterLines_iff M.molecule original)).trans
        ((definition57ExactClusterSourceLineBridge M deleted original
          (definition57AllODeletionBottomEndTransport_proved deleted.deletion M.molecule.wellFormed deleted.wellFormed)).trans
          (Equiv.subtypeEquivRight (definition57_mem_exactClusterLines_iff terminal (clusters original))).symm)
    have particles : definition57ExactClusterParticleNumber M.molecule original =
        definition57ExactClusterParticleNumber terminal cluster := by
      simpa only [Fintype.card_coe, definition57ExactClusterParticleNumber, mapped] using Fintype.card_congr lines
    have rank : definition57ExactClusterRecollisionNumber M.molecule original =
        definition57ExactClusterRecollisionNumber terminal cluster := by
      have same := allO_cluster_rank deleted.deletion M.molecule.labels terminal.labels original
      change definition57ExactClusterRecollisionNumber M.molecule original =
        definition57ExactClusterRecollisionNumber terminal (clusters original) at same
      rwa [mapped] at same
    exact ⟨particles ▸ (bounds original).1, rank ▸ (bounds original).2⟩
  intro line
  have bounded := terminalBounds (definition57ExactClusterOfLine terminal line)
  rw [alexanderExactClusterParticleNumber_eq_componentParticleLineNumber terminal deleted.isCMolecule,
    definition57ExactClusterRecollisionNumber_eq_component_of_isCMolecule terminal deleted.isCMolecule,
    definition57ExactComponentOfCluster_clusterOfLine] at bounded
  have owner := (deleted.target.incidence.componentOf_eq_lineCollisionComponent_iff
    deleted.wellFormed.linePathWellFormed deleted.wellFormed.atomsHaveTwoTopPorts
    deleted.wellFormed.atomsHaveTwoBottomPorts
    (deleted.target.incidence.moleculeComponentOfLine deleted.wellFormed.lineEndWellFormed line) line).mpr rfl
  have size := bounded.1
  have rank := bounded.2
  change deleted.target.incidence.moleculeComponentParticleLineNumber deleted.wellFormed.lineEndWellFormed
    (deleted.target.incidence.moleculeComponentOfLine deleted.wellFormed.lineEndWellFormed line) ≤ _ at size
  change deleted.target.incidence.moleculeComponentRecollisionNumber deleted.wellFormed.bondOrientation
    (deleted.target.incidence.moleculeComponentOfLine deleted.wellFormed.lineEndWellFormed line) ≤ _ at rank
  rw [deleted.wellFormed.moleculeComponentParticleLineNumber_eq_lineGraphComponentVertex_card, ← owner] at size
  rw [deleted.wellFormed.moleculeComponentRecollisionNumber_componentOfLine_eq_lineGraphRank] at rank
  exact ⟨size, rank⟩

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
