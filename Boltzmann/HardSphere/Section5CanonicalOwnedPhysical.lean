module

public import Boltzmann.HardSphere.Section5CanonicalOwnedInteractions
public import Boltzmann.HardSphere.Section5CanonicalPhysicalPresentation

/-!
# Actual interaction of arbitrary owned edges under physical isomorphism

Canonical reconstruction already preserves every owned deleted edge. Read
that existing theorem at the two actual edges of an arbitrary potential
pair, including pairs outside the O-atom index.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {N ell : ℕ} {first second : Definition57OneLayerMolecule ell}
  (firstDeletion : AllODeletedCMolecule first.molecule.data)
  (secondDeletion : AllODeletedCMolecule second.molecule.data)
  (firstBounds : ∀ line, first.molecule.labels line ∈ Finset.Icc 1 N)
  (secondBounds : ∀ line, second.molecule.labels line ∈ Finset.Icc 1 N)
  (iso : PhysicalLabeledMoleculeIso first.molecule second.molecule)

local notation "firstBoundary" => definition57ExactCanonicalCarrierBoundary_of_labels
  first firstDeletion firstBounds first.molecule.labels.injective
local notation "secondBoundary" => definition57ExactCanonicalCarrierBoundary_of_labels
  second secondDeletion secondBounds second.molecule.labels.injective

private theorem canonicalPhysical_ownedRawEdge_eq
    (witness : Definition57ExactCanonicalDockingWitnessAt firstDeletion secondDeletion
      (Boltzmann.HardSphere.PhysicalLabeledMoleculeIso.toDefinition57OrderPreservingNonrootRelabeling iso))
    (endpoint : Definition57ExactClusterEdge first) :
    canonicalOwnedRawEdge second secondBoundary
        (definition57ExactClusterEdgeEquiv (source := first) (target := second) iso.dataIso.incidenceIso endpoint) =
      (witness.reconstructionDataIso endpoint.1).incidenceIso.edgeEquiv
        (canonicalOwnedRawEdge first firstBoundary endpoint) := by
  exact Definition57ExactCanonicalDockingWitnessAt.reconstructionRawEdge_eq
    (source := first) (target := second) (sourceDeletion := firstDeletion) (targetDeletion := secondDeletion)
    witness endpoint.1 endpoint.2 (canonicalOwnedRawEdge first firstBoundary endpoint)
    (canonicalOwnedRawEdge second secondBoundary
      (definition57ExactClusterEdgeEquiv (source := first) (target := second) iso.dataIso.incidenceIso endpoint))
    (canonicalOwnedRawEdge_source first firstBoundary endpoint)
    (canonicalOwnedRawEdge_source second secondBoundary
      (definition57ExactClusterEdgeEquiv (source := first) (target := second) iso.dataIso.incidenceIso endpoint))

/-- Physical canonical presentations preserve actual interaction for all
owned-edge pairs, with the neutral off-support extension included. -/
theorem canonicalPhysical_ownedPairInteraction_iff
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0) (initial : Definition51FullConfiguration d N)
    (left right : Definition57ExactClusterEdge first) :
    edgeBundleInteraction hd positive Lambda Gamma tau initial
        (canonicalOwnedEdgeBundle first firstBoundary left)
        (canonicalOwnedEdgeBundle first firstBoundary right) ↔
      edgeBundleInteraction hd positive Lambda Gamma tau initial
        (canonicalOwnedEdgeBundle second secondBoundary
          (definition57ExactClusterEdgeEquiv (source := first) (target := second) iso.dataIso.incidenceIso left))
        (canonicalOwnedEdgeBundle second secondBoundary
          (definition57ExactClusterEdgeEquiv (source := first) (target := second) iso.dataIso.incidenceIso right)) := by
  let relabeling := Boltzmann.HardSphere.PhysicalLabeledMoleculeIso.toDefinition57OrderPreservingNonrootRelabeling iso
  let witness := definition57ExactCanonicalDockingWitnessAt_ofAllODeletionIsoNormalFormCriterion
    allODeletionIsoNormalFormCriterion_proved firstDeletion secondDeletion relabeling
  let mapped := definition57ExactClusterEdgeEquiv (source := first) (target := second) iso.dataIso.incidenceIso
  have edgeRead (endpoint : Definition57ExactClusterEdge first) :
      canonicalOwnedRawEdge second secondBoundary (mapped endpoint) =
        (witness.reconstructionDataIso endpoint.1).incidenceIso.edgeEquiv
          (canonicalOwnedRawEdge first firstBoundary endpoint) :=
    canonicalPhysical_ownedRawEdge_eq firstDeletion secondDeletion firstBounds secondBounds iso witness endpoint
  have labels (cluster : Definition57ExactCluster first.molecule)
      (line : ((firstBoundary).clusters.molecule cluster).data.incidence.Line) :
      ((secondBoundary).clusters.molecule (iso.dataIso.incidenceIso.deletedClusterEquiv cluster)).particleLabel
          ((witness.reconstructionDataIso cluster).incidenceIso.lineEquiv line) =
        ((firstBoundary).clusters.molecule cluster).particleLabel line := by
    let docking := witness.clusterMoleculeDockingAt firstBounds secondBounds
      first.molecule.labels.injective second.molecule.labels.injective cluster
    exact (docking.label_eq line).trans
      (physicalInducedPermutation_clusterLabel firstBoundary secondBoundary iso cluster line)
  unfold canonicalOwnedEdgeBundle
  change edgeBundleInteraction hd positive Lambda Gamma tau initial
      ⟨_, canonicalOwnedRawEdge first firstBoundary left⟩ ⟨_, canonicalOwnedRawEdge first firstBoundary right⟩ ↔
    edgeBundleInteraction hd positive Lambda Gamma tau initial
      ⟨_, canonicalOwnedRawEdge second secondBoundary (mapped left)⟩
      ⟨_, canonicalOwnedRawEdge second secondBoundary (mapped right)⟩
  rw [edgeRead left, edgeRead right]
  exact edgeBundleInteraction_iso hd positive Lambda Gamma tau initial
    (first := (firstBoundary).clusters.molecule left.1)
    (second := (firstBoundary).clusters.molecule right.1)
    (first' := (secondBoundary).clusters.molecule (mapped left).1)
    (second' := (secondBoundary).clusters.molecule (mapped right).1)
    (witness.reconstructionDataIso left.1) (labels left.1)
    (witness.reconstructionDataIso right.1) (labels right.1) _ _

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
