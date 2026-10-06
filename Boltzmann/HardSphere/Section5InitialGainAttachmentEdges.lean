module

public import Boltzmann.HardSphere.Section5InitialGainAttachmentBody

/-!
# The canonical owned-edge readers after first-layer attachment

An owned source segment is sent to its original deletion-edge image.
Canonical restriction naming then picks the same physical edge, even
though its molecule now has a different internal initial-link carrier.
This is the actual canonical joined-pair reader used by the first PAPER
factor; no invariance of an arbitrary cluster presentation is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainAttachmentBody
open Classical Boltzmann.Molecule
open Section5FirstPieceInitialForestAttachment Section5FirstPieceInitialForestDynamics
noncomputable section

private def canonicalOwnedEdge {ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (deleted : AllODeletedCMolecule M.molecule.data)
    (cluster : Definition57ExactCluster M.molecule)
    (segment : Definition57ExactClusterDeletedEdge M cluster) :
    (definition57ExactClusterReconstructionData M deleted cluster).incidence.Edge :=
  Classical.choose
    ((definition57ExactClusterReconstructionDeletedEdgeEquiv M deleted cluster).symm segment).nonempty

private theorem canonicalOwnedEdge_target {ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (deleted : AllODeletedCMolecule M.molecule.data)
    (cluster : Definition57ExactCluster M.molecule)
    (segment : Definition57ExactClusterDeletedEdge M cluster) :
    definition57ExactClusterTargetEdgeEquiv M deleted cluster
        (canonicalOwnedEdge M deleted cluster segment) =
      definition57ExactClusterSourceDeletedEdgeTargetEquiv M deleted cluster segment := by
  have selected :
      (definition57ExactClusterReconstructionData M deleted cluster).incidence.maximalOvSegmentOf
          (canonicalOwnedEdge M deleted cluster segment) =
        (definition57ExactClusterReconstructionDeletedEdgeEquiv M deleted cluster).symm segment :=
    ((definition57ExactClusterReconstructionData M deleted cluster).incidence.existsUnique_maximalOvSegment
      (canonicalOwnedEdge M deleted cluster segment)).unique
      ((definition57ExactClusterReconstructionData M deleted cluster).incidence.mem_maximalOvSegmentOf
        (canonicalOwnedEdge M deleted cluster segment))
      (Classical.choose_spec
        ((definition57ExactClusterReconstructionDeletedEdgeEquiv M deleted cluster).symm segment).nonempty)
  rw [definition57ExactCluster_targetEdgeEquiv_source, selected, Equiv.apply_symm_apply]

variable (M : Definition57OneLayerMolecule 1) {H0 : Finset ℕ}
  (forest : Equation571InitialForestSummand H0)
  (included : H0 ⊆ M.molecule.labels.labelSet)
  (noLinks : M.molecule.data.incidence.linkCount = 0)
  (deleted : AllODeletedCMolecule M.molecule.data)

private theorem edgeNaming_heq (cluster : Definition57ExactCluster M.molecule)
    (edge : deleted.target.incidence.Edge)
    (attachedMember : edge ∈
      (attachedDeleted M forest included noLinks deleted).target.edgesInMoleculeComponents
        {definition57ExactClusterTargetComponent (attached M forest included noLinks)
          (attachedDeleted M forest included noLinks deleted) cluster})
    (originalMember : edge ∈ deleted.target.edgesInMoleculeComponents
      {definition57ExactClusterTargetComponent M deleted cluster}) :
    HEq
      (componentRestrictionEdgeNaming (attachedDeleted M forest included noLinks deleted).target
        {definition57ExactClusterTargetComponent (attached M forest included noLinks)
          (attachedDeleted M forest included noLinks deleted) cluster} ⟨edge, attachedMember⟩)
      (componentRestrictionEdgeNaming deleted.target
        {definition57ExactClusterTargetComponent M deleted cluster} ⟨edge, originalMember⟩) := by
  have same := attachedTargetComponent M forest included noLinks deleted cluster
  generalize attachedName : definition57ExactClusterTargetComponent
    (attached M forest included noLinks)
    (attachedDeleted M forest included noLinks deleted) cluster = attachedComponent at attachedMember ⊢
  generalize originalName : definition57ExactClusterTargetComponent M deleted cluster =
    originalComponent at originalMember ⊢
  have componentsEqual : attachedComponent = originalComponent :=
    attachedName.symm.trans (same.trans originalName)
  clear attachedName originalName same
  cases componentsEqual
  rfl

private theorem targetEdgeInverse_heq (cluster : Definition57ExactCluster M.molecule)
    (attachedEdge : Definition57DeletedTargetClusterEdge
      (attachedDeleted M forest included noLinks deleted).target
      (definition57AllODeletionCluster
        (attachedDeleted M forest included noLinks deleted).deletion cluster))
    (originalEdge : Definition57DeletedTargetClusterEdge deleted.target
      (definition57AllODeletionCluster deleted.deletion cluster))
    (same : attachedEdge.1 = originalEdge.1) :
    HEq
      ((definition57ExactClusterTargetEdgeEquiv (attached M forest included noLinks)
        (attachedDeleted M forest included noLinks deleted) cluster).symm attachedEdge)
      ((definition57ExactClusterTargetEdgeEquiv M deleted cluster).symm originalEdge) := by
  rcases attachedEdge with ⟨edge, attachedOwner⟩
  rcases originalEdge with ⟨original, originalOwner⟩
  dsimp only at same
  subst original
  exact edgeNaming_heq M forest included noLinks deleted cluster edge _ _

/-- The canonical representative of an owned deleted segment is the same
raw physical edge in the two canonical C-cluster restrictions. -/
theorem canonicalOwnedEdge_heq (cluster : Definition57ExactCluster M.molecule)
    (segment : Definition57ExactClusterDeletedEdge M cluster) :
    HEq
      (Classical.choose
        ((definition57ExactClusterReconstructionDeletedEdgeEquiv
          (attached M forest included noLinks)
          (attachedDeleted M forest included noLinks deleted) cluster).symm segment).nonempty)
      (Classical.choose
        ((definition57ExactClusterReconstructionDeletedEdgeEquiv M deleted cluster).symm segment).nonempty) := by
  have same :
      (definition57ExactClusterSourceDeletedEdgeTargetEquiv (attached M forest included noLinks)
        (attachedDeleted M forest included noLinks deleted) cluster segment).1 =
      (definition57ExactClusterSourceDeletedEdgeTargetEquiv M deleted cluster segment).1 := by
    rw [definition57ExactClusterSourceDeletedEdgeTargetEquiv_map,
      definition57ExactClusterSourceDeletedEdgeTargetEquiv_map, attachedDeleted_edgeMap]
    rfl
  have inverseSame := targetEdgeInverse_heq M forest included noLinks deleted cluster
    (definition57ExactClusterSourceDeletedEdgeTargetEquiv (attached M forest included noLinks)
      (attachedDeleted M forest included noLinks deleted) cluster segment)
    (definition57ExactClusterSourceDeletedEdgeTargetEquiv M deleted cluster segment) same
  have first : canonicalOwnedEdge (attached M forest included noLinks)
      (attachedDeleted M forest included noLinks deleted) cluster segment =
      (definition57ExactClusterTargetEdgeEquiv (attached M forest included noLinks)
        (attachedDeleted M forest included noLinks deleted) cluster).symm
        (definition57ExactClusterSourceDeletedEdgeTargetEquiv (attached M forest included noLinks)
          (attachedDeleted M forest included noLinks deleted) cluster segment) := by
    apply (definition57ExactClusterTargetEdgeEquiv (attached M forest included noLinks)
      (attachedDeleted M forest included noLinks deleted) cluster).injective
    rw [Equiv.apply_symm_apply, canonicalOwnedEdge_target]
  have second : canonicalOwnedEdge M deleted cluster segment =
      (definition57ExactClusterTargetEdgeEquiv M deleted cluster).symm
        (definition57ExactClusterSourceDeletedEdgeTargetEquiv M deleted cluster segment) := by
    apply (definition57ExactClusterTargetEdgeEquiv M deleted cluster).injective
    rw [Equiv.apply_symm_apply, canonicalOwnedEdge_target]
  exact (heq_of_eq first).trans (inverseSame.trans (heq_of_eq second.symm))

/-- The unordered O-atom branch pair is independent of the bottom-port
enumeration chosen from the new well-formedness proof. -/
theorem attachedOAtomClusterEdgePair (atom : Definition57LayerOAtom M) :
    definition57ExactOAtomClusterEdgePair (attached M forest included noLinks) atom =
      definition57ExactOAtomClusterEdgePair M atom := by
  let original := M.molecule.data.incidence.bottomPortPair
    M.molecule.wellFormed.atomsHaveTwoBottomPorts atom.1.1
  let ports : (attached M forest included noLinks).molecule.data.incidence.BottomPortPair atom.1.1 := {
    first := original.first
    second := original.second
    first_ne_second := original.first_ne_second
    exact_ports := original.exact_ports }
  rw [definition57ExactOAtomClusterEdgePair_eq_pair
    (attached M forest included noLinks) atom ports]
  rfl

/-- The actual joined-pair carrier retains the same unordered value;
only its O-atom membership proof is transported. -/
def attachedJoinedPair (pair : Definition57ExactJoinedClusterEdgePair M) :
    Definition57ExactJoinedClusterEdgePair (attached M forest included noLinks) :=
  ⟨pair.1, pair.2.1, by
    obtain ⟨atom, joins⟩ := pair.2.2
    exact ⟨atom, (attachedOAtomClusterEdgePair M forest included noLinks atom).trans joins⟩⟩

private def originalJoinedPair
    (pair : Definition57ExactJoinedClusterEdgePair (attached M forest included noLinks)) :
    Definition57ExactJoinedClusterEdgePair M :=
  ⟨pair.1, pair.2.1, by
    obtain ⟨atom, joins⟩ := pair.2.2
    exact ⟨atom, (attachedOAtomClusterEdgePair M forest included noLinks atom).symm.trans joins⟩⟩

/-- There is no new multiplicity in the unordered joined-pair product. -/
def attachedJoinedPairEquiv : Definition57ExactJoinedClusterEdgePair M ≃
    Definition57ExactJoinedClusterEdgePair (attached M forest included noLinks) where
  toFun := attachedJoinedPair M forest included noLinks
  invFun := originalJoinedPair M forest included noLinks
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- The transported pair is the original individual O-atom's actual
index under either certified paper indexing. -/
theorem attachedJoinedPair_index
    (firstIndex : Definition57ExactPaperOAtomIndexing M)
    (secondIndex : Definition57ExactPaperOAtomIndexing (attached M forest included noLinks))
    (atom : Definition57LayerOAtom M) :
    attachedJoinedPair M forest included noLinks (firstIndex.joinedPair atom) =
      secondIndex.joinedPair atom := by
  apply Subtype.ext
  exact (attachedOAtomClusterEdgePair M forest included noLinks atom).symm

variable {N : ℕ}
  (bounds : ∀ line : M.molecule.data.incidence.Line,
    M.molecule.labels line ∈ Finset.Icc 1 N)

/-- First canonical joined-pair edge, before any timed contact test. -/
theorem canonicalJoinedPair_firstEdge_heq (pair : Definition57ExactJoinedClusterEdgePair M) :
    HEq
      ((definition57ExactCanonicalCarrierBoundary_of_labels (attached M forest included noLinks)
        (attachedDeleted M forest included noLinks deleted) bounds
        (attached M forest included noLinks).molecule.labels.injective).joinedPair
        (attachedJoinedPair M forest included noLinks pair)).firstEdge
      ((definition57ExactCanonicalCarrierBoundary_of_labels M deleted bounds
        M.molecule.labels.injective).joinedPair pair).firstEdge :=
  canonicalOwnedEdge_heq M forest included noLinks deleted _ _

/-- Second canonical joined-pair edge, with the same unordered-pair choice. -/
theorem canonicalJoinedPair_secondEdge_heq (pair : Definition57ExactJoinedClusterEdgePair M) :
    HEq
      ((definition57ExactCanonicalCarrierBoundary_of_labels (attached M forest included noLinks)
        (attachedDeleted M forest included noLinks deleted) bounds
        (attached M forest included noLinks).molecule.labels.injective).joinedPair
        (attachedJoinedPair M forest included noLinks pair)).secondEdge
      ((definition57ExactCanonicalCarrierBoundary_of_labels M deleted bounds
        M.molecule.labels.injective).joinedPair pair).secondEdge :=
  canonicalOwnedEdge_heq M forest included noLinks deleted _ _

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainAttachmentBody
