module

public import Boltzmann.HardSphere.ExactPenroseEquation510JoinedPairTransport
public import Boltzmann.Molecule.ComponentRestrictionDeletedClusters

/-!
# Exact cluster-owned deleted edges under whole-component restriction

The supplied actual component restriction already identifies deleted
clusters and maximal ov-segments with literal selected source carriers.
Their proved owner square restricts the segment equivalence to the edges
of each individual cluster. The resulting sigma-carrier embedding keeps
both the original cluster identity and the original maximal ov-segment.

The raw-edge and bottom-port readers use the actual inverse edge and port
maps, not a count or particle-line surrogate. Singleton segments on
atom-free lines and empty component selections are included. No O-atom
pair-index transport, reconstruction comparison, or dynamics claim is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {ell : ℕ}

/-- The existential source-facing ownership predicate is exactly equality
with the genuine deleted-cluster owner of the maximal ov-segment. -/
theorem definition57ExactDeletedEdgeBelongsToCluster_iff_owner
    (M : Definition57OneLayerMolecule ell)
    (cluster : Definition57ExactCluster M.molecule)
    (segment : M.molecule.data.incidence.CSkeletonEdge) :
    Definition57ExactDeletedEdgeBelongsToCluster M cluster segment ↔
      M.molecule.data.incidence.deletedClusterOfCSkeletonEdge segment = cluster := by
  constructor
  · rintro ⟨edge, hmem, howner⟩
    exact (M.molecule.data.incidence.deletedClusterOfEdge_eq_deletedClusterOfCSkeletonEdge_of_mem
      segment hmem).symm.trans howner
  · intro howner
    obtain ⟨edge, hmem⟩ := segment.nonempty
    exact ⟨edge, hmem,
      (M.molecule.data.incidence.deletedClusterOfEdge_eq_deletedClusterOfCSkeletonEdge_of_mem
        segment hmem).trans howner⟩

variable {source target : Definition57OneLayerMolecule ell}
    {components : Finset source.molecule.data.incidence.MoleculeComponent}
    (realization : ComponentRestrictionRealization source.molecule.data
      target.molecule.data components)

/-- The exact maximal-segment map restricts to an equivalence for one
cluster, with the original source cluster determined by the actual
deleted-cluster restriction equivalence. -/
def definition57ExactClusterDeletedEdgeEquivSelectedSource
    (cluster : Definition57ExactCluster target.molecule) :
    Definition57ExactClusterDeletedEdge target cluster ≃
      Definition57ExactClusterDeletedEdge source
        (realization.deletedClusterEquivSelectedSource cluster).1 where
  toFun edge :=
    ⟨(realization.cSkeletonEdgeEquivSelectedSource edge.1).1,
      (definition57ExactDeletedEdgeBelongsToCluster_iff_owner source _ _).mpr (by
        have howner := congrArg Subtype.val
          (realization.deletedClusterEquivSelectedSource_deletedClusterOfCSkeletonEdge edge.1)
        rw [(definition57ExactDeletedEdgeBelongsToCluster_iff_owner target cluster edge.1
          ).mp edge.2] at howner
        exact howner.symm)⟩
  invFun edge := by
    let selected : ComponentRestrictionCSkeletonEdge source.molecule.data components :=
      ⟨edge.1, by
        rw [(definition57ExactDeletedEdgeBelongsToCluster_iff_owner source _ _).mp edge.2]
        exact (realization.deletedClusterEquivSelectedSource cluster).2⟩
    refine ⟨realization.cSkeletonEdgeEquivSelectedSource.symm selected,
      (definition57ExactDeletedEdgeBelongsToCluster_iff_owner target cluster _).mpr ?_⟩
    apply realization.deletedClusterEquivSelectedSource.injective
    apply Subtype.ext
    have howner := congrArg Subtype.val
      (realization.deletedClusterEquivSelectedSource_deletedClusterOfCSkeletonEdge
        (realization.cSkeletonEdgeEquivSelectedSource.symm selected))
    rw [realization.cSkeletonEdgeEquivSelectedSource.apply_symm_apply] at howner
    exact howner.trans
      ((definition57ExactDeletedEdgeBelongsToCluster_iff_owner source _ _).mp edge.2)
  left_inv edge := by
    apply Subtype.ext
    change realization.cSkeletonEdgeEquivSelectedSource.symm
      (realization.cSkeletonEdgeEquivSelectedSource edge.1) = edge.1
    exact realization.cSkeletonEdgeEquivSelectedSource.symm_apply_apply edge.1
  right_inv edge := by
    apply Subtype.ext
    exact congrArg
      (fun selected : ComponentRestrictionCSkeletonEdge source.molecule.data components => selected.1)
      (realization.cSkeletonEdgeEquivSelectedSource.apply_symm_apply
        ⟨edge.1, by
          rw [(definition57ExactDeletedEdgeBelongsToCluster_iff_owner source _ _).mp edge.2]
          exact (realization.deletedClusterEquivSelectedSource cluster).2⟩)

/-- The fixed-cluster edge map reads the literal selected original segment. -/
theorem definition57ExactClusterDeletedEdgeEquivSelectedSource_val
    (cluster : Definition57ExactCluster target.molecule)
    (edge : Definition57ExactClusterDeletedEdge target cluster) :
    (definition57ExactClusterDeletedEdgeEquivSelectedSource realization cluster edge).1 =
      (realization.cSkeletonEdgeEquivSelectedSource edge.1).1 := rfl

/-- The inverse fixed-cluster map returns exactly the original supplied
source segment under the actual segment decoder. -/
theorem definition57ExactClusterDeletedEdgeEquivSelectedSource_symm_val
    (cluster : Definition57ExactCluster target.molecule)
    (edge : Definition57ExactClusterDeletedEdge source
      (realization.deletedClusterEquivSelectedSource cluster).1) :
    (realization.cSkeletonEdgeEquivSelectedSource
      ((definition57ExactClusterDeletedEdgeEquivSelectedSource realization cluster
        ).symm edge).1).1 = edge.1 := by
  exact congrArg Subtype.val
    (realization.cSkeletonEdgeEquivSelectedSource.apply_symm_apply _)

/-- Cluster-owned edges in the actual restriction embed into the ORIGINAL
cluster-owned source edges, with both fields preserved by their exact maps. -/
def definition57ExactClusterEdgeEmbeddingSelectedSource :
    Definition57ExactClusterEdge target ↪ Definition57ExactClusterEdge source where
  toFun edge :=
    ⟨(realization.deletedClusterEquivSelectedSource edge.1).1,
      definition57ExactClusterDeletedEdgeEquivSelectedSource realization edge.1 edge.2⟩
  inj' := by
    intro first second heq
    apply definition57ExactClusterEdge_ext
    · apply realization.deletedClusterEquivSelectedSource.injective
      apply Subtype.ext
      exact congrArg (fun edge : Definition57ExactClusterEdge source => edge.1) heq
    · apply realization.cSkeletonEdgeEquivSelectedSource.injective
      apply Subtype.ext
      exact congrArg (fun edge : Definition57ExactClusterEdge source => edge.2.1) heq

/-- The embedding retains the exact original deleted-cluster owner. -/
theorem definition57ExactClusterEdgeEmbeddingSelectedSource_owner
    (edge : Definition57ExactClusterEdge target) :
    (definition57ExactClusterEdgeEmbeddingSelectedSource realization edge).1 =
      (realization.deletedClusterEquivSelectedSource edge.1).1 := rfl

/-- The embedding retains the exact original maximal ov-segment. -/
theorem definition57ExactClusterEdgeEmbeddingSelectedSource_segment
    (edge : Definition57ExactClusterEdge target) :
    (definition57ExactClusterEdgeEmbeddingSelectedSource realization edge).2.1 =
      (realization.cSkeletonEdgeEquivSelectedSource edge.2.1).1 := rfl

/-- Selecting a cluster-owned edge after restriction and decoding it gives
the cluster-owned edge of the SAME original raw-edge preimage. -/
theorem definition57ExactClusterEdgeEmbeddingSelectedSource_ofRawEdge
    (edge : target.molecule.data.incidence.Edge) :
    definition57ExactClusterEdgeEmbeddingSelectedSource realization
        (definition57ExactClusterEdgeOfRawEdge target edge) =
      definition57ExactClusterEdgeOfRawEdge source
        (realization.edgeEquiv.symm edge).1 := by
  apply definition57ExactClusterEdge_ext
  · exact realization.deletedClusterEquivSelectedSource_deletedClusterOfEdge edge
  · exact realization.cSkeletonEdgeEquivSelectedSource_maximalOvSegmentOf edge

/-- The branch edge selected by an actual target bottom port decodes to
the branch edge of its SAME original source port. The statement also holds
for any port, since the edge reader itself does not need the side predicate. -/
theorem definition57ExactClusterEdgeEmbeddingSelectedSource_ofBottomPort
    (port : target.molecule.data.incidence.Port) :
    definition57ExactClusterEdgeEmbeddingSelectedSource realization
        (definition57ExactClusterEdgeOfBottomPort target port) =
      definition57ExactClusterEdgeOfBottomPort source
        (realization.portEquiv.symm port).1 := by
  change definition57ExactClusterEdgeEmbeddingSelectedSource realization
      (definition57ExactClusterEdgeOfRawEdge target
        (target.molecule.data.incidence.portEdge port)) =
    definition57ExactClusterEdgeOfRawEdge source
      (source.molecule.data.incidence.portEdge (realization.portEquiv.symm port).1)
  rw [definition57ExactClusterEdgeEmbeddingSelectedSource_ofRawEdge]
  apply congrArg (definition57ExactClusterEdgeOfRawEdge source)
  have hmap := realization.portEdge_map (realization.portEquiv.symm port)
  rw [realization.portEquiv.apply_symm_apply] at hmap
  have hdecode := congrArg
    (fun edge => (realization.edgeEquiv.symm edge).1) hmap
  simpa only [Equiv.symm_apply_apply, ComponentRestrictionPort.edge] using hdecode

end

end Boltzmann.HardSphere
