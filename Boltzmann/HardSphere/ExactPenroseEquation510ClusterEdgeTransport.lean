module

public import Boltzmann.HardSphere.ExactClusterRecollisionIsomorphism
public import Boltzmann.HardSphere.ExactPenroseEquation510

/-!
# Cluster-owned post-deletion edge transport under exact incidence renaming

The second equation-(5.10) carrier is built from cluster-owned post-deletion
edges: dependent pairs of an exact deleted cluster and a C-skeleton edge
belonging to it.  A raw incidence isomorphism transports deleted clusters
and C-skeleton edges by the existing proved equivalences; this file proves
that cluster ownership transports as well and assembles the resulting
equivalence of cluster-owned edges.

Everything here is proved; no boundary is introduced.  The remaining steps
toward the full joined-pair transport are the layer O-atom transport and
the naturality of the O-atom bottom-branch edge pair; they are not treated
here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {ell : ℕ} {source target : Definition57OneLayerMolecule ell}

/-- The two quotient transports of one raw incidence isomorphism are
mutually inverse. -/
theorem definition57Exact_symm_deletedClusterEquiv
    (iso : RawIncidenceIso source.molecule.data.incidence
      target.molecule.data.incidence) :
    iso.symm.deletedClusterEquiv = iso.deletedClusterEquiv.symm := by
  ext cluster
  refine Quotient.inductionOn cluster ?_
  intro edge
  rfl

/-- The two C-skeleton edge transports of one raw incidence isomorphism are
mutually inverse. -/
theorem definition57Exact_symm_cSkeletonEdgeEquiv
    (iso : RawIncidenceIso source.molecule.data.incidence
      target.molecule.data.incidence) :
    iso.symm.cSkeletonEdgeEquiv = iso.cSkeletonEdgeEquiv.symm := by
  ext segment
  rfl

/-- Cluster ownership of a post-deletion edge transports along an exact
incidence renaming. -/
theorem definition57ExactDeletedEdgeBelongsToCluster_map
    (iso : RawIncidenceIso source.molecule.data.incidence
      target.molecule.data.incidence)
    {cluster : Definition57ExactCluster source.molecule}
    {edge : source.molecule.data.incidence.CSkeletonEdge}
    (h : Definition57ExactDeletedEdgeBelongsToCluster source cluster edge) :
    Definition57ExactDeletedEdgeBelongsToCluster target
      (iso.deletedClusterEquiv cluster)
      (iso.cSkeletonEdgeEquiv edge) := by
  rcases h with ⟨representative, hmem, howner⟩
  refine ⟨iso.edgeEquiv representative,
    (iso.mem_cSkeletonEdgeEquiv_iff edge representative).mpr hmem, ?_⟩
  have hnatural :
      definition57ExactClusterOfEdge target.molecule
          (iso.edgeEquiv representative) =
        iso.deletedClusterEquiv
          (definition57ExactClusterOfEdge source.molecule representative) :=
    (iso.deletedClusterEquiv_clusterOfEdge representative).symm
  rw [hnatural, howner]

/-- Exact transport of the edges owned by one deleted cluster. -/
def definition57ExactClusterDeletedEdgeEquiv
    (iso : RawIncidenceIso source.molecule.data.incidence
      target.molecule.data.incidence)
    (cluster : Definition57ExactCluster source.molecule) :
    Definition57ExactClusterDeletedEdge source cluster ≃
      Definition57ExactClusterDeletedEdge target
        (iso.deletedClusterEquiv cluster) where
  toFun edge :=
    ⟨iso.cSkeletonEdgeEquiv edge.1,
      definition57ExactDeletedEdgeBelongsToCluster_map iso edge.2⟩
  invFun edge :=
    ⟨iso.cSkeletonEdgeEquiv.symm edge.1, by
      have hback :=
        definition57ExactDeletedEdgeBelongsToCluster_map iso.symm edge.2
      rw [definition57Exact_symm_deletedClusterEquiv,
        definition57Exact_symm_cSkeletonEdgeEquiv,
        Equiv.symm_apply_apply] at hback
      exact hback⟩
  left_inv edge := by
    apply Subtype.ext
    simp
  right_inv edge := by
    apply Subtype.ext
    simp

/-- Exact transport of cluster-owned post-deletion edges. -/
def definition57ExactClusterEdgeEquiv
    (iso : RawIncidenceIso source.molecule.data.incidence
      target.molecule.data.incidence) :
    Definition57ExactClusterEdge source ≃
      Definition57ExactClusterEdge target :=
  Equiv.sigmaCongr iso.deletedClusterEquiv
    (fun cluster => definition57ExactClusterDeletedEdgeEquiv iso cluster)

/-- The transported cluster-owned edge keeps the transported owner. -/
@[simp]
theorem definition57ExactClusterEdgeEquiv_fst
    (iso : RawIncidenceIso source.molecule.data.incidence
      target.molecule.data.incidence)
    (edge : Definition57ExactClusterEdge source) :
    (definition57ExactClusterEdgeEquiv iso edge).1 =
      iso.deletedClusterEquiv edge.1 :=
  rfl

/-- The transported cluster-owned edge keeps the transported raw
C-skeleton edge identity. -/
@[simp]
theorem definition57ExactClusterEdgeEquiv_snd
    (iso : RawIncidenceIso source.molecule.data.incidence
      target.molecule.data.incidence)
    (edge : Definition57ExactClusterEdge source) :
    ((definition57ExactClusterEdgeEquiv iso edge).2 : _).1 =
      iso.cSkeletonEdgeEquiv edge.2.1 :=
  rfl

/-- Transport commutes with selecting the cluster-owned edge of a raw
edge. -/
theorem definition57ExactClusterEdgeEquiv_ofRawEdge
    (iso : RawIncidenceIso source.molecule.data.incidence
      target.molecule.data.incidence)
    (edge : source.molecule.data.incidence.Edge) :
    definition57ExactClusterEdgeEquiv iso
        (definition57ExactClusterEdgeOfRawEdge source edge) =
      definition57ExactClusterEdgeOfRawEdge target (iso.edgeEquiv edge) := by
  refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
  exact iso.cSkeletonEdgeEquiv_maximalOvSegmentOf edge

end

end Boltzmann.HardSphere
