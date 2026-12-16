module

public import Boltzmann.HardSphere.Definition529ActualComponentReconstructionEdgeAncestry
public import Boltzmann.HardSphere.ComponentRestrictionClusterDeletedEdges
public import Boltzmann.HardSphere.Definition57DisjointUnionDeletedEdge

/-!
# Exact deleted-edge ancestry of actual reconstructed cluster comparisons

The SAME full actual reconstruction isomorphism preserves the complete
original cluster-owned deleted edge, via the actual component restriction.
Both stored reconstruction certificates and their stored deletion chains
are retained. Representatives are compared inside one genuine maximal
ov-segment, where complete deletion is already proved constant.

Consequently separately specified reconstructed raw edges are equal to the
actual isomorphic images whenever their stored deleted-edge presentations
correspond. This conclusion uses the actual target-edge equivalence and
source-deleted-edge law, never line identity or cardinality alone.
No joined-pair indexing, overlap-order or prescribed-flow factorization is
asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical

noncomputable section

namespace Definition510Equation529RetainedBoundary

variable {N ell s d : ℕ}
    {base : Definition55FullOneLayerCMolecule N ell} {s_le_N : s ≤ N}
    {Lambda : ℕ} {two_le_Lambda : 2 ≤ Lambda} {Gamma : ℕ}
    {F : Definition510SelectionForest base s_le_N Lambda}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau)
    (Hprev : Finset ℕ)
    (part : Option (Definition514SingleRoot realization.retainedExactFAtRoot Hprev))
    (cluster : Definition57ExactCluster
      (definition514ActualComponentOneLayerMolecule
        realization.retainedExactFAtRoot Hprev part).molecule)

/-- The actual reconstruction isomorphism preserves the entire original
cluster-owned maximal ov-segment under the actual restriction decoder. -/
theorem retainedActualComponentReconstructionDataIso_deletedEdge_source
    (edge : ((realization.retainedActualComponentCarrierBoundary Hprev part
      ).clusters.molecule cluster).data.incidence.Edge) :
    (realization.equation510Boundary.clusters.realizes
        (realization.retainedActualComponentClusterEquiv Hprev part cluster).1).deletedEdgeEquiv
      ((realization.equation510Boundary.clusters.molecule
          (realization.retainedActualComponentClusterEquiv Hprev part cluster).1
        ).data.incidence.maximalOvSegmentOf
        ((realization.retainedActualComponentReconstructionDataIso Hprev part cluster
          ).incidenceIso.edgeEquiv edge)) =
      definition57ExactClusterDeletedEdgeEquivSelectedSource
        (definition514ActualComponentRestriction realization.retainedExactFAtRoot Hprev part)
        cluster
        (((realization.retainedActualComponentCarrierBoundary Hprev part
          ).clusters.realizes cluster).deletedEdgeEquiv
          (((realization.retainedActualComponentCarrierBoundary Hprev part
            ).clusters.molecule cluster).data.incidence.maximalOvSegmentOf edge)) := by
  let localR := (realization.retainedActualComponentCarrierBoundary Hprev part
    ).clusters.realizes cluster
  let originalR := realization.equation510Boundary.clusters.realizes
    (realization.retainedActualComponentClusterEquiv Hprev part cluster).1
  let restriction := definition514ActualComponentRestriction
    realization.retainedExactFAtRoot Hprev part
  let localSegment := localR.deletedEdgeEquiv
    (((realization.retainedActualComponentCarrierBoundary Hprev part
      ).clusters.molecule cluster).data.incidence.maximalOvSegmentOf edge)
  let sourceSegment := definition57ExactClusterDeletedEdgeEquivSelectedSource
    restriction cluster localSegment
  have decoded_mem :
      (restriction.edgeEquiv.symm (Classical.choose localSegment.1.nonempty)).1 ∈
        sourceSegment.1.1 := by
    have hsegment : sourceSegment.1 =
        realization.retained.molecule.data.incidence.maximalOvSegmentOf
          (restriction.edgeEquiv.symm (Classical.choose localSegment.1.nonempty)).1 := by
      exact restriction.cSkeletonEdgeMapSelectedSource_eq_maximalOvSegmentOf_of_mem
        localSegment.1 (Classical.choose_spec localSegment.1.nonempty)
    rw [hsegment]
    exact realization.retained.molecule.data.incidence.mem_maximalOvSegmentOf _
  apply originalR.sourceDeletedEdgeTargetEquiv.injective
  apply Subtype.ext
  calc
    _ = (originalR.targetEdgeEquiv
        ((realization.retainedActualComponentReconstructionDataIso Hprev part cluster
          ).incidenceIso.edgeEquiv edge)).1 :=
      (congrArg Subtype.val (originalR.targetEdgeEquiv_source _)).symm
    _ = definition57AllODeletionEdgeMap originalR.globalDeletion.deletion
        (restriction.edgeEquiv.symm (Classical.choose localSegment.1.nonempty)).1 :=
      realization.retainedActualComponentReconstructionDataIso_targetEdge_source
        Hprev part cluster edge
    _ = definition57AllODeletionEdgeMap originalR.globalDeletion.deletion
        (Classical.choose sourceSegment.1.nonempty) :=
      definition57AllODeletionEdgeMap_eq_of_mem_maximalOvSegment originalR.globalDeletion
        sourceSegment.1 decoded_mem (Classical.choose_spec sourceSegment.1.nonempty)
    _ = _ := (originalR.sourceDeletedEdgeTargetEquiv_map sourceSegment).symm

/-- A separately specified original reconstructed raw edge is exactly the
image of the local raw edge when their actual stored deleted-edge
presentations correspond through the genuine component restriction. -/
theorem retainedActualComponentReconstructionDataIso_rawEdge_eq_of_deletedEdge
    (localEdge : ((realization.retainedActualComponentCarrierBoundary Hprev part
      ).clusters.molecule cluster).data.incidence.Edge)
    (originalEdge : (realization.equation510Boundary.clusters.molecule
      (realization.retainedActualComponentClusterEquiv Hprev part cluster).1
        ).data.incidence.Edge)
    (hpresentation :
      (realization.equation510Boundary.clusters.realizes
          (realization.retainedActualComponentClusterEquiv Hprev part cluster).1).deletedEdgeEquiv
        ((realization.equation510Boundary.clusters.molecule
            (realization.retainedActualComponentClusterEquiv Hprev part cluster).1
          ).data.incidence.maximalOvSegmentOf originalEdge) =
        definition57ExactClusterDeletedEdgeEquivSelectedSource
          (definition514ActualComponentRestriction realization.retainedExactFAtRoot Hprev part)
          cluster
          (((realization.retainedActualComponentCarrierBoundary Hprev part
            ).clusters.realizes cluster).deletedEdgeEquiv
            (((realization.retainedActualComponentCarrierBoundary Hprev part
              ).clusters.molecule cluster).data.incidence.maximalOvSegmentOf localEdge))) :
    originalEdge =
      (realization.retainedActualComponentReconstructionDataIso Hprev part cluster
        ).incidenceIso.edgeEquiv localEdge := by
  let originalR := realization.equation510Boundary.clusters.realizes
    (realization.retainedActualComponentClusterEquiv Hprev part cluster).1
  apply originalR.targetEdgeEquiv.injective
  rw [originalR.targetEdgeEquiv_source, originalR.targetEdgeEquiv_source,
    realization.retainedActualComponentReconstructionDataIso_deletedEdge_source,
    hpresentation]

end Definition510Equation529RetainedBoundary

end

end Boltzmann.HardSphere
