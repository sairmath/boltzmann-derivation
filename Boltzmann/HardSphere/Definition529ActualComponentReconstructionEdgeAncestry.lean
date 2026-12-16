module

public import Boltzmann.HardSphere.Definition529ActualComponentReconstructionIso
public import Boltzmann.HardSphere.AllODeletionRestrictedClusterEdgeAncestry

/-!
# Actual component reconstruction preserves original raw-edge ancestry

The full actual component reconstruction isomorphism is the existing one:
the local stored reconstruction's canonicalization, the actual restricted
cluster comparison of the two stored complete deletions, and the inverse
canonicalization of the ORIGINAL supplied reconstruction. This file reads
that same composite on raw edges, using both canonical target-edge laws.

A specified local source ancestor gives the corresponding global deletion
image after the actual source-component decoder. Every reconstructed edge
also has such an ancestor: take an actual member of the nonempty original
maximal ov-segment supplied by its stored deleted-edge equivalence. The
stored source-to-target law proves the forward ancestry of that member.
No inverse raw-edge map, new deletion chain, or new comparison is chosen.

No private implementation declaration is referenced. The two actual
Definition-5.14 slot cases only expose the existing canonical restriction
carriers. No interaction, prescribed-flow or overlap-order assertion is made.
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

/-- The SAME full actual reconstruction comparison takes a local edge
with a specified genuine source ancestor to the ORIGINAL stored terminal
edge having the corresponding global forward-deletion ancestry. -/
theorem retainedActualComponentReconstructionDataIso_targetEdge_source_of_ancestry
    (sourceEdge : (definition514ActualComponentOneLayerMolecule
      realization.retainedExactFAtRoot Hprev part).molecule.data.incidence.Edge)
    (edge : ((realization.retainedActualComponentCarrierBoundary Hprev part
      ).clusters.molecule cluster).data.incidence.Edge)
    (hancestry :
      (((realization.retainedActualComponentCarrierBoundary Hprev part
        ).clusters.realizes cluster).targetEdgeEquiv edge).1 =
        definition57AllODeletionEdgeMap
          ((realization.retainedActualComponentCarrierBoundary Hprev part
            ).clusters.realizes cluster).globalDeletion.deletion sourceEdge) :
    ((realization.equation510Boundary.clusters.realizes
        (realization.retainedActualComponentClusterEquiv Hprev part cluster).1).targetEdgeEquiv
      ((realization.retainedActualComponentReconstructionDataIso Hprev part cluster
        ).incidenceIso.edgeEquiv edge)).1 =
      definition57AllODeletionEdgeMap
        (realization.equation510Boundary.clusters.realizes
          (realization.retainedActualComponentClusterEquiv Hprev part cluster).1
            ).globalDeletion.deletion
        (((definition514ActualComponentRestriction realization.retainedExactFAtRoot Hprev part
          ).edgeEquiv.symm sourceEdge).1) := by
  let localR := (realization.retainedActualComponentCarrierBoundary Hprev part
    ).clusters.realizes cluster
  let originalR := realization.equation510Boundary.clusters.realizes
    (realization.retainedActualComponentClusterEquiv Hprev part cluster).1
  have hcanonical :
      (definition57ExactClusterTargetEdgeEquiv
        (definition514ActualComponentOneLayerMolecule
          realization.retainedExactFAtRoot Hprev part)
        localR.globalDeletion cluster
        (localR.canonicalDataIso.incidenceIso.edgeEquiv edge)).1 =
          definition57AllODeletionEdgeMap localR.globalDeletion.deletion sourceEdge :=
    (localR.canonicalDataIso_targetEdge edge).trans hancestry
  rw [← originalR.canonicalDataIso_targetEdge]
  cases part with
  | none =>
      let middle := (AllODeletion.restrictedClusterPhysicalIso realization.retained.molecule
        originalR.globalDeletion.deletion
        (definition514ActualComponentSet realization.retainedExactFAtRoot Hprev none)
        localR.globalDeletion.deletion cluster).dataIso
      change (definition57ExactClusterTargetEdgeEquiv realization.retained
        originalR.globalDeletion
        (realization.retainedActualComponentClusterEquiv Hprev none cluster).1
        (originalR.canonicalDataIso.incidenceIso.edgeEquiv
          (originalR.canonicalDataIso.incidenceIso.edgeEquiv.symm
            (middle.incidenceIso.edgeEquiv
              (localR.canonicalDataIso.incidenceIso.edgeEquiv edge))))).1 = _
      rw [Equiv.apply_symm_apply]
      exact AllODeletion.restrictedClusterPhysicalIso_edge_source_of_ancestry
        realization.retained.molecule originalR.globalDeletion.deletion
        (definition514ActualComponentSet realization.retainedExactFAtRoot Hprev none)
        localR.globalDeletion.deletion cluster sourceEdge
        (localR.canonicalDataIso.incidenceIso.edgeEquiv edge) hcanonical
  | some root =>
      let middle := (AllODeletion.restrictedClusterPhysicalIso realization.retained.molecule
        originalR.globalDeletion.deletion
        (definition514ActualComponentSet realization.retainedExactFAtRoot Hprev (some root))
        localR.globalDeletion.deletion cluster).dataIso
      change (definition57ExactClusterTargetEdgeEquiv realization.retained
        originalR.globalDeletion
        (realization.retainedActualComponentClusterEquiv Hprev (some root) cluster).1
        (originalR.canonicalDataIso.incidenceIso.edgeEquiv
          (originalR.canonicalDataIso.incidenceIso.edgeEquiv.symm
            (middle.incidenceIso.edgeEquiv
              (localR.canonicalDataIso.incidenceIso.edgeEquiv edge))))).1 = _
      rw [Equiv.apply_symm_apply]
      exact AllODeletion.restrictedClusterPhysicalIso_edge_source_of_ancestry
        realization.retained.molecule originalR.globalDeletion.deletion
        (definition514ActualComponentSet realization.retainedExactFAtRoot Hprev (some root))
        localR.globalDeletion.deletion cluster sourceEdge
        (localR.canonicalDataIso.incidenceIso.edgeEquiv edge) hcanonical

/-- Every actual reconstructed edge has the claimed global ancestry.
The source edge is an actual member of its stored nonempty original
maximal ov-segment, not a fictitious inverse of complete deletion. Both
stored complete deletions and the full comparison remain unchanged. -/
theorem retainedActualComponentReconstructionDataIso_targetEdge_source
    (edge : ((realization.retainedActualComponentCarrierBoundary Hprev part
      ).clusters.molecule cluster).data.incidence.Edge) :
    let localR := (realization.retainedActualComponentCarrierBoundary Hprev part
      ).clusters.realizes cluster
    let sourceSegment := localR.deletedEdgeEquiv
      (((realization.retainedActualComponentCarrierBoundary Hprev part
        ).clusters.molecule cluster).data.incidence.maximalOvSegmentOf edge)
    ((realization.equation510Boundary.clusters.realizes
        (realization.retainedActualComponentClusterEquiv Hprev part cluster).1).targetEdgeEquiv
      ((realization.retainedActualComponentReconstructionDataIso Hprev part cluster
        ).incidenceIso.edgeEquiv edge)).1 =
      definition57AllODeletionEdgeMap
        (realization.equation510Boundary.clusters.realizes
          (realization.retainedActualComponentClusterEquiv Hprev part cluster).1
            ).globalDeletion.deletion
        (((definition514ActualComponentRestriction realization.retainedExactFAtRoot Hprev part
          ).edgeEquiv.symm (Classical.choose sourceSegment.1.nonempty)).1) := by
  let localR := (realization.retainedActualComponentCarrierBoundary Hprev part
    ).clusters.realizes cluster
  let sourceSegment := localR.deletedEdgeEquiv
    (((realization.retainedActualComponentCarrierBoundary Hprev part
      ).clusters.molecule cluster).data.incidence.maximalOvSegmentOf edge)
  apply realization.retainedActualComponentReconstructionDataIso_targetEdge_source_of_ancestry
    Hprev part cluster (Classical.choose sourceSegment.1.nonempty) edge
  exact (congrArg Subtype.val (localR.targetEdgeEquiv_source edge)).trans
    (localR.sourceDeletedEdgeTargetEquiv_map sourceSegment)

end Definition510Equation529RetainedBoundary

end

end Boltzmann.HardSphere
