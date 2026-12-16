module

public import Boltzmann.HardSphere.Section5TracePaperClusterSupport

/-!
# Original edge identities of the paper joined-pair factors

The canonical reconstruction already supplies the source-segment to target
edge equivalence. At a creation trace its target is the original C base.
These readers identify both paper edges with the original selected overlap,
including the possible exchange of the two unordered endpoints.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule
noncomputable section

variable {N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
  (M : Definition57OneLayerMolecule ell)
  {G : Finset (Definition510PossibleOverlap base)} {schedule : Definition510OverlapSchedule base G}
  (trace : Definition510CreationTrace base G schedule M.molecule)

/-- Decode the original base edge of a paper cluster-owned segment using
the established canonical reconstruction equivalence. -/
def creationTrace_clusterEdgeBase (edge : Definition57ExactClusterEdge M) :
    base.1.data.incidence.Edge :=
  (definition57ExactClusterSourceDeletedEdgeTargetEquiv M trace.allODeletedCMolecule edge.1 edge.2).1

/-- A source raw edge and its entire deleted segment decode to the same
original edge under the genuine complete deletion. -/
theorem creationTrace_clusterEdgeBase_raw (edge : M.molecule.data.incidence.Edge) :
    creationTrace_clusterEdgeBase base M trace (definition57ExactClusterEdgeOfRawEdge M edge) =
      trace.edgeToBase edge := by
  unfold creationTrace_clusterEdgeBase
  rw [definition57ExactClusterSourceDeletedEdgeTargetEquiv_map]
  have same : definition57AllODeletionEdgeMap trace.allODeletion
      (Classical.choose (M.molecule.data.incidence.maximalOvSegmentOf edge).nonempty) =
      definition57AllODeletionEdgeMap trace.allODeletion edge := by
    apply (base.1.isCMolecule.sameMaximalOvSegment_iff_eq _ _).mp
    apply base.1.data.incidence.sameMaximalOvSegment_of_mem_maximalOvSegment
      (AllODeletion.cSkeletonEdgeEquiv trace.allODeletion
        (M.molecule.data.incidence.maximalOvSegmentOf edge))
    · exact definition57AllODeletion_mem_cSkeletonEdgeEquiv trace.allODeletion _
        (Classical.choose_spec (M.molecule.data.incidence.maximalOvSegmentOf edge).nonempty)
    · exact definition57AllODeletion_mem_cSkeletonEdgeEquiv trace.allODeletion _
        (M.molecule.data.incidence.mem_maximalOvSegmentOf edge)
  exact same.trans (congrFun
    (trace.chain.allODeletionEdgeMap_eq_edgeToStart base.1.isCMolecule) edge)

/-- The two paper cluster-owned edges at an O-atom decode to exactly its
original possible-overlap tag, as an unordered pair. -/
theorem creationTrace_clusterEdgeBase_oAtom (atom : Definition57LayerOAtom M) :
    Sym2.map (creationTrace_clusterEdgeBase base M trace)
        (definition57ExactOAtomClusterEdgePair M atom) =
      Sym2.mk (trace.canonicalTargetOAtomEquivSet atom.1).1.firstEdge
        (trace.canonicalTargetOAtomEquivSet atom.1).1.secondEdge := by
  rw [← trace.canonicalTargetOAtomEquivSet_bottomEdgePair_map atom.1]
  unfold definition57ExactOAtomClusterEdgePair definition510OAtomBottomEdgePair
  simp only [Sym2.map_mk, definition57ExactClusterEdgeOfBottomPort,
    creationTrace_clusterEdgeBase_raw]

/-- The selected paper pair has exactly the same original endpoints as
the trace tag of its indexing O-atom. No orientation is assumed. -/
theorem creationTrace_joinedPair_originalEdges
    (indexing : Definition57ExactPaperOAtomIndexing M) (atom : Definition57LayerOAtom M) :
    let pair := (definition510CreationTrace_carrierBoundary M trace).joinedPair (indexing.joinedPair atom)
    Sym2.mk (creationTrace_clusterEdgeBase base M trace pair.first)
        (creationTrace_clusterEdgeBase base M trace pair.second) =
      Sym2.mk (trace.canonicalTargetOAtomEquivSet atom.1).1.firstEdge
        (trace.canonicalTargetOAtomEquivSet atom.1).1.secondEdge := by
  dsimp only
  rw [← Sym2.map_mk, ← (definition510CreationTrace_carrierBoundary M trace).joinedPair
    (indexing.joinedPair atom) |>.pair_eq]
  exact creationTrace_clusterEdgeBase_oAtom base M trace atom

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
