module

public import Boltzmann.HardSphere.Definition529ActualComponentReconstructionDeletedEdge

/-!
# Actual reconstructed endpoint edges from full owned-edge presentations

An original and local reconstructed edge may be presented in independently
chosen cluster-owned edge slots. Equality of the COMPLETE original owned
edge with the actual restriction image identifies both its cluster owner
and its maximal ov-segment. The two stored reconstruction equations then
prove that the original raw edge is the image under the SAME actual
component reconstruction isomorphism.

The heterogeneous reader retains arbitrary original endpoint slots. Its
cast reader makes the exact dependent carrier transport explicit. Neither
statement assumes raw-edge alignment, line-based edge identification, an
interaction context, a choice of joined-pair orientation, or new dynamics.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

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
    (localOwnedEdge : Definition57ExactClusterEdge
      (definition514ActualComponentOneLayerMolecule
        realization.retainedExactFAtRoot Hprev part))
    (originalOwnedEdge : Definition57ExactClusterEdge realization.retained)
    (howned : originalOwnedEdge =
      definition57ExactClusterEdgeEmbeddingSelectedSource
        (source := realization.retained)
        (target := definition514ActualComponentOneLayerMolecule
          realization.retainedExactFAtRoot Hprev part)
        (definition514ActualComponentRestriction realization.retainedExactFAtRoot Hprev part)
        localOwnedEdge)
    (localRawEdge : ((realization.retainedActualComponentCarrierBoundary Hprev part
      ).clusters.molecule localOwnedEdge.1).data.incidence.Edge)
    (originalRawEdge : (realization.equation510Boundary.clusters.molecule
      originalOwnedEdge.1).data.incidence.Edge)
    (hlocal : ((realization.retainedActualComponentCarrierBoundary Hprev part
      ).clusters.realizes localOwnedEdge.1).deletedEdgeEquiv
        (((realization.retainedActualComponentCarrierBoundary Hprev part
          ).clusters.molecule localOwnedEdge.1).data.incidence.maximalOvSegmentOf
            localRawEdge) = localOwnedEdge.2)
    (horiginal : (realization.equation510Boundary.clusters.realizes
      originalOwnedEdge.1).deletedEdgeEquiv
        ((realization.equation510Boundary.clusters.molecule
          originalOwnedEdge.1).data.incidence.maximalOvSegmentOf originalRawEdge) =
      originalOwnedEdge.2)

include howned hlocal horiginal

/-- Matching complete owned-edge presentations force the actual original
raw edge to be the SAME reconstruction-isomorphism image. The original
cluster slot remains arbitrary and is related by heterogeneous equality. -/
theorem retainedActualComponentEndpointPresentation_rawEdge_heq :
    HEq originalRawEdge
      ((realization.retainedActualComponentReconstructionDataIso
        Hprev part localOwnedEdge.1).incidenceIso.edgeEquiv localRawEdge) := by
  subst originalOwnedEdge
  apply heq_of_eq
  apply realization.retainedActualComponentReconstructionDataIso_rawEdge_eq_of_deletedEdge
    Hprev part localOwnedEdge.1 localRawEdge originalRawEdge
  exact horiginal.trans (congrArg
    (definition57ExactClusterDeletedEdgeEquivSelectedSource
      (source := realization.retained)
      (target := definition514ActualComponentOneLayerMolecule
        realization.retainedExactFAtRoot Hprev part)
      (definition514ActualComponentRestriction realization.retainedExactFAtRoot Hprev part)
      localOwnedEdge.1) hlocal).symm

/-- Explicit carrier-transport version of the endpoint reader. The cast
is induced by the supplied full sigma-owned-edge equality, not by a
cardinality equality or a separately assumed raw-edge correspondence. -/
theorem retainedActualComponentEndpointPresentation_rawEdge_cast :
    cast (congrArg
      (fun owned : Definition57ExactClusterEdge realization.retained =>
        (realization.equation510Boundary.clusters.molecule owned.1).data.incidence.Edge)
      howned) originalRawEdge =
      (realization.retainedActualComponentReconstructionDataIso
        Hprev part localOwnedEdge.1).incidenceIso.edgeEquiv localRawEdge := by
  subst originalOwnedEdge
  exact eq_of_heq
    (realization.retainedActualComponentEndpointPresentation_rawEdge_heq
      Hprev part localOwnedEdge _ rfl localRawEdge originalRawEdge hlocal horiginal)

end Definition510Equation529RetainedBoundary

end

end Boltzmann.HardSphere
