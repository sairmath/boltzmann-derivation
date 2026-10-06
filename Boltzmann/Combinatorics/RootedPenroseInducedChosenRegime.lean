module

public import Boltzmann.Combinatorics.RootedPenroseInducedAllowed
public import Boltzmann.Combinatorics.RootedPenroseRegimeUnique

/-!
# Actual selected-regime AL-prime under regular component restriction

Locked source: COMPLETE Definition 5.7 / Proposition 5.10, printed pages
41--47, especially the Case-1 algorithm and the actual AL-prime carrier.
The original forest is in the existing selection range. Its induced forest
is constructed by inducedSelectionForest, using the restricted forest as
an actual algorithm input, not an assumed local range witness.

Both forbidden sets below use the existing selectionForestRegime, choosing
their witnesses independently. Proved regime uniqueness identifies each
with its actual Case-1 regime. The existing component-closed locality theorem
then identifies local AL-prime membership with original membership, and
forgetting only the internal-endpoint proof gives an exact finite-set map.

Closure is under ORIGINAL forest connectivity and the same capacity is used.
Empty regions, rootless regions and repeated component roots are permitted.
No Case-2 deletion locality, physical molecule adapter, dynamical factor or
operator identity is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics.RootedTruncatedPenroseData

universe uCluster uEdge uRoot

variable {Cluster : Type uCluster} {Edge : Type uEdge} {Root : Type uRoot}
    [Fintype Cluster] [Fintype Edge] [Fintype Root]
    [DecidableEq Cluster] [LinearOrder Edge] [LinearOrder Root]

noncomputable section

/-- Recomputed AL-prime membership for the constructed local forest agrees
with original membership at their independently chosen actual regimes. -/
theorem mem_penroseAllowedPrime_inducedSelectionForest_iff
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (kept : Finset Cluster) (Lambda : ℕ) (E : Finset Edge) (two_le : 2 ≤ Lambda)
    (F : data.SelectionForest Lambda E)
    (closed : ∀ {first second : Cluster}, first ∈ kept →
      data.SameComponentAt F.1 first second → second ∈ kept)
    (small : data.AllRootComponentsSmall Lambda F.1)
    (edge : {edge : Edge // ∀ vertex ∈ data.clusterGraph.endpoints edge, vertex ∈ kept}) :
    let localF := data.inducedSelectionForest kept Lambda E two_le F closed small
    edge ∈ penroseAllowedPrime (data.inducedEdges kept E) localF.1
        ((data.inducedOn kept).forbiddenSet (data.inducedEdges kept E)
          ((data.inducedOn kept).selectionForestRegime Lambda
            (data.inducedEdges kept E) two_le localF))
        ((data.inducedOn kept).discardedInternalEdges
          (data.inducedEdges kept E) localF.1) ↔
      edge.1 ∈ penroseAllowedPrime E F.1
        (data.forbiddenSet E (data.selectionForestRegime Lambda E two_le F))
        (data.discardedInternalEdges E F.1) := by
  dsimp only
  rw [data.forbiddenRegime_unique
      (data.selectionForestRegime Lambda E two_le F) (.case1 small),
    (data.inducedOn kept).forbiddenRegime_unique
      ((data.inducedOn kept).selectionForestRegime Lambda
        (data.inducedEdges kept E) two_le
        (data.inducedSelectionForest kept Lambda E two_le F closed small))
      (.case1 (data.allRootComponentsSmall_inducedOn kept F.1 closed small))]
  exact data.mem_penroseAllowedPrime_case1_inducedOn_iff kept F.1 closed E small edge

/-- Forgetting only the endpoint-membership proof maps the ACTUAL local
selected-regime AL-prime onto the internal part of the ACTUAL original one. -/
theorem penroseAllowedPrime_inducedSelectionForest_map
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (kept : Finset Cluster) (Lambda : ℕ) (E : Finset Edge) (two_le : 2 ≤ Lambda)
    (F : data.SelectionForest Lambda E)
    (closed : ∀ {first second : Cluster}, first ∈ kept →
      data.SameComponentAt F.1 first second → second ∈ kept)
    (small : data.AllRootComponentsSmall Lambda F.1) :
    let localF := data.inducedSelectionForest kept Lambda E two_le F closed small
    (penroseAllowedPrime (data.inducedEdges kept E) localF.1
        ((data.inducedOn kept).forbiddenSet (data.inducedEdges kept E)
          ((data.inducedOn kept).selectionForestRegime Lambda
            (data.inducedEdges kept E) two_le localF))
        ((data.inducedOn kept).discardedInternalEdges
          (data.inducedEdges kept E) localF.1)).map
        (Function.Embedding.subtype
          fun edge => ∀ vertex ∈ data.clusterGraph.endpoints edge, vertex ∈ kept) =
      (penroseAllowedPrime E F.1
        (data.forbiddenSet E (data.selectionForestRegime Lambda E two_le F))
        (data.discardedInternalEdges E F.1)).filter
          (fun edge => ∀ vertex ∈ data.clusterGraph.endpoints edge, vertex ∈ kept) := by
  dsimp only
  rw [data.forbiddenRegime_unique
      (data.selectionForestRegime Lambda E two_le F) (.case1 small),
    (data.inducedOn kept).forbiddenRegime_unique
      ((data.inducedOn kept).selectionForestRegime Lambda
        (data.inducedEdges kept E) two_le
        (data.inducedSelectionForest kept Lambda E two_le F closed small))
      (.case1 (data.allRootComponentsSmall_inducedOn kept F.1 closed small))]
  exact data.penroseAllowedPrime_case1_inducedOn_map kept F.1 closed E small

end

end Boltzmann.Combinatorics.RootedTruncatedPenroseData
