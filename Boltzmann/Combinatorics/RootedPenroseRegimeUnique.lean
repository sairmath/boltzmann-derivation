module

public import Boltzmann.Combinatorics.RootedTruncatedPenroseCapacity
public import Boltzmann.Combinatorics.RootedTruncatedPenroseBridge

/-!
# Uniqueness of the actual page-47 forbidden regime

Locked source: COMPLETE Definition 5.7 / Proposition 5.10, printed pages
41--47, especially the final root, cluster, layer and parent edge in the
page-47 Case-2 boundary. For fixed rooted data, capacity and literal forest,
these fields are determined by the existing discovery algorithm: the first
oversized leader is unique, the final non-root discovery rank is injective,
the layer is its actual root distance, and the chosen parent edge is unique.

Consequently independently obtained forbidden regimes for the SAME forest
coincide. In particular this applies to the regime selected from an arbitrary
selection-range witness. No equality of boundaries or regimes is assumed,
and no root deletion, carrier renaming, or algorithm transport is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics.RootedTruncatedPenroseData

universe uCluster uEdge uRoot

variable {Cluster : Type uCluster} {Edge : Type uEdge} {Root : Type uRoot}
    [Fintype Cluster] [Fintype Edge] [Fintype Root]
    [DecidableEq Cluster] [LinearOrder Edge] [LinearOrder Root]

namespace ForbiddenCase2Data

variable {data : RootedTruncatedPenroseData Cluster Edge Root}
    {Lambda : ℕ} {F : Finset Edge}

/-- Two actual Case-2 boundaries have the same first oversized root. -/
theorem r0_eq (first second : ForbiddenCase2Data data Lambda F) :
    first.r0 = second.r0 :=
  data.firstOversizedLeader_unique first.firstOversized second.firstOversized

/-- The actual last non-root discovery rank identifies the last cluster. -/
theorem lastCluster_eq (first second : ForbiddenCase2Data data Lambda F) :
    first.lastCluster = second.lastCluster := by
  classical
  have hfirst : first.lastCluster ∈ data.nonRootComponentVertices F first.r0 :=
    (data.mem_nonRootComponentVertices_iff F first.r0 first.lastCluster).mpr
      ⟨first.lastCluster_ne_root,
        ((data.mem_rootLayerVertices_iff F first.r0 first.q0
          first.lastCluster).mp first.lastCluster_mem).1⟩
  have hsecond : second.lastCluster ∈ data.nonRootComponentVertices F first.r0 := by
    rw [first.r0_eq second]
    exact (data.mem_nonRootComponentVertices_iff F second.r0 second.lastCluster).mpr
      ⟨second.lastCluster_ne_root,
        ((data.mem_rootLayerVertices_iff F second.r0 second.q0
          second.lastCluster).mp second.lastCluster_mem).1⟩
  apply data.discoveryIndex_injective_on_nonRootComponent F first.r0 hfirst hsecond
  calc
    data.discoveryIndex F first.r0 first.lastCluster = Lambda - 2 :=
      first.lastDiscoveryIndex
    _ = data.discoveryIndex F first.r0 second.lastCluster := by
      rw [first.r0_eq second]
      exact second.lastDiscoveryIndex.symm

/-- The final layer is determined by the distance of the actual last cluster. -/
theorem q0_eq (first second : ForbiddenCase2Data data Lambda F) :
    first.q0 = second.q0 := by
  have hfirst := (data.mem_rootLayerVertices_iff F first.r0 first.q0
    first.lastCluster).mp first.lastCluster_mem
  have hsecond := (data.mem_rootLayerVertices_iff F second.r0 second.q0
    second.lastCluster).mp second.lastCluster_mem
  calc
    first.q0 = data.rootDistance F first.r0 first.lastCluster := hfirst.2.symm
    _ = data.rootDistance F second.r0 second.lastCluster := by
      rw [first.r0_eq second, first.lastCluster_eq second]
    _ = second.q0 := hsecond.2

/-- The actual last cluster has only one least parent-edge identity. -/
theorem o0_eq (first second : ForbiddenCase2Data data Lambda F) :
    first.o0 = second.o0 := by
  apply data.chosenParentEdge_unique first.o0_chosen
  have hchosen := second.o0_chosen
  rw [← first.r0_eq second, ← first.lastCluster_eq second] at hchosen
  exact hchosen

/-- All data fields of the actual Case-2 boundary are forced; its remaining
fields are proofs of their stated properties. -/
theorem unique (first second : ForbiddenCase2Data data Lambda F) :
    first = second := by
  have hroot := first.r0_eq second
  have hcluster := first.lastCluster_eq second
  have hlayer := first.q0_eq second
  have hedge := first.o0_eq second
  cases first
  cases second
  cases hroot
  cases hcluster
  cases hlayer
  cases hedge
  rfl

/-- At most one actual boundary exists for fixed rooted data and forest. -/
instance instSubsingleton : Subsingleton (ForbiddenCase2Data data Lambda F) where
  allEq := unique

end ForbiddenCase2Data

/-- The two page-47 cases are disjoint, and the Case-2 boundary is unique.
Thus a regime is determined by the SAME rooted data, capacity and forest. -/
theorem forbiddenRegime_unique
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {Lambda : ℕ} {F : Finset Edge}
    (first second : ForbiddenRegime data Lambda F) : first = second := by
  cases first with
  | case1 allSmall =>
      cases second with
      | case1 _ => rfl
      | case2 boundary =>
          exact False.elim
            ((Nat.ne_of_lt (allSmall boundary.r0)) boundary.component_card_eq)
  | case2 firstBoundary =>
      cases second with
      | case1 allSmall =>
          exact False.elim
            ((Nat.ne_of_lt (allSmall firstBoundary.r0)) firstBoundary.component_card_eq)
      | case2 secondBoundary =>
          exact congrArg ForbiddenRegime.case2 (firstBoundary.unique secondBoundary)

/-- Regime uniqueness does not assert that a regime exists for every forest. -/
instance instSubsingletonForbiddenRegime
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (F : Finset Edge) :
    Subsingleton (ForbiddenRegime data Lambda F) where
  allEq := data.forbiddenRegime_unique

/-- Literal forbidden-edge membership is independent of the regime witness. -/
theorem isForbidden_regime_iff
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {Lambda : ℕ} {F : Finset Edge}
    (first second : ForbiddenRegime data Lambda F) (edge : Edge) :
    data.IsForbidden first edge ↔ data.IsForbidden second edge := by
  rw [data.forbiddenRegime_unique first second]

/-- The actual filtered forbidden finset is independent of the regime witness. -/
theorem forbiddenSet_regime_eq
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (E : Finset Edge) {Lambda : ℕ} {F : Finset Edge}
    (first second : ForbiddenRegime data Lambda F) :
    data.forbiddenSet E first = data.forbiddenSet E second := by
  rw [data.forbiddenRegime_unique first second]

/-- The regime chosen by the existing range-witness construction agrees with
ANY independently obtained actual regime for the very same selected forest. -/
theorem selectionForestRegime_eq
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (E : Finset Edge) (htwo : 2 ≤ Lambda)
    (F : data.SelectionForest Lambda E)
    (regime : ForbiddenRegime data Lambda F.1) :
    data.selectionForestRegime Lambda E htwo F = regime :=
  data.forbiddenRegime_unique _ _

end Boltzmann.Combinatorics.RootedTruncatedPenroseData
