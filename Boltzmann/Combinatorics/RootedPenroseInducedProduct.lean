module

public import Boltzmann.Combinatorics.RootedPenroseInducedAllowed

/-!
# Actual local allowed-prime products on complete-component restrictions

Locked source: the COMPLETE Definition 5.7 and Proposition 5.10 proof,
printed pages 41--47, especially (5.21)--(5.22), (5.29), and the product
decomposition proving (5.14) on page 45. The local index below is the
EXISTING allowed-prime set computed from genuinely induced rooted data,
not an original owner fiber renamed as a local Penrose construction.

The final consumer uses the CONSTRUCTED local selection-range inhabitant
and its actual selected forbidden regime. Regular smallness rules out
Case 2 for either choice of regime. Every factor is the original edge
factor pulled back along the literal inclusion; no aggregate identity is
used to infer factorwise equality. The same capacity and all original
retained roots and possible-edge identities remain.

This is finite multiplier transport. Identifying its induced possible
edges and inherited order with an independently reconstructed physical
component still requires the physical ancestry/order adapter. No flow,
AE fiber, complete (5.14), (5.59), or weighted (5.88) identity is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics.RootedTruncatedPenroseData

universe u v w

variable {Cluster : Type u} {Edge : Type v} {Root : Type w}
  [Fintype Cluster] [Fintype Edge] [Fintype Root]
  [DecidableEq Cluster] [DecidableEq Edge]
  [LinearOrder Edge] [LinearOrder Root]

open scoped BigOperators

noncomputable section

omit [DecidableEq Edge] in
/-- Genuine regular smallness forces ANY existing forbidden regime to be
Case 1; this includes regimes constructed from arbitrary range witnesses. -/
theorem forbiddenRegime_eq_case1_of_allRootComponentsSmall
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {Lambda : ℕ} {F : Finset Edge} (small : data.AllRootComponentsSmall Lambda F)
    (regime : ForbiddenRegime data Lambda F) : regime = .case1 small := by
  cases regime with
  | case1 _ => rfl
  | case2 boundary =>
      exact False.elim ((Nat.ne_of_lt (small boundary.r0)) boundary.component_card_eq)

/-- The independently computed local Case-1 AL-prime product is exactly
the original AL-prime product restricted to internal retained edges. -/
theorem prod_penroseAllowedPrime_case1_inducedOn
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (kept : Finset Cluster) (F : Finset Edge)
    (closed : ∀ {first second : Cluster}, first ∈ kept →
      data.SameComponentAt F first second → second ∈ kept)
    (E : Finset Edge) {Lambda : ℕ} (small : data.AllRootComponentsSmall Lambda F)
    {R : Type*} [CommMonoid R] (factor : Edge → R) :
    (∏ edge ∈ penroseAllowedPrime (data.inducedEdges kept E) (data.inducedEdges kept F)
        ((data.inducedOn kept).forbiddenSet (data.inducedEdges kept E)
          (.case1 (data.allRootComponentsSmall_inducedOn kept F closed small)))
        ((data.inducedOn kept).discardedInternalEdges
          (data.inducedEdges kept E) (data.inducedEdges kept F)), factor edge.1) =
      ∏ edge ∈ (penroseAllowedPrime E F (data.forbiddenSet E (.case1 small))
          (data.discardedInternalEdges E F)).filter
            (fun edge => ∀ vertex ∈ data.clusterGraph.endpoints edge, vertex ∈ kept),
        factor edge := by
  classical
  rw [← data.penroseAllowedPrime_case1_inducedOn_map kept F closed E small,
    Finset.prod_map]
  rfl

/-- Finite multiplier transport for the ACTUAL original and constructed
local selection forests, with their own selected forbidden regimes. -/
theorem prod_penroseAllowedPrime_inducedSelectionForest
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (kept : Finset Cluster) (Lambda : ℕ) (E : Finset Edge) (two_le_Lambda : 2 ≤ Lambda)
    (F : data.SelectionForest Lambda E)
    (closed : ∀ {first second : Cluster}, first ∈ kept →
      data.SameComponentAt F.1 first second → second ∈ kept)
    (small : data.AllRootComponentsSmall Lambda F.1)
    {R : Type*} [CommMonoid R] (factor : Edge → R) :
    let localF := data.inducedSelectionForest kept Lambda E two_le_Lambda F closed small
    (∏ edge ∈ penroseAllowedPrime (data.inducedEdges kept E) localF.1
        ((data.inducedOn kept).forbiddenSet (data.inducedEdges kept E)
          ((data.inducedOn kept).selectionForestRegime Lambda
            (data.inducedEdges kept E) two_le_Lambda localF))
        ((data.inducedOn kept).discardedInternalEdges (data.inducedEdges kept E) localF.1),
        factor edge.1) =
      ∏ edge ∈ (penroseAllowedPrime E F.1
          (data.forbiddenSet E (data.selectionForestRegime Lambda E two_le_Lambda F))
          (data.discardedInternalEdges E F.1)).filter
            (fun edge => ∀ vertex ∈ data.clusterGraph.endpoints edge, vertex ∈ kept),
        factor edge := by
  classical
  dsimp only
  rw [data.forbiddenRegime_eq_case1_of_allRootComponentsSmall small
      (data.selectionForestRegime Lambda E two_le_Lambda F),
    (data.inducedOn kept).forbiddenRegime_eq_case1_of_allRootComponentsSmall
      (data.allRootComponentsSmall_inducedOn kept F.1 closed small)
      ((data.inducedOn kept).selectionForestRegime Lambda
        (data.inducedEdges kept E) two_le_Lambda
        (data.inducedSelectionForest kept Lambda E two_le_Lambda F closed small))]
  exact data.prod_penroseAllowedPrime_case1_inducedOn kept F.1 closed E small factor

end

end Boltzmann.Combinatorics.RootedTruncatedPenroseData
