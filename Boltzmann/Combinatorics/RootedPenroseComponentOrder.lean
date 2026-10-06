module

public import Boltzmann.Combinatorics.RootedPenroseInducedSelection
public import Boltzmann.Combinatorics.RootedTruncatedPenroseAllowed

/-!
# The regular Penrose construction uses only componentwise edge order

Source: Proposition 5.10, proof part 4, pages 46--47. In Case 1 the only
edge-order comparison in the forbidden set is between two edges internal
to the SAME rooted component of the original F. Orders between different
components may change. The original graph, roots, forest and capacity are
unchanged; all four original forbidden clauses are retained.

This is the order-locality step needed before applying physical relabeling.
It is not a global order-isomorphism assumption, and it makes no Case-2
claim. No dynamics or raw-fiber almost-everywhere conclusion occurs here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics.RootedTruncatedPenroseData

universe u v w

variable {Cluster : Type u} {Edge : Type v} {Root : Type w}
  [Fintype Cluster] [Fintype Edge] [Fintype Root]
  [DecidableEq Cluster] [DecidableEq Edge] [LinearOrder Root]

noncomputable section

variable (data : RootedTruncatedPenroseData Cluster Edge Root)
  (F : Finset Edge) (firstOrder secondOrder : LinearOrder Edge)
  (orderWithin : ∀ (root : Root) (first second : Edge),
    data.EdgeInternalTo (data.rootComponentVertices F root) first →
    data.EdgeInternalTo (data.rootComponentVertices F root) second →
    (firstOrder.lt first second ↔ secondOrder.lt first second))

include orderWithin

omit [DecidableEq Cluster] [DecidableEq Edge] in
private theorem clause3_order_iff (region : Finset Cluster) (edge : Edge) :
    (letI := firstOrder; data.ForbiddenClause3Within F region edge) ↔
      (letI := secondOrder; data.ForbiddenClause3Within F region edge) := by
  have transfer (lower upper : LinearOrder Edge)
      (compatible : ∀ (root : Root) (first second : Edge),
        data.EdgeInternalTo (data.rootComponentVertices F root) first →
        data.EdgeInternalTo (data.rootComponentVertices F root) second →
        lower.lt first second → upper.lt first second) :
      (letI := lower; data.ForbiddenClause3Within F region edge) →
        (letI := upper; data.ForbiddenClause3Within F region edge) := by
    rintro ⟨root, leader, q, Q, Qregion, K, Kregion, Qlayer, Klayer,
      absent, joins, selected, selectedMem, selectedJoins, unique, earlier⟩
    have Qroot := (data.mem_rootLayerVertices_iff F root q Q).mp Qlayer |>.1
    have Kroot := (data.mem_rootLayerVertices_iff F root (q + 1) K).mp Klayer |>.1
    have edgeInternal : data.EdgeInternalTo (data.rootComponentVertices F root) edge :=
      ⟨Q, Qroot, K, Kroot, joins⟩
    have selectedInternal :
        data.EdgeInternalTo (data.rootComponentVertices F root) selected := by
      obtain ⟨parent, parentLayer, parentJoins⟩ := selectedJoins
      exact ⟨parent, (data.mem_rootLayerVertices_iff F root q parent).mp parentLayer |>.1,
        K, Kroot, parentJoins⟩
    exact ⟨root, leader, q, Q, Qregion, K, Kregion, Qlayer, Klayer,
      absent, joins, selected, selectedMem, selectedJoins, unique,
      compatible root edge selected edgeInternal selectedInternal earlier⟩
  exact ⟨transfer firstOrder secondOrder (fun r a b ha hb => (orderWithin r a b ha hb).mp),
    transfer secondOrder firstOrder (fun r a b ha hb => (orderWithin r a b ha hb).mpr)⟩

omit [DecidableEq Cluster] [DecidableEq Edge] [LinearOrder Root] in
private theorem chosenParent_order_iff (root : Root) (cluster : Cluster) (edge : Edge)
    (member : cluster ∈ data.rootComponentVertices F root) :
    (letI := firstOrder; data.IsChosenParentEdge F root cluster edge) ↔
      (letI := secondOrder; data.IsChosenParentEdge F root cluster edge) := by
  have internal (candidate : Edge) (parent : data.IsParentCandidate F root cluster candidate) :
      data.EdgeInternalTo (data.rootComponentVertices F root) candidate := by
    obtain ⟨earlier, connects, _⟩ := parent.2
    have joined : data.SameComponentAt F earlier cluster :=
      Relation.EqvGen.rel _ _ ⟨⟨candidate, parent.1⟩, connects⟩
    exact ⟨earlier, data.rootComponentVertices_closed F root member joined.symm,
      cluster, member, connects⟩
  have compare (first second : Edge)
      (a : data.IsParentCandidate F root cluster first)
      (b : data.IsParentCandidate F root cluster second) :
      firstOrder.le first second ↔ secondOrder.le first second := by
    have lower : firstOrder.le first second ↔ ¬ firstOrder.lt second first := by
      letI := firstOrder
      exact not_lt.symm
    have upper : secondOrder.le first second ↔ ¬ secondOrder.lt second first := by
      letI := secondOrder
      exact not_lt.symm
    exact lower.trans ((not_congr
      (orderWithin root second first (internal second b) (internal first a))).trans upper.symm)
  constructor
  · rintro ⟨candidate, least⟩
    exact ⟨candidate, fun other h => (compare edge other candidate h).mp (least other h)⟩
  · rintro ⟨candidate, least⟩
    exact ⟨candidate, fun other h => (compare edge other candidate h).mpr (least other h)⟩

omit [DecidableEq Edge] in
/-- On a regular input, the actual selection algorithm ignores edge
comparisons between distinct components. Reachedness uses the existing
Case-1 theorem, and least-parent choices are compared on their real fibers. -/
theorem selection_case1_eq_of_componentOrder
    {Lambda : ℕ} (small : data.AllRootComponentsSmall Lambda F) :
    (letI := firstOrder; data.selection Lambda F) =
      (letI := secondOrder; data.selection Lambda F) := by
  ext edge
  simp only [mem_selection_iff]
  apply and_congr_right
  intro _
  apply exists_congr
  intro root
  apply exists_congr
  intro cluster
  apply and_congr_right
  intro _
  have reachedFirst : (letI := firstOrder; data.SelectedByRoot Lambda F root cluster) ↔
      data.IsComponentLeader F root ∧ cluster ∈ data.rootComponentVertices F root := by
    letI := firstOrder
    exact data.selectedByRoot_iff_of_allRootComponentsSmall small root cluster
  have reachedSecond : (letI := secondOrder; data.SelectedByRoot Lambda F root cluster) ↔
      data.IsComponentLeader F root ∧ cluster ∈ data.rootComponentVertices F root := by
    letI := secondOrder
    exact data.selectedByRoot_iff_of_allRootComponentsSmall small root cluster
  rw [reachedFirst, reachedSecond]
  apply and_congr_right
  intro reached
  exact chosenParent_order_iff data F firstOrder secondOrder orderWithin root cluster edge reached.2

omit [DecidableEq Edge] in
/-- The original Case-1 forbidden set is independent of comparisons
between different rooted components. Its clause-(3) comparison stays inside
one actual F-component, as proved from the original layer witnesses. -/
theorem forbiddenSet_case1_eq_of_componentOrder
    (E : Finset Edge) {Lambda : ℕ} (small : data.AllRootComponentsSmall Lambda F) :
    (letI := firstOrder; data.forbiddenSet E (.case1 small)) =
      (letI := secondOrder; data.forbiddenSet E (.case1 small)) := by
  ext edge
  simp only [mem_forbiddenSet_iff]
  apply and_congr_right
  intro _
  exact or_congr Iff.rfl (or_congr Iff.rfl
    (or_congr (clause3_order_iff data F firstOrder secondOrder orderWithin _ edge) Iff.rfl))

/-- Recompute both original Case-1 AL sets; their equality follows from
the four-clause proof, without an allowed-set alignment hypothesis. -/
theorem penroseAllowedSet_case1_eq_of_componentOrder
    (E : Finset Edge) {Lambda : ℕ} (small : data.AllRootComponentsSmall Lambda F) :
    (letI := firstOrder; penroseAllowedSet E F (data.forbiddenSet E (.case1 small))) =
      (letI := secondOrder; penroseAllowedSet E F (data.forbiddenSet E (.case1 small))) := by
  exact congrArg (penroseAllowedSet E F)
    (data.forbiddenSet_case1_eq_of_componentOrder F firstOrder secondOrder orderWithin E small)

/-- Removing the SAME actual discarded-internal set gives the exact
Case-1 AL-prime equality, including rootless and empty components. -/
theorem penroseAllowedPrime_case1_eq_of_componentOrder
    (E : Finset Edge) {Lambda : ℕ} (small : data.AllRootComponentsSmall Lambda F) :
    (letI := firstOrder; penroseAllowedPrime E F (data.forbiddenSet E (.case1 small))
      (data.discardedInternalEdges E F)) =
      (letI := secondOrder; penroseAllowedPrime E F (data.forbiddenSet E (.case1 small))
        (data.discardedInternalEdges E F)) := by
  exact congrArg (fun forbidden =>
    penroseAllowedPrime E F forbidden (data.discardedInternalEdges E F))
    (data.forbiddenSet_case1_eq_of_componentOrder F firstOrder secondOrder orderWithin E small)

end

end Boltzmann.Combinatorics.RootedTruncatedPenroseData
