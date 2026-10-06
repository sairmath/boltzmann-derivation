module

public import Boltzmann.Combinatorics.RankedForestPathDomain
public import Boltzmann.Combinatorics.PlaneForestCounting

/-!
# Actual ranked forests produce a bounded exponential-size plane shape

Source application: Proposition 7.2, proof part 2. Enumerate the original
vertex carrier once. At each position place the constructed slot tree for
that root; unused root positions are empty slot trees. Keep their empty
slots as plane leaves. There are exactly (k+1)*|Vertex| plane nodes and at
most k children per node. Thus the existing counted plane-forest carrier
applies with no supplied realization or node-count hypothesis.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics.FiniteUndirectedMultigraph.RankedForestCertificate

open Classical
variable {Vertex Edge : Type*} [Fintype Vertex] [Fintype Edge]
variable {G : FiniteUndirectedMultigraph Vertex Edge}
noncomputable section

/-- Ordered slot trees at all vertex positions. Empty root fibers and
empty child slots are retained, so every index is explicitly represented. -/
def planeForest (certificate : G.RankedForestCertificate) {k : ℕ}
    (slots : ∀ parent : Vertex, {edge : Edge // certificate.edgeParent edge = parent} ↪ Fin k) :
    PlaneForest :=
  PlaneForest.ofTrees (List.ofFn (fun index : Fin (Fintype.card Vertex) =>
    (certificate.slotTree slots ((Fintype.equivFin Vertex).symm index)).toPlaneTree))

/-- The complete plane shape costs exactly k+1 nodes per original vertex,
including all root-position markers and absent-child markers. -/
theorem planeForest_numNodes (certificate : G.RankedForestCertificate) {k : ℕ}
    (slots : ∀ parent : Vertex, {edge : Edge // certificate.edgeParent edge = parent} ↪ Fin k) :
    (certificate.planeForest slots).numNodes = (k + 1) * Fintype.card Vertex := by
  simp only [planeForest, PlaneForest.numNodes_ofTrees, List.map_ofFn,
    List.sum_ofFn, Function.comp_apply, SlotTree.toPlaneTree_numNodes,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one, ← Finset.mul_sum]
  rw [(Fintype.equivFin Vertex).symm.sum_comp
    (fun root => (certificate.slotTree slots root).numNodes), certificate.sum_slotTree_numNodes slots]
  ring

/-- All actual plane nodes obey the same k-child bound. -/
theorem planeForest_bounded (certificate : G.RankedForestCertificate) {k : ℕ}
    (slots : ∀ parent : Vertex, {edge : Edge // certificate.edgeParent edge = parent} ↪ Fin k) :
    (certificate.planeForest slots).Bounded k := by
  rw [planeForest, PlaneForest.bounded_ofTrees_iff]
  intro tree member
  obtain ⟨index, rfl⟩ := List.mem_ofFn.mp member
  exact SlotTree.toPlaneTree_bounded _

end
end Boltzmann.Combinatorics.FiniteUndirectedMultigraph.RankedForestCertificate
