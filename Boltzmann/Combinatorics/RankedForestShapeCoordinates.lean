module

public import Boltzmann.Combinatorics.RankedForestPathDomain
public import Boltzmann.Combinatorics.SlotForestShapeCounting

/-!
# Original vertices are exactly the genuine nodes of the counted shape

Source application: Proposition 7.2, proof part 2. The actual finite
root/path construction gives a bijection to the counted slot shape's
genuine-node carrier. This lets arbitrary original vertex decorations be
recorded without adding any vertex-label factorial or losing a vertex.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics.FiniteUndirectedMultigraph.RankedForestCertificate

open Classical
noncomputable section
variable {Vertex Edge : Type*} [Fintype Vertex] [Fintype Edge]
variable {G : FiniteUndirectedMultigraph Vertex Edge}
variable (certificate : G.RankedForestCertificate) {k : ℕ}
variable (slots : ∀ parent : Vertex, {edge : Edge // certificate.edgeParent edge = parent} ↪ Fin k)

/-- The actual root trees inhabit the complete counted slot shape carrier. -/
def slotForestShape : SlotForestShape k (Fintype.card Vertex) :=
  ⟨fun index => certificate.slotTree slots ((Fintype.equivFin Vertex).symm index), by
    rw [(Fintype.equivFin Vertex).symm.sum_comp
      (fun root => (certificate.slotTree slots root).numNodes)]
    exact certificate.sum_slotTree_numNodes slots⟩

/-- The actual root index and forward path of one original vertex. -/
def shapeNode (vertex : Vertex) : (certificate.slotForestShape slots).Node :=
  ⟨Fintype.equivFin Vertex (certificate.address slots vertex).1,
    ⟨(certificate.address slots vertex).2.reverse, by
      change (certificate.address slots vertex).2.reverse ∈
        (certificate.slotTree slots ((Fintype.equivFin Vertex).symm
          (Fintype.equivFin Vertex (certificate.address slots vertex).1))).paths
      rw [Equiv.symm_apply_apply, certificate.slotTree_paths slots]
      exact (certificate.mem_pathDomain slots _ _).mpr ⟨vertex, rfl, rfl⟩⟩⟩

/-- Distinct original vertices occupy distinct genuine shape nodes. -/
theorem shapeNode_injective : Function.Injective (certificate.shapeNode slots) := by
  intro first second same
  apply certificate.address_injective slots
  have roots := congrArg (fun node : (certificate.slotForestShape slots).Node =>
    (Fintype.equivFin Vertex).symm node.1) same
  have paths := congrArg (fun node : (certificate.slotForestShape slots).Node => node.2.1.reverse) same
  apply Prod.ext
  · simpa only [shapeNode, Equiv.symm_apply_apply] using roots
  · simpa only [shapeNode, List.reverse_reverse] using paths

/-- Every genuine shape node comes from an original vertex, by exact
finite-domain recovery. There are no spurious or omitted vertex records. -/
theorem shapeNode_surjective : Function.Surjective (certificate.shapeNode slots) := by
  rintro ⟨index, path⟩
  have member : path.1 ∈ certificate.pathDomain slots ((Fintype.equivFin Vertex).symm index) := by
    rw [← certificate.slotTree_paths slots]
    exact path.2
  obtain ⟨vertex, root, samePath⟩ := (certificate.mem_pathDomain slots _ _).mp member
  have rootIndex : Fintype.equivFin Vertex (certificate.address slots vertex).1 = index := by
    rw [root, Equiv.apply_symm_apply]
  refine ⟨vertex, ?_⟩
  apply Sigma.ext rootIndex
  apply (Subtype.heq_iff_coe_eq ?_).mpr samePath
  intro remaining
  simp only [shapeNode, rootIndex]

/-- An exact equivalence from the original vertex carrier to the counted
shape's genuine nodes, constructed before any decoration is encoded. -/
def shapeNodeEquiv : Vertex ≃ (certificate.slotForestShape slots).Node :=
  Equiv.ofBijective (certificate.shapeNode slots)
    ⟨certificate.shapeNode_injective slots, certificate.shapeNode_surjective slots⟩

/-- Every original vertex decoration is stored at its recovered shape node. -/
def coloredSlotForest (Color : Type*) (decoration : Vertex → Color) :
    SlotForestShape.Colored Color k (Fintype.card Vertex) :=
  ⟨certificate.slotForestShape slots,
    fun node => decoration ((certificate.shapeNodeEquiv slots).symm node)⟩

/-- Reading the encoded decoration at an actual vertex recovers exactly
its original value, for arbitrary finite or infinite decoration types. -/
theorem coloredSlotForest_readback (Color : Type*) (decoration : Vertex → Color) (vertex : Vertex) :
    (certificate.coloredSlotForest slots Color decoration).2
      (certificate.shapeNodeEquiv slots vertex) = decoration vertex := by
  exact congrArg decoration ((certificate.shapeNodeEquiv slots).symm_apply_apply vertex)

end
end Boltzmann.Combinatorics.FiniteUndirectedMultigraph.RankedForestCertificate
