module

public import Boltzmann.Combinatorics.RankedForestColoredDecoding

/-!
# Exact parent, child and child-slot readback for the recovered colored forest

Source application: Proposition 7.2, proof part 2. The already constructed
colored-code decoder preserves genuine-node coordinates, original directed
parents/children and the precise local child slot of every original edge.
These are proved readbacks of that decoder, needed to recover original
ports; they are not additional hypotheses on a selected isomorphism.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics.FiniteUndirectedMultigraph.RankedForestCertificate

open Classical
noncomputable section
variable {Vertex Edge Vertex' Edge' : Type*}
variable [Fintype Vertex] [Fintype Edge] [Fintype Vertex'] [Fintype Edge']
variable {G : FiniteUndirectedMultigraph Vertex Edge}
variable {G' : FiniteUndirectedMultigraph Vertex' Edge'}

/-- The recovered literal edge has the mapped original parent. -/
theorem isoOfParentEquiv_parent (first : G.RankedForestCertificate)
    (second : G'.RankedForestCertificate) (vertices : Vertex ≃ Vertex')
    (parents : ∀ parent child,
      (∃ edge : Edge, first.edgeParent edge = parent ∧ first.edgeChild edge = child) ↔
        ∃ edge : Edge', second.edgeParent edge = vertices parent ∧
          second.edgeChild edge = vertices child) (edge : Edge) :
    second.edgeParent ((first.isoOfParentEquiv second vertices parents).edgeEquiv edge) =
      vertices (first.edgeParent edge) :=
  (Classical.choose_spec
    ((parents (first.edgeParent edge) (first.edgeChild edge)).mp ⟨edge, rfl, rfl⟩)).1

/-- The recovered literal edge has the mapped original child. -/
theorem isoOfParentEquiv_child (first : G.RankedForestCertificate)
    (second : G'.RankedForestCertificate) (vertices : Vertex ≃ Vertex')
    (parents : ∀ parent child,
      (∃ edge : Edge, first.edgeParent edge = parent ∧ first.edgeChild edge = child) ↔
        ∃ edge : Edge', second.edgeParent edge = vertices parent ∧
          second.edgeChild edge = vertices child) (edge : Edge) :
    second.edgeChild ((first.isoOfParentEquiv second vertices parents).edgeEquiv edge) =
      vertices (first.edgeChild edge) :=
  (Classical.choose_spec
    ((parents (first.edgeParent edge) (first.edgeChild edge)).mp ⟨edge, rfl, rfl⟩)).2

variable (first : G.RankedForestCertificate) (second : G'.RankedForestCertificate) {k : ℕ}
variable (firstSlots : ∀ parent : Vertex, {edge : Edge // first.edgeParent edge = parent} ↪ Fin k)
variable (secondSlots : ∀ parent : Vertex', {edge : Edge' // second.edgeParent edge = parent} ↪ Fin k)
variable (Color : Type*) (firstDecoration : Vertex → Color) (secondDecoration : Vertex' → Color)
variable (same : first.sizedColoredSlotForest firstSlots Color firstDecoration =
  second.sizedColoredSlotForest secondSlots Color secondDecoration)

/-- The actual decoded vertex is the equality transport of its genuine node. -/
theorem coloredIsoOfCodeEq_node (vertex : Vertex) :
    second.shapeNodeEquiv secondSlots
        ((first.coloredIsoOfCodeEq firstSlots second secondSlots Color firstDecoration secondDecoration same).1.vertexEquiv vertex) =
      SlotForestShape.SizedColored.nodeEquivOfEq same (first.shapeNodeEquiv firstSlots vertex) :=
  (second.shapeNodeEquiv secondSlots).apply_symm_apply _

/-- The actual decoded vertex keeps the complete numeric root/path address. -/
theorem coloredIsoOfCodeEq_numericAddress (vertex : Vertex) :
    second.numericAddress secondSlots
        ((first.coloredIsoOfCodeEq firstSlots second secondSlots Color firstDecoration secondDecoration same).1.vertexEquiv vertex) =
      first.numericAddress firstSlots vertex := by
  rw [← second.shapeNodeEquiv_numericAddress secondSlots Color secondDecoration,
    first.coloredIsoOfCodeEq_node second firstSlots secondSlots Color firstDecoration secondDecoration same]
  erw [SlotForestShape.SizedColored.nodeEquivOfEq_address]
  rw [first.shapeNodeEquiv_numericAddress firstSlots Color firstDecoration]

/-- The colored-code decoder preserves the original directed parent. -/
theorem coloredIsoOfCodeEq_parent (edge : Edge) :
    second.edgeParent
        ((first.coloredIsoOfCodeEq firstSlots second secondSlots Color firstDecoration secondDecoration same).1.edgeEquiv edge) =
      (first.coloredIsoOfCodeEq firstSlots second secondSlots Color firstDecoration secondDecoration same).1.vertexEquiv
        (first.edgeParent edge) := by
  refine first.isoOfParentEquiv_parent second _ ?_ edge
  intro parent child
  rw [first.edge_iff_numericAddress_child firstSlots, second.edge_iff_numericAddress_child secondSlots]
  have addressMap (vertex : Vertex) : second.numericAddress secondSlots
      (((first.shapeNodeEquiv firstSlots).trans
        ((SlotForestShape.SizedColored.nodeEquivOfEq same).trans (second.shapeNodeEquiv secondSlots).symm)) vertex) =
      first.numericAddress firstSlots vertex :=
    first.coloredIsoOfCodeEq_numericAddress second firstSlots secondSlots Color firstDecoration secondDecoration same vertex
  rw [addressMap child, addressMap parent]

/-- The colored-code decoder preserves the original directed child. -/
theorem coloredIsoOfCodeEq_child (edge : Edge) :
    second.edgeChild
        ((first.coloredIsoOfCodeEq firstSlots second secondSlots Color firstDecoration secondDecoration same).1.edgeEquiv edge) =
      (first.coloredIsoOfCodeEq firstSlots second secondSlots Color firstDecoration secondDecoration same).1.vertexEquiv
        (first.edgeChild edge) := by
  refine first.isoOfParentEquiv_child second _ ?_ edge
  intro parent child
  rw [first.edge_iff_numericAddress_child firstSlots, second.edge_iff_numericAddress_child secondSlots]
  have addressMap (vertex : Vertex) : second.numericAddress secondSlots
      (((first.shapeNodeEquiv firstSlots).trans
        ((SlotForestShape.SizedColored.nodeEquivOfEq same).trans (second.shapeNodeEquiv secondSlots).symm)) vertex) =
      first.numericAddress firstSlots vertex :=
    first.coloredIsoOfCodeEq_numericAddress second firstSlots secondSlots Color firstDecoration secondDecoration same vertex
  rw [addressMap child, addressMap parent]

/-- A numeric address still records the exact original local child slot. -/
theorem numericAddress_child (edge : Edge) :
    (first.numericAddress firstSlots (first.edgeChild edge)).2 =
      firstSlots (first.edgeParent edge) ⟨edge, rfl⟩ ::
        (first.numericAddress firstSlots (first.edgeParent edge)).2 := by
  simp only [numericAddress, first.address_child firstSlots]

/-- The recovered edge uses exactly the original parent's local slot. -/
theorem coloredIsoOfCodeEq_childSlot (edge : Edge) :
    secondSlots
        (second.edgeParent
          ((first.coloredIsoOfCodeEq firstSlots second secondSlots Color firstDecoration secondDecoration same).1.edgeEquiv edge))
        ⟨(first.coloredIsoOfCodeEq firstSlots second secondSlots Color firstDecoration secondDecoration same).1.edgeEquiv edge, rfl⟩ =
      firstSlots (first.edgeParent edge) ⟨edge, rfl⟩ := by
  have childPath := congrArg Prod.snd
    (first.coloredIsoOfCodeEq_numericAddress second firstSlots secondSlots Color firstDecoration secondDecoration same
      (first.edgeChild edge))
  rw [← first.coloredIsoOfCodeEq_child second firstSlots secondSlots Color firstDecoration secondDecoration same,
    second.numericAddress_child secondSlots, first.numericAddress_child firstSlots] at childPath
  exact (List.cons.inj childPath).1

end
end Boltzmann.Combinatorics.FiniteUndirectedMultigraph.RankedForestCertificate
