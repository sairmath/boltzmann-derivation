module

public import Boltzmann.Combinatorics.RankedForestShapeCoordinates
public import Boltzmann.Combinatorics.RankedForestAddressIncidence

/-!
# Equal decorated forest codes recover a decoration-preserving actual isomorphism

Source application: Proposition 7.2, proof part 2. Package the size with
the actual decorated shape, so different original vertex and edge types
can be compared without a supplied carrier correspondence. Equal codes
transport their genuine nodes. The actual node equivalences then recover
both the original edge incidence and every original vertex decoration.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics

namespace SlotForestShape

/-- Include the original size in the finite decorated code for comparison
of different original carriers. Counting is still performed at fixed size. -/
abbrev SizedColored (Color : Type*) (k : ℕ) := (n : ℕ) × Colored Color k n

/-- The genuine nodes of this particular complete decorated shape. -/
abbrev SizedColored.Node {Color : Type*} {k : ℕ} (code : SizedColored Color k) := code.2.1.Node

/-- Numeric root position and reverse slot path, independent of raw labels. -/
def SizedColored.nodeAddress {Color : Type*} {k : ℕ} (code : SizedColored Color k)
    (node : code.Node) : ℕ × List (Fin k) := (node.1.val, node.2.1.reverse)

/-- Equal complete codes give the literal equality transport of genuine nodes. -/
def SizedColored.nodeEquivOfEq {Color : Type*} {k : ℕ} {first second : SizedColored Color k}
    (same : first = second) : first.Node ≃ second.Node := by
  cases same
  exact Equiv.refl _

/-- Node transport preserves both the root position and the complete path. -/
theorem SizedColored.nodeEquivOfEq_address {Color : Type*} {k : ℕ}
    {first second : SizedColored Color k} (same : first = second) (node : first.Node) :
    second.nodeAddress (nodeEquivOfEq same node) = first.nodeAddress node := by
  cases same
  rfl

/-- Node transport preserves the complete stored decoration. -/
theorem SizedColored.nodeEquivOfEq_color {Color : Type*} {k : ℕ}
    {first second : SizedColored Color k} (same : first = second) (node : first.Node) :
    second.2.2 (nodeEquivOfEq same node) = first.2.2 node := by
  cases same
  rfl

end SlotForestShape

namespace FiniteUndirectedMultigraph.RankedForestCertificate

open Classical
noncomputable section
variable {Vertex Edge : Type*} [Fintype Vertex] [Fintype Edge]
variable {G : FiniteUndirectedMultigraph Vertex Edge}
variable (certificate : G.RankedForestCertificate) {k : ℕ}
variable (slots : ∀ parent : Vertex, {edge : Edge // certificate.edgeParent edge = parent} ↪ Fin k)

/-- The actual complete decorated forest, with its actual original size. -/
def sizedColoredSlotForest (Color : Type*) (decoration : Vertex → Color) :
    SlotForestShape.SizedColored Color k :=
  ⟨Fintype.card Vertex, certificate.coloredSlotForest slots Color decoration⟩

/-- Actual addresses with root names replaced by their numeric root positions. -/
def numericAddress (vertex : Vertex) : ℕ × List (Fin k) :=
  ⟨(Fintype.equivFin Vertex (certificate.address slots vertex).1).val,
    (certificate.address slots vertex).2⟩

/-- The genuine-node coordinate reads exactly the original numeric address. -/
theorem shapeNodeEquiv_numericAddress (Color : Type*) (decoration : Vertex → Color) (vertex : Vertex) :
    (certificate.sizedColoredSlotForest slots Color decoration).nodeAddress
        (certificate.shapeNodeEquiv slots vertex) = certificate.numericAddress slots vertex := by
  change (_, (certificate.address slots vertex).2.reverse.reverse) = _
  rw [List.reverse_reverse]
  rfl

/-- Original edge incidence can be read entirely from numeric addresses. -/
theorem edge_iff_numericAddress_child (parent child : Vertex) :
    (∃ edge : Edge, certificate.edgeParent edge = parent ∧ certificate.edgeChild edge = child) ↔
      (certificate.numericAddress slots child).1 = (certificate.numericAddress slots parent).1 ∧
        ∃ slot, (certificate.numericAddress slots child).2 =
          slot :: (certificate.numericAddress slots parent).2 := by
  rw [certificate.edge_iff_address_child slots]
  simp only [numericAddress, Fin.val_inj, EmbeddingLike.apply_eq_iff_eq]

variable {Vertex' Edge' : Type*} [Fintype Vertex'] [Fintype Edge']
variable {G' : FiniteUndirectedMultigraph Vertex' Edge'}

/-- Equal actual decorated codes construct an isomorphism of the original
forest carriers preserving the complete decoration on every original vertex.
The conclusion is constructed from code equality, not supplied as input. -/
def coloredIsoOfCodeEq (second : G'.RankedForestCertificate)
    (secondSlots : ∀ parent : Vertex', {edge : Edge' // second.edgeParent edge = parent} ↪ Fin k)
    (Color : Type*) (firstDecoration : Vertex → Color) (secondDecoration : Vertex' → Color)
    (same : certificate.sizedColoredSlotForest slots Color firstDecoration =
      second.sizedColoredSlotForest secondSlots Color secondDecoration) :
    {iso : FiniteUndirectedMultigraphIso G G' //
      ∀ vertex, secondDecoration (iso.vertexEquiv vertex) = firstDecoration vertex} := by
  let nodeTransport := SlotForestShape.SizedColored.nodeEquivOfEq same
  let vertices := (certificate.shapeNodeEquiv slots).trans
    (nodeTransport.trans (second.shapeNodeEquiv secondSlots).symm)
  have nodeMap (vertex : Vertex) :
      second.shapeNodeEquiv secondSlots (vertices vertex) =
        nodeTransport (certificate.shapeNodeEquiv slots vertex) := by
    exact (second.shapeNodeEquiv secondSlots).apply_symm_apply _
  have addressMap (vertex : Vertex) :
      second.numericAddress secondSlots (vertices vertex) = certificate.numericAddress slots vertex := by
    rw [← second.shapeNodeEquiv_numericAddress secondSlots Color secondDecoration, nodeMap]
    erw [SlotForestShape.SizedColored.nodeEquivOfEq_address]
    rw [certificate.shapeNodeEquiv_numericAddress slots Color firstDecoration]
  let iso := certificate.isoOfParentEquiv second vertices (by
    intro parent child
    rw [certificate.edge_iff_numericAddress_child slots,
      second.edge_iff_numericAddress_child secondSlots, addressMap, addressMap])
  refine ⟨iso, ?_⟩
  intro vertex
  change secondDecoration (vertices vertex) = firstDecoration vertex
  calc
    secondDecoration (vertices vertex) =
        (second.sizedColoredSlotForest secondSlots Color secondDecoration).2.2
          (second.shapeNodeEquiv secondSlots (vertices vertex)) :=
      (second.coloredSlotForest_readback secondSlots Color secondDecoration (vertices vertex)).symm
    _ = (second.sizedColoredSlotForest secondSlots Color secondDecoration).2.2
        (nodeTransport (certificate.shapeNodeEquiv slots vertex)) := by rw [nodeMap]
    _ = (certificate.sizedColoredSlotForest slots Color firstDecoration).2.2
        (certificate.shapeNodeEquiv slots vertex) :=
      SlotForestShape.SizedColored.nodeEquivOfEq_color same _
    _ = firstDecoration vertex :=
      certificate.coloredSlotForest_readback slots Color firstDecoration vertex

end
end FiniteUndirectedMultigraph.RankedForestCertificate
end Boltzmann.Combinatorics
