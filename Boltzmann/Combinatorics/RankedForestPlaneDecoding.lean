module

public import Boltzmann.Combinatorics.RankedForestPlaneEncoding
public import Boltzmann.Combinatorics.RankedForestShapeVertices

/-!
# Equal counted plane shapes reconstruct the original ranked forests

Source application: Proposition 7.2, proof part 2. Parse the complete plane
forest into its ordered slot trees. Equality supplies the root-index
correspondence even when the two original vertex and edge carriers differ.
The proved exact path domains then recover all original vertices and edges.
No graph isomorphism, matching address map or decoding law is assumed.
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
variable (first : G.RankedForestCertificate) (second : G'.RankedForestCertificate) {k : ℕ}
variable (firstSlots : ∀ parent : Vertex, {edge : Edge // first.edgeParent edge = parent} ↪ Fin k)
variable (secondSlots : ∀ parent : Vertex', {edge : Edge' // second.edgeParent edge = parent} ↪ Fin k)

/-- Parsing equal plane shapes supplies the exact correspondence of root
positions and their constructed slot trees on different original carriers. -/
theorem exists_rootEquiv_of_planeForest_eq (positive : 0 < k)
    (same : first.planeForest firstSlots = second.planeForest secondSlots) :
    ∃ roots : Vertex ≃ Vertex',
      ∀ root, second.slotTree secondSlots (roots root) = first.slotTree firstSlots root := by
  have lists := PlaneForest.ofTrees_injective same
  have tuples := List.ofFn_inj'.mp lists
  obtain ⟨card, functions⟩ := Fin.sigma_eq_iff_eq_comp_cast.mp tuples
  let roots := (Fintype.equivFin Vertex).trans
    ((finCongr card).trans (Fintype.equivFin Vertex').symm)
  refine ⟨roots, ?_⟩
  intro root
  apply SlotTree.toPlaneTree_injective positive
  have atRoot := congrFun functions (Fintype.equivFin Vertex root)
  change (second.slotTree secondSlots
    ((Fintype.equivFin Vertex').symm (Fin.cast card (Fintype.equivFin Vertex root)))).toPlaneTree =
      (first.slotTree firstSlots root).toPlaneTree
  simpa only [Function.comp_apply, Equiv.symm_apply_apply] using atRoot.symm

/-- Equal finite plane shapes construct an actual vertex-and-edge
isomorphism of the original forest multigraphs, including empty carriers. -/
def isoOfPlaneForestEq (positive : 0 < k)
    (same : first.planeForest firstSlots = second.planeForest secondSlots) :
    FiniteUndirectedMultigraphIso G G' :=
  first.isoOfSlotTrees second firstSlots secondSlots
    (Classical.choose (first.exists_rootEquiv_of_planeForest_eq second firstSlots secondSlots positive same))
    (Classical.choose_spec
      (first.exists_rootEquiv_of_planeForest_eq second firstSlots secondSlots positive same))

end
end Boltzmann.Combinatorics.FiniteUndirectedMultigraph.RankedForestCertificate
