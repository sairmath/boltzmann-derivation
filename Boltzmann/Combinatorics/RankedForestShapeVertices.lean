module

public import Boltzmann.Combinatorics.RankedForestPathDomain
public import Boltzmann.Combinatorics.RankedForestAddressIncidence

/-!
# Recovering original vertices from the complete root slot trees

Source application: Proposition 7.2, proof part 2. Equality of constructed
root slot trees gives equality of their exact finite path domains. Every
such path has one original vertex. This constructs the vertex equivalence,
proves its address readback, and reconstructs the literal forest edges.
No vertex/edge correspondence or reconstruction oracle is assumed.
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

private theorem exists_matching_address (roots : Vertex ≃ Vertex')
    (trees : ∀ root, second.slotTree secondSlots (roots root) = first.slotTree firstSlots root)
    (vertex : Vertex) :
    ∃ target, second.address secondSlots target =
      (roots (first.address firstSlots vertex).1, (first.address firstSlots vertex).2) := by
  have member : (first.address firstSlots vertex).2.reverse ∈
      second.pathDomain secondSlots (roots (first.address firstSlots vertex).1) := by
    rw [← second.slotTree_paths secondSlots, trees, first.slotTree_paths firstSlots]
    exact (first.mem_pathDomain firstSlots _ _).mpr ⟨vertex, rfl, rfl⟩
  obtain ⟨target, root, path⟩ := (second.mem_pathDomain secondSlots _ _).mp member
  exact ⟨target, Prod.ext root (List.reverse_injective path)⟩

private def matchingVertex (roots : Vertex ≃ Vertex')
    (trees : ∀ root, second.slotTree secondSlots (roots root) = first.slotTree firstSlots root)
    (vertex : Vertex) : Vertex' :=
  Classical.choose (exists_matching_address first second firstSlots secondSlots roots trees vertex)

private theorem matchingVertex_address (roots : Vertex ≃ Vertex')
    (trees : ∀ root, second.slotTree secondSlots (roots root) = first.slotTree firstSlots root)
    (vertex : Vertex) :
    second.address secondSlots (matchingVertex first second firstSlots secondSlots roots trees vertex) =
      (roots (first.address firstSlots vertex).1, (first.address firstSlots vertex).2) :=
  Classical.choose_spec (exists_matching_address first second firstSlots secondSlots roots trees vertex)

/-- Complete constructed slot trees recover a bijection of original
vertices. Surjectivity uses the exact path domain, including isolated roots. -/
def vertexEquivOfSlotTrees (roots : Vertex ≃ Vertex')
    (trees : ∀ root, second.slotTree secondSlots (roots root) = first.slotTree firstSlots root) :
    Vertex ≃ Vertex' :=
  Equiv.ofBijective (matchingVertex first second firstSlots secondSlots roots trees) (by
    constructor
    · intro vertex other same
      have addresses := congrArg (second.address secondSlots) same
      rw [matchingVertex_address, matchingVertex_address] at addresses
      apply first.address_injective firstSlots
      exact Prod.ext (roots.injective (congrArg Prod.fst addresses))
        (congrArg (fun pair : Vertex' × List (Fin k) => pair.2) addresses)
    · intro target
      have reversed : ∀ root,
          first.slotTree firstSlots (roots.symm root) = second.slotTree secondSlots root := by
        intro root
        simpa only [roots.apply_symm_apply] using (trees (roots.symm root)).symm
      obtain ⟨vertex, address⟩ :=
        exists_matching_address second first secondSlots firstSlots roots.symm reversed target
      refine ⟨vertex, second.address_injective secondSlots ?_⟩
      rw [matchingVertex_address, address]
      simp only [roots.apply_symm_apply, Prod.mk.eta])

/-- The recovered vertex has exactly the same child-slot path and the
corresponding root. This is a proved readback, not extra input. -/
theorem vertexEquivOfSlotTrees_address (roots : Vertex ≃ Vertex')
    (trees : ∀ root, second.slotTree secondSlots (roots root) = first.slotTree firstSlots root)
    (vertex : Vertex) :
    second.address secondSlots
        (first.vertexEquivOfSlotTrees second firstSlots secondSlots roots trees vertex) =
      (roots (first.address firstSlots vertex).1, (first.address firstSlots vertex).2) :=
  matchingVertex_address first second firstSlots secondSlots roots trees vertex

/-- The complete root slot trees recover the actual forest up to a
carrier-exact multigraph isomorphism, preserving every original edge. -/
def isoOfSlotTrees (roots : Vertex ≃ Vertex')
    (trees : ∀ root, second.slotTree secondSlots (roots root) = first.slotTree firstSlots root) :
    FiniteUndirectedMultigraphIso G G' :=
  first.isoOfAddressEquiv second firstSlots secondSlots
    (first.vertexEquivOfSlotTrees second firstSlots secondSlots roots trees) roots
    (first.vertexEquivOfSlotTrees_address second firstSlots secondSlots roots trees)

end
end Boltzmann.Combinatorics.FiniteUndirectedMultigraph.RankedForestCertificate
