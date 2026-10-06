module

public import Boltzmann.Combinatorics.RankedForestAddresses
public import Boltzmann.Combinatorics.FiniteMultigraphIso

/-!
# Recovering literal forest edges from the constructed addresses

Source application: Proposition 7.2, proof part 2. A parent/child pair is
an actual edge precisely when its addresses differ by one child slot.
Thus a bijection preserving these constructed addresses recovers an
equivalence on the original edge identities and their endpoints. This
module is used by the actual plane-shape decoder, not as an assumed
graph-code injectivity result.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics.FiniteUndirectedMultigraph.RankedForestCertificate

open Classical
noncomputable section
variable {Vertex Edge : Type*} [Fintype Vertex] [Fintype Edge]
variable {G : FiniteUndirectedMultigraph Vertex Edge}

/-- One extension of an actual address recovers one actual forest edge. -/
theorem edge_iff_address_child (certificate : G.RankedForestCertificate) {k : ℕ}
    (slots : ∀ parent : Vertex, {edge : Edge // certificate.edgeParent edge = parent} ↪ Fin k)
    (parent child : Vertex) :
    (∃ edge : Edge, certificate.edgeParent edge = parent ∧ certificate.edgeChild edge = child) ↔
      (certificate.address slots child).1 = (certificate.address slots parent).1 ∧
        ∃ slot, (certificate.address slots child).2 = slot :: (certificate.address slots parent).2 := by
  constructor
  · rintro ⟨edge, rfl, rfl⟩
    rw [certificate.address_child slots]
    exact ⟨rfl, _, rfl⟩
  · rintro ⟨roots, slot, path⟩
    by_cases incoming : ∃ edge : Edge, certificate.edgeChild edge = child
    · obtain ⟨edge, rfl⟩ := incoming
      rw [certificate.address_child slots] at roots path
      refine ⟨edge, ?_, rfl⟩
      apply certificate.address_injective slots
      exact Prod.ext roots (List.cons.inj path).2
    · rw [certificate.address_root slots child incoming] at path
      cases path

variable {Vertex' Edge' : Type*} [Fintype Vertex'] [Fintype Edge']
variable {G' : FiniteUndirectedMultigraph Vertex' Edge'}

/-- A vertex equivalence preserving the actual parent relation determines
an equivalence of literal edges, since each actual child has one incoming
edge. This is a reconstruction constructor; its premise is produced from
the finite shape in the plane-shape application. -/
def isoOfParentEquiv (first : G.RankedForestCertificate)
    (second : G'.RankedForestCertificate) (vertices : Vertex ≃ Vertex')
    (parents : ∀ parent child,
      (∃ edge : Edge, first.edgeParent edge = parent ∧ first.edgeChild edge = child) ↔
        ∃ edge : Edge', second.edgeParent edge = vertices parent ∧
          second.edgeChild edge = vertices child) :
    FiniteUndirectedMultigraphIso G G' := by
  let selected (edge : Edge) : Edge' :=
    Classical.choose ((parents (first.edgeParent edge) (first.edgeChild edge)).mp ⟨edge, rfl, rfl⟩)
  have selected_parent (edge : Edge) :
      second.edgeParent (selected edge) = vertices (first.edgeParent edge) :=
    (Classical.choose_spec
      ((parents (first.edgeParent edge) (first.edgeChild edge)).mp ⟨edge, rfl, rfl⟩)).1
  have selected_child (edge : Edge) :
      second.edgeChild (selected edge) = vertices (first.edgeChild edge) :=
    (Classical.choose_spec
      ((parents (first.edgeParent edge) (first.edgeChild edge)).mp ⟨edge, rfl, rfl⟩)).2
  have injective : Function.Injective selected := by
    intro edge other same
    apply first.edgeChild_injective
    apply vertices.injective
    rw [← selected_child edge, ← selected_child other, same]
  have surjective : Function.Surjective selected := by
    intro target
    have existsSource : ∃ edge : Edge,
        first.edgeParent edge = vertices.symm (second.edgeParent target) ∧
          first.edgeChild edge = vertices.symm (second.edgeChild target) := by
      apply (parents _ _).mpr
      exact ⟨target, (vertices.apply_symm_apply _).symm, (vertices.apply_symm_apply _).symm⟩
    obtain ⟨edge, _, child⟩ := existsSource
    refine ⟨edge, second.edgeChild_injective ?_⟩
    rw [selected_child, child, vertices.apply_symm_apply]
  refine ⟨vertices, Equiv.ofBijective selected ⟨injective, surjective⟩, ?_⟩
  intro edge
  change G'.endpoints (selected edge) = Sym2.map vertices (G.endpoints edge)
  rw [second.connects, first.connects, selected_parent, selected_child]
  rfl

/-- Preserving roots and slot paths preserves and reflects every actual
parent relation, so it reconstructs the full literal forest multigraph. -/
def isoOfAddressEquiv (first : G.RankedForestCertificate)
    (second : G'.RankedForestCertificate) {k : ℕ}
    (firstSlots : ∀ parent : Vertex, {edge : Edge // first.edgeParent edge = parent} ↪ Fin k)
    (secondSlots : ∀ parent : Vertex', {edge : Edge' // second.edgeParent edge = parent} ↪ Fin k)
    (vertices roots : Vertex ≃ Vertex')
    (addresses : ∀ vertex,
      second.address secondSlots (vertices vertex) =
        (roots (first.address firstSlots vertex).1, (first.address firstSlots vertex).2)) :
    FiniteUndirectedMultigraphIso G G' :=
  first.isoOfParentEquiv second vertices (by
    intro parent child
    rw [first.edge_iff_address_child firstSlots, second.edge_iff_address_child secondSlots,
      addresses parent, addresses child]
    simp only [EmbeddingLike.apply_eq_iff_eq])

end
end Boltzmann.Combinatorics.FiniteUndirectedMultigraph.RankedForestCertificate
