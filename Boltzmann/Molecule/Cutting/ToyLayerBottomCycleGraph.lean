module

public import Boltzmann.Molecule.Cutting.ToyLayerConnections

/-!
# Actual-edge cycle closure for the bottom crossing argument

An edge whose endpoints remain connected after deleting that very edge lies
in a component of positive circuit rank. Both deletion and component
restriction retain literal edge identities, including parallel bonds.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics.FiniteUndirectedMultigraph

noncomputable section

attribute [local instance] Classical.propDecidable

variable {Vertex Edge : Type*} [Fintype Vertex] [Fintype Edge] [DecidableEq Edge]

/-- Deleting an edge with an alternative endpoint path preserves each actual
component. The quotient map is induced by the identity on vertices. -/
theorem toy_circuitRank_pos_of_erase_connected
    (G : FiniteUndirectedMultigraph Vertex Edge) (edge : Edge)
    (first second : Vertex) (hconnects : G.Connects edge first second)
    (hpath : (G.edgeSubgraph (Finset.univ.erase edge)).SameComponent first second) :
    0 < G.circuitRank := by
  let H := G.edgeSubgraph (Finset.univ.erase edge)
  have hmap {a b : Vertex} (hab : G.SameComponent a b) : H.SameComponent a b := by
    induction hab with
    | rel a b hab =>
        obtain ⟨other, hother⟩ := hab
        by_cases heq : other = edge
        · subst other
          have hpairs : Sym2.mk a b = Sym2.mk first second := hother.symm.trans hconnects
          rcases Sym2.eq_iff.mp hpairs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hpath
          · exact Relation.EqvGen.symm _ _ hpath
        · exact Relation.EqvGen.rel _ _ ⟨⟨other, by simp [heq]⟩, hother⟩
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  let equivalence : G.Component ≃ H.Component := {
    toFun := Quotient.map id fun _ _ h => hmap h
    invFun := Quotient.map id fun _ _ h => G.sameComponent_of_edgeSubgraph _ h
    left_inv := by intro c; refine Quotient.inductionOn c ?_; intro _; rfl
    right_inv := by intro c; refine Quotient.inductionOn c ?_; intro _; rfl }
  have hcomponents := Fintype.card_congr equivalence
  have hecount : Fintype.card {e : Edge // e ∈ Finset.univ.erase edge} + 1 =
      Fintype.card Edge := by
    rw [Fintype.card_coe, Finset.card_erase_add_one (Finset.mem_univ edge)]
    exact Finset.card_univ
  have hnonnegative := H.circuitRank_nonneg
  unfold circuitRank at hnonnegative ⊢
  have hecountInt : (Fintype.card {e : Edge // e ∈ Finset.univ.erase edge} : ℤ) + 1 =
      (Fintype.card Edge : ℤ) := by exact_mod_cast hecount
  rw [hcomponents]
  rw [← hecountInt]
  simp only [Fintype.card_coe] at hnonnegative hecountInt ⊢
  omega

/-- The cycle is in the component containing the deleted edge, rather than
an unrelated component elsewhere in the ambient graph. -/
theorem toy_component_circuitRank_pos_of_erase_connected
    (G : FiniteUndirectedMultigraph Vertex Edge) (edge : Edge)
    (first second : Vertex) (hconnects : G.Connects edge first second)
    (hpath : (G.edgeSubgraph (Finset.univ.erase edge)).SameComponent first second) :
    0 < (G.componentSubgraph (G.componentOf first)).circuitRank := by
  let c := G.componentOf first
  have hsecond : G.componentOf second = c :=
    ((G.componentOf_eq_iff _ _).mpr (Relation.EqvGen.rel _ _ ⟨edge, hconnects⟩)).symm
  have hedge : G.EdgeInComponent c edge := by
    intro vertex hvertex
    rw [hconnects, Sym2.mem_iff] at hvertex
    rcases hvertex with rfl | rfl
    · rfl
    · exact hsecond
  let selected : G.ComponentEdge c := ⟨edge, hedge⟩
  let H := G.componentSubgraph c
  have hconnectsH : H.Connects selected ⟨first, rfl⟩ ⟨second, hsecond⟩ := by
    change Sym2.map (G.toComponentVertex c) (G.endpoints edge) = _
    rw [hconnects, Sym2.map_mk, G.toComponentVertex_of_mem rfl,
      G.toComponentVertex_of_mem hsecond]
  have hlift {a b : Vertex}
      (hab : (G.edgeSubgraph (Finset.univ.erase edge)).SameComponent a b) :
      ∀ (ha : G.componentOf a = c) (hb : G.componentOf b = c),
      (H.edgeSubgraph (Finset.univ.erase selected)).SameComponent ⟨a, ha⟩ ⟨b, hb⟩ := by
    induction hab with
    | rel a b hab =>
        intro ha hb
        obtain ⟨other, hother⟩ := hab
        have hotherPair : G.endpoints other.1 = Sym2.mk a b := hother
        have hotherComp : G.EdgeInComponent c other.1 := by
          intro vertex hvertex
          rw [hotherPair, Sym2.mem_iff] at hvertex
          rcases hvertex with rfl | rfl
          · exact ha
          · exact hb
        let otherH : G.ComponentEdge c := ⟨other.1, hotherComp⟩
        have hne : otherH ≠ selected := by
          intro heq
          exact (Finset.mem_erase.mp other.2).1 (congrArg Subtype.val heq)
        refine Relation.EqvGen.rel _ _ ⟨⟨otherH, by simp [hne]⟩, ?_⟩
        change Sym2.map (G.toComponentVertex c) (G.endpoints other.1) = _
        rw [hotherPair, Sym2.map_mk, G.toComponentVertex_of_mem ha,
          G.toComponentVertex_of_mem hb]
    | refl a => intro _ _; exact Relation.EqvGen.refl _
    | symm a b _ ih => intro ha hb; exact Relation.EqvGen.symm _ _ (ih hb ha)
    | trans a b d hab _ ih₁ ih₂ =>
        intro ha hd
        have hb : G.componentOf b = c :=
          ((G.componentOf_eq_iff _ _).mpr (G.sameComponent_of_edgeSubgraph _ hab)).symm.trans ha
        exact Relation.EqvGen.trans _ _ _ (ih₁ ha hb) (ih₂ hb hd)
  exact H.toy_circuitRank_pos_of_erase_connected selected _ _ hconnectsH
    (hlift hpath rfl hsecond)

end
end Boltzmann.Combinatorics.FiniteUndirectedMultigraph
