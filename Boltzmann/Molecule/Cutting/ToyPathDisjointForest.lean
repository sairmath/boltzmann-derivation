module

public import Boltzmann.Molecule.Cutting.ToyBasic
public import Boltzmann.Molecule.DisjointUnion
public import Boltzmann.Molecule.RecollisionMultigraph
public import Boltzmann.Combinatorics.FiniteMultigraphForestEmbedding

/-!
# Adding a component without bonds preserves the original bond forest

The native disjoint union inserts no bond between its two summands. When
the right summand has no bonds, every union bond is the image of a unique
original left bond. Original atom inclusion and this actual edge bijection
commute with both oriented endpoints. The existing multigraph forest
embedding theorem therefore applies, including all newly isolated atoms.
No atom, edge, component, or forest predicate is redefined here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Boltzmann.Combinatorics

noncomputable section

/-- A bond-free right summand adds only isolated vertices to the actual
whole-atom bond multigraph. The left forest is transported on original
edge identities, with its orientation unchanged under inclusion. -/
theorem toy_disjointUnion_bond_forest_of_no_right_bonds
    (left right : RawIncidence)
    (hleft : left.BondOrientationWellFormed)
    (hright : right.BondOrientationWellFormed)
    (hno : ∀ _ : right.BondEdge, False)
    (hforest : (left.inducedBondMultigraph hleft Finset.univ).IsForest) :
    ((disjointUnion left right).inducedBondMultigraph
      (disjointUnion_bondOrientationWellFormed left right hleft hright)
      Finset.univ).IsForest := by
  classical
  let union := disjointUnion left right
  let orientation := disjointUnion_bondOrientationWellFormed left right hleft hright
  let vertices : left.AtomIn Finset.univ ↪ union.AtomIn Finset.univ :=
    ⟨fun atom => ⟨inlAtom left right atom.1, Finset.mem_univ _⟩,
      fun _ _ heq => Subtype.ext
        ((inlAtom left right).injective (congrArg Subtype.val heq))⟩
  let toEdge : left.BondIn hleft Finset.univ → union.BondIn orientation Finset.univ :=
    fun edge => ⟨⟨inlEdge left right edge.1.1, by
      change (disjointUnion left right).edgeForm (inlEdge left right edge.1.1) = .bond
      rw [disjointUnion_edgeForm_inl]
      exact edge.1.2⟩, by
        rw [union.mem_bondsWithin]
        exact ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
  have hinjective : Function.Injective toEdge := by
    intro first second heq
    apply Subtype.ext
    apply Subtype.ext
    exact (inlEdge left right).injective
      (congrArg (fun edge : union.BondIn orientation Finset.univ => edge.1.1) heq)
  have hsurjective : Function.Surjective toEdge := by
    rintro ⟨⟨edge, hbond⟩, hmem⟩
    obtain ⟨source, rfl⟩ := (disjointUnionEdgeEquiv left right).surjective edge
    cases source with
    | inl edge =>
        have hsource : left.edgeForm edge = .bond := by
          change (disjointUnion left right).edgeForm (inlEdge left right edge) = .bond at hbond
          rw [disjointUnion_edgeForm_inl] at hbond
          exact hbond
        refine ⟨⟨⟨edge, hsource⟩, ?_⟩, rfl⟩
        rw [left.mem_bondsWithin]
        exact ⟨Finset.mem_univ _, Finset.mem_univ _⟩
    | inr edge =>
        have hsource : right.edgeForm edge = .bond := by
          change (disjointUnion left right).edgeForm (inrEdge left right edge) = .bond at hbond
          rw [disjointUnion_edgeForm_inr] at hbond
          exact hbond
        exact False.elim (hno ⟨edge, hsource⟩)
  let edgeEquiv := Equiv.ofBijective toEdge ⟨hinjective, hsurjective⟩
  apply FiniteUndirectedMultigraph.isForest_of_vertexEmbedding_edgeEquiv
    (left.inducedBondMultigraph hleft Finset.univ)
    (union.inducedBondMultigraph orientation Finset.univ) vertices edgeEquiv
  · intro edge
    have hvia := disjointUnion_parentVia_inl left right (hleft.parentVia_endpoints edge.1)
    have hp : orientation.parentAtom (toEdge edge).1 =
        inlAtom left right (hleft.parentAtom edge.1) :=
      (orientation.eq_parentAtom_of_parentVia hvia).symm
    have hc : orientation.childAtom (toEdge edge).1 =
        inlAtom left right (hleft.childAtom edge.1) :=
      (orientation.eq_childAtom_of_parentVia hvia).symm
    change Sym2.mk _ _ = Sym2.map vertices (Sym2.mk _ _)
    rw [Sym2.map_mk]
    exact congrArg₂ Sym2.mk (Subtype.ext hp) (Subtype.ext hc)
  · exact hforest

end

end Boltzmann.Molecule.RawIncidence
