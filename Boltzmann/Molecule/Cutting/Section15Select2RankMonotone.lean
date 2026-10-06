module

public import Boltzmann.Molecule.RecollisionMultigraph

/-!
# Section 15: monotonicity of the actual induced multigraph rank

Locked source: arXiv:2408.07818v3, Proposition 15.8 proof, printed page 183.
Contract each old induced bond component and keep each newly added atom as
a separate vertex. The contracted multigraph retains exactly the new bond
identities. Its elementary vertex/edge/component inequality proves the
needed rank monotonicity, without collapsing parallel bonds or replacing
the integer-valued Definition-3.13 recollision number.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
open Boltzmann.Combinatorics
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Monotonicity of the original Definition-3.13 rank under adding atoms
and all their induced bond identities, including loops and parallel bonds. -/
theorem section15RecollisionNumber_mono (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed)
    {S T : Finset M.Atom} (subset : S ⊆ T) :
    M.recollisionNumber orientation S ≤ M.recollisionNumber orientation T := by
  let Vertex := M.BondComponent S ⊕ M.AtomIn (T \ S)
  let vertexMap : M.AtomIn T → Vertex := fun a =>
    if ha : a.1 ∈ S then Sum.inl (M.atomBondComponent S ⟨a.1, ha⟩)
    else Sum.inr ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, ha⟩⟩
  have vertexMap_surjective : Function.Surjective vertexMap := by
    intro v
    rcases v with c | a
    · let source : M.AtomIn S := Quotient.out c
      refine ⟨⟨source.1, subset source.2⟩, ?_⟩
      simp only [vertexMap, dite_eq_left source.2]
      exact congrArg Sum.inl (Quotient.out_eq c)
    · refine ⟨⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩, ?_⟩
      simp only [vertexMap, dite_eq_right (Finset.mem_sdiff.mp a.2).2]
  let dropped := M.bondsWithin orientation T \ M.bondsWithin orientation S
  let graph : FiniteUndirectedMultigraph Vertex ↥dropped := {
    endpoints := fun edge =>
      Sym2.mk
        (vertexMap ⟨orientation.parentAtom edge.1,
          ((M.mem_bondsWithin orientation T edge.1).mp
            (Finset.mem_sdiff.mp edge.2).1).1⟩)
        (vertexMap ⟨orientation.childAtom edge.1,
          ((M.mem_bondsWithin orientation T edge.1).mp
            (Finset.mem_sdiff.mp edge.2).1).2⟩) }
  have mappedAdjacent : ∀ a b : M.AtomIn T, M.BondAdjacent a.1 b.1 →
      graph.SameComponent (vertexMap a) (vertexMap b) := by
    intro a b adjacent
    obtain ⟨edge, connects⟩ :=
      (M.bondAdjacent_iff_exists_bondIn_connects orientation T a b).mp adjacent
    by_cases old : edge.1 ∈ M.bondsWithin orientation S
    · have endpoints := (M.mem_bondsWithin orientation S edge.1).mp old
      have ha : a.1 ∈ S := by
        rcases connects with ⟨hp, _⟩ | ⟨_, hc⟩
        · exact hp ▸ endpoints.1
        · exact hc ▸ endpoints.2
      have hb : b.1 ∈ S := by
        rcases connects with ⟨_, hc⟩ | ⟨hp, _⟩
        · exact hc ▸ endpoints.2
        · exact hp ▸ endpoints.1
      have equal : vertexMap a = vertexMap b := by
        simp only [vertexMap, dite_eq_left ha, dite_eq_left hb]
        apply congrArg Sum.inl
        exact (M.bondComponentMk_eq_iff S ⟨a.1, ha⟩ ⟨b.1, hb⟩).mpr
          (Relation.EqvGen.rel _ _ adjacent)
      rw [equal]
      exact Relation.EqvGen.refl _
    · apply Relation.EqvGen.rel
      refine ⟨⟨edge.1, Finset.mem_sdiff.mpr ⟨edge.2, old⟩⟩, ?_⟩
      change Sym2.mk (vertexMap _) (vertexMap _) = Sym2.mk (vertexMap a) (vertexMap b)
      rcases connects with ⟨hp, hc⟩ | ⟨hp, hc⟩
      · congr 1 <;> apply congrArg vertexMap <;> exact Subtype.ext (by assumption)
      · have parent : (⟨orientation.parentAtom edge.1,
          ((M.mem_bondsWithin orientation T edge.1).mp edge.2).1⟩ : M.AtomIn T) = b :=
          Subtype.ext hp
        have child : (⟨orientation.childAtom edge.1,
          ((M.mem_bondsWithin orientation T edge.1).mp edge.2).2⟩ : M.AtomIn T) = a :=
          Subtype.ext hc
        rw [parent, child]
        exact Sym2.eq_swap
  have mappedSame : ∀ a b : M.AtomIn T, M.SameBondComponentWithin T a b →
      graph.SameComponent (vertexMap a) (vertexMap b) := by
    intro a b same
    induction same with
    | rel a b adjacent => exact mappedAdjacent a b adjacent
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  let componentMap : M.BondComponent T → graph.Component :=
    Quotient.map vertexMap mappedSame
  have componentMap_surjective : Function.Surjective componentMap := by
    intro c
    obtain ⟨a, ha⟩ := vertexMap_surjective (Quotient.out c)
    refine ⟨M.atomBondComponent T a, ?_⟩
    change graph.componentOf (vertexMap a) = c
    rw [ha]
    exact Quotient.out_eq c
  have components := Fintype.card_le_of_surjective componentMap componentMap_surjective
  have contracted := graph.card_vertex_le_card_edge_add_card_component
  have total : Fintype.card (M.BondComponent S) + (T \ S).card ≤
      dropped.card + Fintype.card (M.BondComponent T) := by
    have bound := contracted.trans (Nat.add_le_add_left components _)
    simpa only [Vertex, Fintype.card_sum, Fintype.card_coe] using bound
  have bondSubset : M.bondsWithin orientation S ⊆ M.bondsWithin orientation T := by
    intro edge hedge
    have endpoints := (M.mem_bondsWithin orientation S edge).mp hedge
    exact (M.mem_bondsWithin orientation T edge).mpr
      ⟨subset endpoints.1, subset endpoints.2⟩
  have atoms := Finset.card_sdiff_add_card_eq_card subset
  have bonds := Finset.card_sdiff_add_card_eq_card bondSubset
  have totalInt : (M.bondComponentNumber S : ℤ) + ((T \ S).card : ℤ) ≤
      (dropped.card : ℤ) + (M.bondComponentNumber T : ℤ) := by
    exact_mod_cast total
  have atomsInt : ((T \ S).card : ℤ) + (S.card : ℤ) = T.card := by
    exact_mod_cast atoms
  have bondsInt : (dropped.card : ℤ) +
      ((M.bondsWithin orientation S).card : ℤ) =
      (M.bondsWithin orientation T).card := by
    exact_mod_cast bonds
  unfold recollisionNumber bondNumberWithin
  omega

end
end Boltzmann.Molecule.RawIncidence
