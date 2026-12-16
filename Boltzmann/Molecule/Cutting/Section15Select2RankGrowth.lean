module

public import Boltzmann.Molecule.Cutting.Section15Select2Connected
public import Boltzmann.Molecule.Cutting.Section15Select2RankEmbedding

/-!
# Section 15: a fresh same-component excursion gains a genuine cycle

Locked source: arXiv:2408.07818v3, Proposition 15.8 proof, page 183.
The comparison graph retains every old induced bond plus every actual
edge of the fresh path. Edge injectivity is proved, including for closed
paths. Its component projection and literal cardinalities force rank gain;
the ambient induced multigraph may have further edges, which cannot reduce
rank by the edge-identity-preserving embedding theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
open Boltzmann.Combinatorics
noncomputable section
attribute [local instance] Classical.propDecidable

namespace Section15BondPath
variable {M : RawIncidence} {orientation : M.BondOrientationWellFormed}
  {A : Finset M.Atom}

/-- Every intermediate position names a distinct original atom. -/
theorem interior_card (p : M.Section15BondPath orientation A) :
    p.interior.card = p.length - 1 := by
  have positions : (Finset.univ.filter fun i : Fin (p.length + 1) =>
      0 < i.val ∧ i.val < p.length) = Finset.Ioo 0 (Fin.last p.length) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioo]
    rfl
  unfold interior
  rw [Finset.card_image_iff.mpr]
  · rw [positions, Fin.card_Ioo]
    simp
  · intro i hi j hj equal
    have hi := (Finset.mem_filter.mp hi).2
    have hj := (Finset.mem_filter.mp hj).2
    rcases p.noRepeatedInterior i j equal with h | h | h
    · exact h
    · omega
    · omega

/-- A nontrivial excursion has at least two edges. -/
theorem two_le_length_of_interior_nonempty (p : M.Section15BondPath orientation A)
    (fresh : p.interior.Nonempty) : 2 ≤ p.length := by
  have positive := Finset.card_pos.mpr fresh
  rw [p.interior_card] at positive
  omega

/-- A fresh-interior path of at least two edges has no old induced bond:
each path edge has an intermediate endpoint outside the old support. -/
theorem bond_not_old (p : M.Section15BondPath orientation A)
    (S : Finset M.Atom) (length : 2 ≤ p.length)
    (clean : Disjoint p.interior S) (i : Fin p.length) :
    p.bond i ∉ M.bondsWithin orientation S := by
  intro old
  have ends := (M.mem_bondsWithin orientation S (p.bond i)).mp old
  have vertices : p.vertex i.castSucc ∈ S ∧ p.vertex i.succ ∈ S := by
    rcases p.incident i with ⟨hp, hc⟩ | ⟨hp, hc⟩
    · exact ⟨hp ▸ ends.1, hc ▸ ends.2⟩
    · exact ⟨hc ▸ ends.2, hp ▸ ends.1⟩
  by_cases initial : i.val = 0
  · have internal : p.vertex i.succ ∈ p.interior :=
      Finset.mem_image.mpr ⟨i.succ,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [Fin.val_succ]; omega⟩, rfl⟩
    exact Finset.disjoint_left.mp clean internal vertices.2
  · have internal : p.vertex i.castSucc ∈ p.interior :=
      Finset.mem_image.mpr ⟨i.castSucc,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [Fin.val_castSucc]; omega⟩, rfl⟩
    exact Finset.disjoint_left.mp clean internal vertices.1

/-- One actual fresh excursion between already connected endpoints gains
at least one in the original integer-valued induced recollision number. -/
theorem recollisionNumber_add_one_le (p : M.Section15BondPath orientation A)
    (S : Finset M.Atom) (first : p.first ∈ S) (last : p.last ∈ S)
    (same : M.SameBondComponentWithin S ⟨p.first, first⟩ ⟨p.last, last⟩)
    (fresh : p.interior.Nonempty) (clean : Disjoint p.interior S) :
    M.recollisionNumber orientation S + 1 ≤
      M.recollisionNumber orientation (S ∪ p.interior) := by
  let T := S ∪ p.interior
  have subset : S ⊆ T := Finset.subset_union_left
  have inside : ∀ i, p.vertex i ∈ T := by
    simpa only [Finset.union_self] using p.vertices_in_union first last
  have length := p.two_le_length_of_interior_nonempty fresh
  let graph : FiniteUndirectedMultigraph (M.AtomIn T)
      (M.BondIn orientation S ⊕ Fin p.length) := {
    endpoints := fun edge => match edge with
      | Sum.inl e => Sym2.mk
          ⟨orientation.parentAtom e.1, subset ((M.mem_bondsWithin orientation S e.1).mp e.2).1⟩
          ⟨orientation.childAtom e.1, subset ((M.mem_bondsWithin orientation S e.1).mp e.2).2⟩
      | Sum.inr i => Sym2.mk ⟨p.vertex i.castSucc, inside _⟩ ⟨p.vertex i.succ, inside _⟩ }
  let root := M.atomBondComponent S ⟨p.first, first⟩
  let project : M.AtomIn T → M.BondComponent S := fun v =>
    if hv : v.1 ∈ S then M.atomBondComponent S ⟨v.1, hv⟩ else root
  have project_old (v : M.AtomIn S) : project ⟨v.1, subset v.2⟩ =
      M.atomBondComponent S v := by simp only [project, dite_eq_left v.2]
  have project_path : ∀ i, project ⟨p.vertex i, inside i⟩ = root := by
    intro i
    by_cases initial : i.val = 0
    · have eq : i = 0 := Fin.ext initial
      subst i
      exact project_old ⟨p.first, first⟩
    · by_cases terminal : i.val = p.length
      · have eq : i = Fin.last p.length := Fin.ext terminal
        subst i
        have equal : M.atomBondComponent S ⟨p.last, last⟩ = root :=
          ((M.bondComponentMk_eq_iff S _ _).mpr same).symm
        exact (project_old ⟨p.last, last⟩).trans equal
      · have internal : p.vertex i ∈ p.interior :=
          Finset.mem_image.mpr ⟨i,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩
        have notOld : p.vertex i ∉ S := fun old => Finset.disjoint_left.mp clean internal old
        simp only [project, dite_eq_right notOld]
  have mappedAdjacent : ∀ x y : M.AtomIn T, graph.Adjacent x y → project x = project y := by
    rintro x y ⟨e, he⟩
    cases e with
    | inl e =>
        let u : M.AtomIn S := ⟨orientation.parentAtom e.1,
          ((M.mem_bondsWithin orientation S e.1).mp e.2).1⟩
        let v : M.AtomIn S := ⟨orientation.childAtom e.1,
          ((M.mem_bondsWithin orientation S e.1).mp e.2).2⟩
        have equal : project ⟨u.1, subset u.2⟩ = project ⟨v.1, subset v.2⟩ := by
          rw [project_old, project_old]
          exact (M.bondComponentMk_eq_iff S u v).mpr
            (Relation.EqvGen.rel _ _ (Or.inl
              ⟨e.1.1, orientation.parentVia_endpoints e.1⟩))
        change Sym2.mk (⟨u.1, subset u.2⟩ : M.AtomIn T) ⟨v.1, subset v.2⟩ =
          Sym2.mk x y at he
        rcases Sym2.eq_iff.mp he with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact hu ▸ hv ▸ equal
        · exact (hu ▸ hv ▸ equal).symm
    | inr i =>
        have equal := (project_path i.castSucc).trans (project_path i.succ).symm
        change Sym2.mk (⟨p.vertex i.castSucc, inside _⟩ : M.AtomIn T)
          ⟨p.vertex i.succ, inside _⟩ = Sym2.mk x y at he
        rcases Sym2.eq_iff.mp he with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact hu ▸ hv ▸ equal
        · exact (hu ▸ hv ▸ equal).symm
  have mappedSame : ∀ x y, graph.SameComponent x y → project x = project y := by
    intro x y same
    induction same with
    | rel x y adjacent => exact mappedAdjacent x y adjacent
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  let componentMap : graph.Component → M.BondComponent S := Quotient.lift project mappedSame
  have surjective : Function.Surjective componentMap := by
    intro c
    let v : M.AtomIn S := Quotient.out c
    refine ⟨graph.componentOf ⟨v.1, subset v.2⟩, ?_⟩
    change project ⟨v.1, subset v.2⟩ = c
    rw [project_old]
    exact Quotient.out_eq c
  have components := Fintype.card_le_of_surjective componentMap surjective
  let edges : M.BondIn orientation S ⊕ Fin p.length → M.BondIn orientation T := fun edge =>
    match edge with
    | Sum.inl e => ⟨e.1, (M.mem_bondsWithin orientation T e.1).mpr
        ⟨subset ((M.mem_bondsWithin orientation S e.1).mp e.2).1,
          subset ((M.mem_bondsWithin orientation S e.1).mp e.2).2⟩⟩
    | Sum.inr i => ⟨p.bond i, (M.mem_bondsWithin orientation T (p.bond i)).mpr (by
        rcases p.incident i with ⟨hp, hc⟩ | ⟨hp, hc⟩
        · exact ⟨hp ▸ inside i.castSucc, hc ▸ inside i.succ⟩
        · exact ⟨hp ▸ inside i.succ, hc ▸ inside i.castSucc⟩)⟩
  have edges_injective : Function.Injective edges := by
    intro e f equal
    have values := congrArg Subtype.val equal
    cases e with
    | inl e =>
        cases f with
        | inl f => exact congrArg Sum.inl (Subtype.ext values)
        | inr i =>
            change e.1 = p.bond i at values
            exact (p.bond_not_old S length clean i (values ▸ e.2)).elim
    | inr i =>
        cases f with
        | inl e =>
            change p.bond i = e.1 at values
            exact (p.bond_not_old S length clean i (values.symm ▸ e.2)).elim
        | inr j => exact congrArg Sum.inr (p.noRepeatedBond values)
  have endpoints : ∀ e,
      (M.inducedBondMultigraph orientation T).endpoints (edges e) =
        Sym2.map (Function.Embedding.refl (M.AtomIn T)) (graph.endpoints e) := by
    intro e
    cases e with
    | inl e =>
        change Sym2.mk _ _ = Sym2.map _ (Sym2.mk _ _)
        rw [Sym2.map_mk]
        rfl
    | inr i =>
        change Sym2.mk _ _ = Sym2.map _ (Sym2.mk _ _)
        rw [Sym2.map_mk]
        rcases p.incident i with ⟨hp, hc⟩ | ⟨hp, hc⟩
        · apply congrArg₂ Sym2.mk <;> exact Subtype.ext (by assumption)
        · apply Sym2.eq_iff.mpr
          exact Or.inr ⟨Subtype.ext hp, Subtype.ext hc⟩
  have embeddingBound := graph.section15_circuitRank_le_of_embeddings
    (M.inducedBondMultigraph orientation T) (Function.Embedding.refl _)
    ⟨edges, edges_injective⟩ endpoints
  rw [M.inducedBondMultigraph_circuitRank_eq_recollisionNumber] at embeddingBound
  have cardT : T.card = S.card + (p.length - 1) := by
    exact (Finset.card_union_of_disjoint clean.symm).trans (by rw [p.interior_card])
  have componentInt : (M.bondComponentNumber S : ℤ) ≤
      (Fintype.card graph.Component : ℤ) := by exact_mod_cast components
  have cardInt : (T.card : ℤ) = (S.card : ℤ) + p.length - 1 := by
    rw [cardT, Nat.cast_add, Int.natCast_sub (by omega : 1 ≤ p.length)]
    omega
  have graphBound : M.recollisionNumber orientation S + 1 ≤ graph.circuitRank := by
    unfold FiniteUndirectedMultigraph.circuitRank recollisionNumber
    rw [Fintype.card_sum, Fintype.card_fin, M.card_bondIn, M.card_atomIn]
    push_cast
    omega
  exact graphBound.trans embeddingBound

end Section15BondPath
end
end Boltzmann.Molecule.RawIncidence
