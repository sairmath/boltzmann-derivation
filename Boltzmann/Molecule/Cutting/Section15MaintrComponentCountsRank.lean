module

public import Boltzmann.Molecule.Cutting.Section15MaintrComponentInvariant

/-!
# Section 15: exact original rank additivity across separated components

Locked source: arXiv:2408.07818v3, Proposition 15.10 proof, page 185.
The componentwise SELECT2 estimate sums the original induced multigraph
ranks. The following identity derives that sum from literal bond sets
and component quotients. Neither edge multiplicities nor isolated atoms
are discarded. No numerical rank-additivity premise is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

variable (M : RawIncidence) {C D : Finset M.Atom}

private theorem same_subset_map {E F : Finset M.Atom} (subset : E ⊆ F)
    {a b : M.AtomIn E} (same : M.SameBondComponentWithin E a b) :
    M.SameBondComponentWithin F ⟨a.1, subset a.2⟩ ⟨b.1, subset b.2⟩ := by
  induction same with
  | rel a b adjacent => exact Relation.EqvGen.rel _ _ adjacent
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- A separated union's component quotient is the disjoint sum of its
actual original component quotients. -/
def section15MaintrComponentCounts_equiv
    (separate : M.Section15MaintrComponentSeparated C D) :
    M.BondComponent (C ∪ D) ≃ (M.BondComponent C ⊕ M.BondComponent D) := by
  let project (a : M.AtomIn (C ∪ D)) : M.BondComponent C ⊕ M.BondComponent D :=
    if first : a.1 ∈ C then Sum.inl (M.atomBondComponent C ⟨a.1, first⟩)
    else Sum.inr (M.atomBondComponent D ⟨a.1, (Finset.mem_union.mp a.2).resolve_left first⟩)
  have adjacent : ∀ a b : M.AtomIn (C ∪ D), M.BondAdjacent a.1 b.1 → project a = project b := by
    intro a b edge
    by_cases first : a.1 ∈ C <;> by_cases second : b.1 ∈ C
    · simp only [project, dite_eq_left first, dite_eq_left second]
      exact congrArg Sum.inl ((M.bondComponentMk_eq_iff C _ _).mpr (Relation.EqvGen.rel _ _ edge))
    · exact False.elim (separate.2 a.1 first b.1 ((Finset.mem_union.mp b.2).resolve_left second) edge)
    · exact False.elim (separate.2 b.1 second a.1 ((Finset.mem_union.mp a.2).resolve_left first)
        (M.bondAdjacent_symm edge))
    · simp only [project, dite_eq_right first, dite_eq_right second]
      exact congrArg Sum.inr ((M.bondComponentMk_eq_iff D _ _).mpr (Relation.EqvGen.rel _ _ edge))
  have same : ∀ a b : M.AtomIn (C ∪ D), M.SameBondComponentWithin (C ∪ D) a b →
      project a = project b := by
    intro a b connected
    induction connected with
    | rel a b edge => exact adjacent a b edge
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  let forward : M.BondComponent (C ∪ D) → M.BondComponent C ⊕ M.BondComponent D :=
    Quotient.lift project same
  let left : M.BondComponent C → M.BondComponent (C ∪ D) :=
    Quotient.map (fun a => ⟨a.1, Finset.mem_union_left D a.2⟩)
      (fun _ _ same => M.same_subset_map Finset.subset_union_left same)
  let right : M.BondComponent D → M.BondComponent (C ∪ D) :=
    Quotient.map (fun a => ⟨a.1, Finset.mem_union_right C a.2⟩)
      (fun _ _ same => M.same_subset_map Finset.subset_union_right same)
  refine ⟨forward, Sum.elim left right, ?_, ?_⟩
  · intro component
    refine Quotient.inductionOn component ?_
    intro a
    change Sum.elim left right (project a) = M.atomBondComponent (C ∪ D) a
    by_cases first : a.1 ∈ C
    · simp only [project, dite_eq_left first, Sum.elim_inl]
      rfl
    · simp only [project, dite_eq_right first, Sum.elim_inr]
      rfl
  · intro component
    rcases component with component | component
    · refine Quotient.inductionOn component ?_
      intro a
      change project ⟨a.1, Finset.mem_union_left D a.2⟩ = Sum.inl (M.atomBondComponent C a)
      simp only [project, dite_eq_left a.2]
    · refine Quotient.inductionOn component ?_
      intro a
      have outside : a.1 ∉ C := fun member => Finset.disjoint_left.mp separate.1 member a.2
      change project ⟨a.1, Finset.mem_union_right C a.2⟩ = Sum.inr (M.atomBondComponent D a)
      simp only [project, dite_eq_right outside]

/-- Literal original component-number additivity, including empty sides. -/
theorem section15MaintrComponentCounts_components_add
    (separate : M.Section15MaintrComponentSeparated C D) :
    M.bondComponentNumber (C ∪ D) = M.bondComponentNumber C + M.bondComponentNumber D := by
  have count := Fintype.card_congr (M.section15MaintrComponentCounts_equiv separate)
  simpa only [Fintype.card_sum, bondComponentNumber] using count

/-- Every original bond stays on one separated side, and every such bond
is counted exactly once. Parallel bonds keep their distinct identities. -/
theorem section15MaintrComponentCounts_bonds_add
    (orientation : M.BondOrientationWellFormed)
    (separate : M.Section15MaintrComponentSeparated C D) :
    M.bondNumberWithin orientation (C ∪ D) =
      M.bondNumberWithin orientation C + M.bondNumberWithin orientation D := by
  have union : M.bondsWithin orientation (C ∪ D) =
      M.bondsWithin orientation C ∪ M.bondsWithin orientation D := by
    ext e
    simp only [M.mem_bondsWithin, Finset.mem_union]
    have edge : M.BondAdjacent (orientation.parentAtom e) (orientation.childAtom e) :=
      Or.inl ((orientation.parent_iff_exists_bondEdge _ _).mpr ⟨e, rfl, rfl⟩)
    constructor
    · rintro ⟨first | first, second | second⟩
      · exact Or.inl ⟨first, second⟩
      · exact False.elim (separate.2 _ first _ second edge)
      · exact False.elim (separate.2 _ second _ first (M.bondAdjacent_symm edge))
      · exact Or.inr ⟨first, second⟩
    · tauto
  have disjoint : Disjoint (M.bondsWithin orientation C) (M.bondsWithin orientation D) := by
    apply Finset.disjoint_left.mpr
    intro e first second
    exact Finset.disjoint_left.mp separate.1 ((M.mem_bondsWithin orientation C e).mp first).1
      ((M.mem_bondsWithin orientation D e).mp second).1
  unfold bondNumberWithin
  rw [union, Finset.card_union_of_disjoint disjoint]

/-- Definition 3.13 is additive on actual disjoint nonadjacent atom sets. -/
theorem section15MaintrComponentCounts_rank_add
    (orientation : M.BondOrientationWellFormed)
    (separate : M.Section15MaintrComponentSeparated C D) :
    M.recollisionNumber orientation (C ∪ D) =
      M.recollisionNumber orientation C + M.recollisionNumber orientation D := by
  unfold recollisionNumber
  rw [M.section15MaintrComponentCounts_bonds_add orientation separate,
    M.section15MaintrComponentCounts_components_add separate,
    Finset.card_union_of_disjoint separate.1]
  push_cast
  ring

end
end Boltzmann.Molecule.RawIncidence
