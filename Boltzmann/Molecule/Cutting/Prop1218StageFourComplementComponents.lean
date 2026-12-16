module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourFreeComponents

/-!
# A unique-boundary deletion does not split retained components

Label each retained atom by its component in the complement and every
removed atom by the component of the unique outside boundary endpoint.
Every original bond preserves the label. Original connectivity between
retained atoms therefore already has a path entirely in the complement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

/-- Deleting a subset with exactly one boundary bond does not split the
remaining part of any original bond component. No fullness is assumed. -/
theorem p1218_stageFour_complement_component_iff
    (M : RawIncidence) (hbond : M.BondOrientationWellFormed)
    (A : Finset M.Atom) {e : M.BondEdge}
    (boundary : M.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = {e})
    (a b : M.AtomIn Aᶜ) :
    M.SameBondComponentWithin Aᶜ a b ↔
      M.SameBondComponentWithin Finset.univ ⟨a.val, Finset.mem_univ _⟩ ⟨b.val, Finset.mem_univ _⟩ := by
  classical
  have crossing : (hbond.parentAtom e ∈ A ∧ hbond.childAtom e ∈ Aᶜ) ∨
      (hbond.parentAtom e ∈ Aᶜ ∧ hbond.childAtom e ∈ A) := by
    have member : e ∈ M.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) := by
      rw [boundary]
      exact Finset.mem_singleton_self _
    obtain ⟨forward | backward, _⟩ := (M.ud_mem_udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) e).mp member
    · exact Or.inl ⟨forward.1, Finset.mem_compl.mpr (Finset.mem_sdiff.mp forward.2).2⟩
    · exact Or.inr ⟨Finset.mem_compl.mpr (Finset.mem_sdiff.mp backward.1).2, backward.2⟩
  let outside := if hbond.parentAtom e ∈ A then hbond.childAtom e else hbond.parentAtom e
  have outsideMember : outside ∈ Aᶜ := by
    rcases crossing with forward | backward
    · simpa only [outside, ite_eq_left forward.1] using forward.2
    · simpa only [outside, ite_eq_right (Finset.mem_compl.mp backward.1)] using backward.1
  let root := M.atomBondComponent Aᶜ ⟨outside, outsideMember⟩
  let label (q : M.Atom) : M.BondComponent Aᶜ :=
    if member : q ∈ Aᶜ then M.atomBondComponent Aᶜ ⟨q, member⟩ else root
  have boundaryLabel : label (hbond.parentAtom e) = label (hbond.childAtom e) := by
    rcases crossing with forward | backward
    · have parentNot : hbond.parentAtom e ∉ Aᶜ := fun member => (Finset.mem_compl.mp member) forward.1
      simp only [label, dite_eq_right parentNot, dite_eq_left forward.2]
      apply congrArg (M.atomBondComponent Aᶜ)
      exact Subtype.ext (ite_eq_left forward.1)
    · have childNot : hbond.childAtom e ∉ Aᶜ := fun member => (Finset.mem_compl.mp member) backward.2
      simp only [label, dite_eq_left backward.1, dite_eq_right childNot]
      apply congrArg (M.atomBondComponent Aᶜ)
      exact Subtype.ext (ite_eq_right (Finset.mem_compl.mp backward.1)).symm
  have boundaryOnly (c : M.BondEdge)
      (cross : (hbond.parentAtom c ∈ A ∧ hbond.childAtom c ∈ Aᶜ) ∨
        (hbond.parentAtom c ∈ Aᶜ ∧ hbond.childAtom c ∈ A)) : c = e := by
    apply Finset.mem_singleton.mp
    rw [← boundary]
    apply (M.ud_mem_udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) c).mpr
    refine ⟨?_, fun _ _ => Finset.mem_univ _⟩
    rcases cross with forward | backward
    · exact Or.inl ⟨forward.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.mem_compl.mp forward.2⟩⟩
    · exact Or.inr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.mem_compl.mp backward.1⟩, backward.2⟩
  have parentLabel (p q : M.Atom) (parent : M.Parent p q) : label p = label q := by
    obtain ⟨c, rfl, rfl⟩ := (hbond.parent_iff_exists_bondEdge p q).mp parent
    by_cases first : hbond.parentAtom c ∈ Aᶜ
    · by_cases last : hbond.childAtom c ∈ Aᶜ
      · simp only [label, dite_eq_left first, dite_eq_left last]
        apply (M.bondComponentMk_eq_iff Aᶜ _ _).mpr
        exact Relation.EqvGen.rel _ _ (Or.inl ⟨c.val, hbond.parentVia_endpoints c⟩)
      · have childIn : hbond.childAtom c ∈ A := by simpa only [Finset.mem_compl, not_not] using last
        rw [boundaryOnly c (Or.inr ⟨first, childIn⟩)]
        exact boundaryLabel
    · by_cases last : hbond.childAtom c ∈ Aᶜ
      · have parentIn : hbond.parentAtom c ∈ A := by simpa only [Finset.mem_compl, not_not] using first
        rw [boundaryOnly c (Or.inl ⟨parentIn, last⟩)]
        exact boundaryLabel
      · simp only [label, dite_eq_right first, dite_eq_right last]
  constructor
  · intro path
    induction path with
    | rel p q edge => exact Relation.EqvGen.rel _ _ edge
    | refl p => exact Relation.EqvGen.refl _
    | symm p q _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans p q r _ _ first last => exact Relation.EqvGen.trans _ _ _ first last
  · intro path
    have invariant : ∀ p q : M.AtomIn Finset.univ, M.SameBondComponentWithin Finset.univ p q →
        label p.val = label q.val := by
      intro p q connected
      induction connected with
      | rel p q edge =>
          rcases edge with forward | backward
          · exact parentLabel p.val q.val forward
          · exact (parentLabel q.val p.val backward).symm
      | refl p => rfl
      | symm p q _ ih => exact ih.symm
      | trans p q r _ _ first last => exact first.trans last
    apply (M.bondComponentMk_eq_iff Aᶜ a b).mp
    change M.atomBondComponent Aᶜ a = M.atomBondComponent Aᶜ b
    have same := invariant _ _ path
    simpa only [label, dite_eq_left a.property, dite_eq_left b.property] using same

end Boltzmann.Molecule.RawIncidence
