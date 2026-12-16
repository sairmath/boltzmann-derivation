module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourComplementComponents

/-!
# Retained components inside an ambient layer

The unique-boundary rule also cannot split a component inside any layer.
If the outside boundary endpoint is in that
layer, it supplies the label of removed atoms. If it is outside the layer,
there are no crossing bonds inside the layer, so any retained label works.
This is the additional restriction needed for the upper-component budget.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

/-- A unique-boundary deletion does not split components within any layer,
even if the unique boundary leaves that
layer. The entire comparison path remains within that same layer. -/
theorem p1218_stageFour_retained_layer_component_iff
    (M : RawIncidence) (hbond : M.BondOrientationWellFormed)
    (S A : Finset M.Atom) {e : M.BondEdge}
    (boundary : M.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = {e})
    (a b : M.AtomIn (S \ A)) :
    M.SameBondComponentWithin (S \ A) a b ↔
      M.SameBondComponentWithin S
        ⟨a.val, (Finset.mem_sdiff.mp a.property).1⟩ ⟨b.val, (Finset.mem_sdiff.mp b.property).1⟩ := by
  classical
  have crossing : (hbond.parentAtom e ∈ A ∧ hbond.childAtom e ∉ A) ∨
      (hbond.parentAtom e ∉ A ∧ hbond.childAtom e ∈ A) := by
    have member : e ∈ M.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) := by
      rw [boundary]
      exact Finset.mem_singleton_self _
    obtain ⟨forward | backward, _⟩ := (M.ud_mem_udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) e).mp member
    · exact Or.inl ⟨forward.1, (Finset.mem_sdiff.mp forward.2).2⟩
    · exact Or.inr ⟨(Finset.mem_sdiff.mp backward.1).2, backward.2⟩
  let outside := if hbond.parentAtom e ∈ A then hbond.childAtom e else hbond.parentAtom e
  have outsideNot : outside ∉ A := by
    rcases crossing with forward | backward
    · simpa only [outside, ite_eq_left forward.1] using forward.2
    · simpa only [outside, ite_eq_right backward.1] using backward.1
  let root : M.AtomIn (S \ A) :=
    if member : outside ∈ S then ⟨outside, Finset.mem_sdiff.mpr ⟨member, outsideNot⟩⟩ else a
  let label (q : M.AtomIn S) : M.BondComponent (S \ A) :=
    if removed : q.val ∈ A then M.atomBondComponent (S \ A) root else
      M.atomBondComponent (S \ A) ⟨q.val, Finset.mem_sdiff.mpr ⟨q.property, removed⟩⟩
  have boundaryLabel (parentS : hbond.parentAtom e ∈ S) (childS : hbond.childAtom e ∈ S) :
      label ⟨hbond.parentAtom e, parentS⟩ = label ⟨hbond.childAtom e, childS⟩ := by
    rcases crossing with forward | backward
    · simp only [label, dite_eq_left forward.1, dite_eq_right forward.2]
      have outsideEq : outside = hbond.childAtom e := ite_eq_left forward.1
      have outsideS : outside ∈ S := outsideEq.symm ▸ childS
      apply congrArg (M.atomBondComponent (S \ A))
      apply Subtype.ext
      exact (show root.val = outside by simp only [root, dite_eq_left outsideS]).trans outsideEq
    · simp only [label, dite_eq_right backward.1, dite_eq_left backward.2]
      have outsideEq : outside = hbond.parentAtom e := ite_eq_right backward.1
      have outsideS : outside ∈ S := outsideEq.symm ▸ parentS
      apply congrArg (M.atomBondComponent (S \ A))
      apply Subtype.ext
      exact ((show root.val = outside by simp only [root, dite_eq_left outsideS]).trans outsideEq).symm
  have boundaryOnly (c : M.BondEdge)
      (cross : (hbond.parentAtom c ∈ A ∧ hbond.childAtom c ∉ A) ∨
        (hbond.parentAtom c ∉ A ∧ hbond.childAtom c ∈ A)) : c = e := by
    apply Finset.mem_singleton.mp
    rw [← boundary]
    apply (M.ud_mem_udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) c).mpr
    refine ⟨?_, fun _ _ => Finset.mem_univ _⟩
    rcases cross with forward | backward
    · exact Or.inl ⟨forward.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, forward.2⟩⟩
    · exact Or.inr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, backward.1⟩, backward.2⟩
  have parentLabel (p q : M.AtomIn S) (parent : M.Parent p.val q.val) : label p = label q := by
    obtain ⟨c, parentEq, childEq⟩ := (hbond.parent_iff_exists_bondEdge p.val q.val).mp parent
    by_cases first : p.val ∈ A
    · by_cases last : q.val ∈ A
      · simp only [label, dite_eq_left first, dite_eq_left last]
      · have cross : c = e := boundaryOnly c (Or.inl ⟨parentEq ▸ first, childEq ▸ last⟩)
        have pEqual : p.val = hbond.parentAtom e := parentEq.trans (congrArg hbond.parentAtom cross)
        have qEqual : q.val = hbond.childAtom e := childEq.trans (congrArg hbond.childAtom cross)
        have firstSubtype : p = ⟨hbond.parentAtom e, pEqual ▸ p.property⟩ := Subtype.ext pEqual
        have lastSubtype : q = ⟨hbond.childAtom e, qEqual ▸ q.property⟩ := Subtype.ext qEqual
        rw [firstSubtype, lastSubtype]
        exact boundaryLabel _ _
    · by_cases last : q.val ∈ A
      · have cross : c = e := boundaryOnly c (Or.inr ⟨parentEq ▸ first, childEq ▸ last⟩)
        have pEqual : p.val = hbond.parentAtom e := parentEq.trans (congrArg hbond.parentAtom cross)
        have qEqual : q.val = hbond.childAtom e := childEq.trans (congrArg hbond.childAtom cross)
        have firstSubtype : p = ⟨hbond.parentAtom e, pEqual ▸ p.property⟩ := Subtype.ext pEqual
        have lastSubtype : q = ⟨hbond.childAtom e, qEqual ▸ q.property⟩ := Subtype.ext qEqual
        rw [firstSubtype, lastSubtype]
        exact boundaryLabel _ _
      · simp only [label, dite_eq_right first, dite_eq_right last]
        apply (M.bondComponentMk_eq_iff (S \ A) _ _).mpr
        exact Relation.EqvGen.rel _ _ (Or.inl parent)
  constructor
  · intro path
    clear parentLabel boundaryLabel label root
    induction path with
    | rel p q edge => exact Relation.EqvGen.rel _ _ edge
    | refl p => exact Relation.EqvGen.refl _
    | symm p q _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans p q r _ _ first last => exact Relation.EqvGen.trans _ _ _ first last
  · intro path
    have invariant : ∀ p q : M.AtomIn S, M.SameBondComponentWithin S p q → label p = label q := by
      intro p q connected
      induction connected with
      | rel p q edge =>
          exact edge.elim (parentLabel p q) (fun backward => (parentLabel q p backward).symm)
      | refl p => rfl
      | symm p q _ ih => exact ih.symm
      | trans p q r _ _ first last => exact first.trans last
    apply (M.bondComponentMk_eq_iff (S \ A) a b).mp
    change M.atomBondComponent (S \ A) a = M.atomBondComponent (S \ A) b
    have same := invariant _ _ path
    simpa only [label, dite_eq_right (Finset.mem_sdiff.mp a.property).2,
      dite_eq_right (Finset.mem_sdiff.mp b.property).2] using same

end Boltzmann.Molecule.RawIncidence
