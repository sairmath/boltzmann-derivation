module

public import Boltzmann.Molecule.Cutting.Prop1218LowerNearProper

/-!
# The adjacent-pair case of Lemma 13.14 in general C/O geometry

A current adjacent degree-three pair must contain the unique changed
atom of its actual component. Its other endpoint was already marked in
the proper reference. Every external neighbour is at reference distance
at most two from that old mark, hence had degree four. It is unchanged
because the component's changed atom belongs to the pair being removed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

private theorem adjacent_component
    (path : M.LinePathWellFormed) {S : Finset M.Atom} {a b : M.Atom}
    (ha : a ∈ S) (hb : b ∈ S) (edge : M.proposition1218OvAdjacentIn S a b) :
    M.PostCutSameComponentWithin S S ⟨a, ha⟩ ⟨b, hb⟩ := by
  let U : M.proposition1217UD := ⟨S, ∅, S, Finset.empty_union S, Finset.disjoint_empty_left S⟩
  have noReverse : ∀ x ∈ U.lower, ∀ y ∈ U.upper, ¬ M.Parent x y := by
    intro _ _ y empty
    exact False.elim (Finset.notMem_empty y empty)
  have member := p1218_selectNear_component path (U := U) noReverse
    (Finset.Subset.refl S) (Finset.Subset.refl S) ha hb (Or.inr (Or.inl edge))
  exact M.postCutSameComponentWithin_symm ((p1218_mem_lowerComponent_iff ha hb).mp member)

/-- A current adjacent marked pair contains a changed atom: otherwise
the same two marks were already forbidden in the proper reference. -/
theorem p1218_lower_nearProper_pair_has_changed
    {hbond : M.BondOrientationWellFormed} {R S : Finset M.Atom}
    (state : M.proposition1218LowerNearProper hbond R S)
    {a b : M.Atom} (ha : a ∈ S) (hb : b ∈ S) (distinct : a ≠ b)
    (edge : M.proposition1218OvAdjacentIn S a b)
    (aThree : M.degreeIn S a = 3) (bThree : M.degreeIn S b = 3) :
    M.degreeIn S a ≠ M.degreeIn R a ∨ M.degreeIn S b ≠ M.degreeIn R b := by
  by_contra unchanged
  push Not at unchanged
  exact distinct (state.proper.2.2 a ha b hb
    (unchanged.1 ▸ aThree) (unchanged.2 ▸ bThree)
    (Or.inr (Or.inl (p1218_lower_nearProper_adjacent_reference state edge))))

/-- Every external ov-neighbour of the new adjacent marked pair was four
in the original proper reference. This includes all serial O witnesses. -/
theorem p1218_lower_nearProper_pair_external_reference_four
    (path : M.LinePathWellFormed)
    {hbond : M.BondOrientationWellFormed} {R S : Finset M.Atom}
    (state : M.proposition1218LowerNearProper hbond R S)
    {a b q : M.Atom} (ha : a ∈ S) (hb : b ∈ S) (distinct : a ≠ b)
    (edge : M.proposition1218OvAdjacentIn S a b)
    (aThree : M.degreeIn S a = 3) (bThree : M.degreeIn S b = 3)
    (hq : q ∈ S) (qa : q ≠ a) (qb : q ≠ b)
    (near : M.proposition1218OvAdjacentIn S q a ∨ M.proposition1218OvAdjacentIn S q b) :
    M.degreeIn R q = 4 := by
  have one {x y : M.Atom} (hx : x ∈ S) (hy : y ∈ S) (xy : x ≠ y) (qy : q ≠ y)
      (xyEdge : M.proposition1218OvAdjacentIn S x y) (yThree : M.degreeIn S y = 3)
      (changed : M.degreeIn S x ≠ M.degreeIn R x)
      (qEdge : M.proposition1218OvAdjacentIn S q x ∨ M.proposition1218OvAdjacentIn S q y) :
      M.degreeIn R q = 4 := by
    have yOld : M.degreeIn R y = 3 := by
      by_cases same : M.degreeIn S y = M.degreeIn R y
      · exact same ▸ yThree
      · exact False.elim (xy (congrArg Subtype.val (state.separated ⟨x, hx⟩ ⟨y, hy⟩
          (adjacent_component path hx hy xyEdge) changed same)))
    rcases state.proper.2.1 q hq with marked | four
    · exfalso
      apply qy
      apply state.proper.2.2 q hq y hy marked yOld
      rcases qEdge with first | direct
      · exact Or.inr (Or.inr ⟨x, hx,
          p1218_lower_nearProper_adjacent_reference state first,
          p1218_lower_nearProper_adjacent_reference state xyEdge⟩)
      · exact Or.inr (Or.inl (p1218_lower_nearProper_adjacent_reference state direct))
    · exact four
  rcases p1218_lower_nearProper_pair_has_changed state ha hb distinct edge aThree bThree
      with changed | changed
  · exact one ha hb distinct qb edge bThree changed near
  · exact one hb ha distinct.symm qa edge.symm aThree changed near.symm

/-- The whole actual boundary of the pair still has degree four.
Both reference and current degrees are derived, without boundary data
as an additional premise. -/
theorem p1218_lower_nearProper_pair_boundary_four
    (path : M.LinePathWellFormed)
    {hbond : M.BondOrientationWellFormed} {R S : Finset M.Atom}
    (state : M.proposition1218LowerNearProper hbond R S)
    {a b : M.Atom} (ha : a ∈ S) (hb : b ∈ S) (distinct : a ≠ b)
    (edge : M.proposition1218OvAdjacentIn S a b)
    (aThree : M.degreeIn S a = 3) (bThree : M.degreeIn S b = 3) :
    ∀ q ∈ M.proposition1218StageTwoOvBoundary S S {a, b},
      M.degreeIn R q = 4 ∧ M.degreeIn S q = 4 := by
  intro q boundary
  obtain ⟨alive, x, pair, qx⟩ := (p1218_mem_stageTwoOvBoundary S S {a, b} q).mp boundary
  have hq := (Finset.mem_sdiff.mp alive).1
  have qa : q ≠ a := fun equal => (Finset.mem_sdiff.mp alive).2 (by simp [equal])
  have qb : q ≠ b := fun equal => (Finset.mem_sdiff.mp alive).2 (by simp [equal])
  have near : M.proposition1218OvAdjacentIn S q a ∨ M.proposition1218OvAdjacentIn S q b := by
    rcases Finset.mem_insert.mp pair with same | singleton
    · exact Or.inl (same ▸ qx)
    · exact Or.inr ((Finset.mem_singleton.mp singleton) ▸ qx)
  have old := p1218_lower_nearProper_pair_external_reference_four path state ha hb distinct
    edge aThree bThree hq qa qb near
  have sameComponent : M.PostCutSameComponentWithin S S ⟨q, hq⟩ ⟨a, ha⟩ := by
    rcases near with first | second
    · exact adjacent_component path hq ha first
    · exact M.postCutSameComponentWithin_trans (adjacent_component path hq hb second)
        (adjacent_component path hb ha edge.symm)
  have unchanged : M.degreeIn S q = M.degreeIn R q := by
    by_contra changedQ
    rcases p1218_lower_nearProper_pair_has_changed state ha hb distinct edge aThree bThree
        with changedA | changedB
    · exact qa (congrArg Subtype.val (state.separated ⟨q, hq⟩ ⟨a, ha⟩
        sameComponent changedQ changedA))
    · exact qb (congrArg Subtype.val (state.separated ⟨q, hq⟩ ⟨b, hb⟩
        (M.postCutSameComponentWithin_trans sameComponent (adjacent_component path ha hb edge))
        changedQ changedB))
  exact ⟨old, unchanged.trans old⟩

end Boltzmann.Molecule.RawIncidence
