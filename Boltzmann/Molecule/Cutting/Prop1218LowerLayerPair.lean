module

public import Boltzmann.Molecule.Cutting.Prop1218LowerLayerNearProper

/-!
# The adjacent-pair source geometry with a surviving upper layer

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
    (path : M.LinePathWellFormed) {U : M.proposition1217UD}
    (noReverse : ∀ x ∈ U.lower, ∀ y ∈ U.upper, ¬ M.Parent x y)
    {a b : M.Atom} (ha : a ∈ U.lower) (hb : b ∈ U.lower)
    (edge : M.proposition1218OvAdjacentIn U.state a b) :
    M.PostCutSameComponentWithin U.state U.lower ⟨a, ha⟩ ⟨b, hb⟩ := by
  have member := p1218_selectNear_component path (U := U) noReverse
    (Finset.Subset.refl U.state) (Finset.Subset.refl U.lower) ha hb (Or.inr (Or.inl edge))
  exact M.postCutSameComponentWithin_symm ((p1218_mem_lowerComponent_iff ha hb).mp member)

/-- A current adjacent marked pair contains a changed atom: otherwise
the same two marks were already forbidden in the proper reference. -/
theorem p1218_lowerLayer_nearProper_pair_has_changed
    {hbond : M.BondOrientationWellFormed} {R S L : Finset M.Atom}
    (state : M.proposition1218LowerLayerNearProper hbond R S L)
    {a b : M.Atom} (ha : a ∈ L) (hb : b ∈ L) (distinct : a ≠ b)
    (edge : M.proposition1218OvAdjacentIn S a b)
    (aThree : M.degreeIn S a = 3) (bThree : M.degreeIn S b = 3) :
    M.degreeIn S a ≠ M.degreeIn R a ∨ M.degreeIn S b ≠ M.degreeIn R b := by
  by_contra unchanged
  push Not at unchanged
  exact distinct (state.proper.2.2 a ha b hb
    (unchanged.1 ▸ aThree) (unchanged.2 ▸ bThree)
    (Or.inr (Or.inl (p1218_lowerLayer_nearProper_adjacent_reference state edge))))

/-- Every external ov-neighbour of the new adjacent marked pair was four
in the original proper reference. This includes all serial O witnesses. -/
theorem p1218_lowerLayer_nearProper_pair_external_reference_four
    (path : M.LinePathWellFormed)
    {hbond : M.BondOrientationWellFormed} {R : Finset M.Atom} {U : M.proposition1217UD}
    (state : M.proposition1218LowerLayerNearProper hbond R U.state U.lower)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {a b q : M.Atom} (ha : a ∈ U.lower) (hb : b ∈ U.lower) (distinct : a ≠ b)
    (edge : M.proposition1218OvAdjacentIn U.state a b)
    (aThree : M.degreeIn U.state a = 3) (bThree : M.degreeIn U.state b = 3)
    (hq : q ∈ U.lower) (qa : q ≠ a) (qb : q ≠ b)
    (near : M.proposition1218OvAdjacentIn U.state q a ∨ M.proposition1218OvAdjacentIn U.state q b) :
    M.degreeIn R q = 4 := by
  have one {x y : M.Atom} (hx : x ∈ U.lower) (hy : y ∈ U.lower) (xy : x ≠ y) (qy : q ≠ y)
      (xyEdge : M.proposition1218OvAdjacentIn U.state x y) (yThree : M.degreeIn U.state y = 3)
      (changed : M.degreeIn U.state x ≠ M.degreeIn R x)
      (qEdge : M.proposition1218OvAdjacentIn U.state q x ∨ M.proposition1218OvAdjacentIn U.state q y) :
      M.degreeIn R q = 4 := by
    have yOld : M.degreeIn R y = 3 := by
      by_cases same : M.degreeIn U.state y = M.degreeIn R y
      · exact same ▸ yThree
      · exact False.elim (xy (congrArg Subtype.val (state.separated ⟨x, hx⟩ ⟨y, hy⟩
          (adjacent_component path noReverse hx hy xyEdge) changed same)))
    rcases state.proper.2.1 q hq with marked | four
    · exfalso
      apply qy
      apply state.proper.2.2 q hq y hy marked yOld
      rcases qEdge with first | direct
      · exact Or.inr (Or.inr ⟨x, hx,
          p1218_lowerLayer_nearProper_adjacent_reference state first,
          p1218_lowerLayer_nearProper_adjacent_reference state xyEdge⟩)
      · exact Or.inr (Or.inl (p1218_lowerLayer_nearProper_adjacent_reference state direct))
    · exact four
  rcases p1218_lowerLayer_nearProper_pair_has_changed state ha hb distinct edge aThree bThree
      with changed | changed
  · exact one ha hb distinct qb edge bThree changed near
  · exact one hb ha distinct.symm qa edge.symm aThree changed near.symm

/-- The whole actual boundary of the pair still has degree four.
Both reference and current degrees are derived, without boundary data
as an additional premise. -/
theorem p1218_lowerLayer_nearProper_pair_boundary_four
    (path : M.LinePathWellFormed)
    {hbond : M.BondOrientationWellFormed} {R : Finset M.Atom} {U : M.proposition1217UD}
    (state : M.proposition1218LowerLayerNearProper hbond R U.state U.lower)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {a b : M.Atom} (ha : a ∈ U.lower) (hb : b ∈ U.lower) (distinct : a ≠ b)
    (edge : M.proposition1218OvAdjacentIn U.state a b)
    (aThree : M.degreeIn U.state a = 3) (bThree : M.degreeIn U.state b = 3) :
    ∀ q ∈ M.proposition1218StageTwoOvBoundary U.state U.lower {a, b},
      M.degreeIn R q = 4 ∧ M.degreeIn U.state q = 4 := by
  intro q boundary
  obtain ⟨alive, x, pair, qx⟩ := (p1218_mem_stageTwoOvBoundary U.state U.lower {a, b} q).mp boundary
  have hq := (Finset.mem_sdiff.mp alive).1
  have qa : q ≠ a := fun equal => (Finset.mem_sdiff.mp alive).2 (by simp [equal])
  have qb : q ≠ b := fun equal => (Finset.mem_sdiff.mp alive).2 (by simp [equal])
  have near : M.proposition1218OvAdjacentIn U.state q a ∨ M.proposition1218OvAdjacentIn U.state q b := by
    rcases Finset.mem_insert.mp pair with same | singleton
    · exact Or.inl (same ▸ qx)
    · exact Or.inr ((Finset.mem_singleton.mp singleton) ▸ qx)
  have old := p1218_lowerLayer_nearProper_pair_external_reference_four path state noReverse ha hb distinct
    edge aThree bThree hq qa qb near
  have sameComponent : M.PostCutSameComponentWithin U.state U.lower ⟨q, hq⟩ ⟨a, ha⟩ := by
    rcases near with first | second
    · exact adjacent_component path noReverse hq ha first
    · exact M.postCutSameComponentWithin_trans (adjacent_component path noReverse hq hb second)
        (adjacent_component path noReverse hb ha edge.symm)
  have unchanged : M.degreeIn U.state q = M.degreeIn R q := by
    by_contra changedQ
    rcases p1218_lowerLayer_nearProper_pair_has_changed state ha hb distinct edge aThree bThree
        with changedA | changedB
    · exact qa (congrArg Subtype.val (state.separated ⟨q, hq⟩ ⟨a, ha⟩
        sameComponent changedQ changedA))
    · exact qb (congrArg Subtype.val (state.separated ⟨q, hq⟩ ⟨b, hb⟩
        (M.postCutSameComponentWithin_trans sameComponent (adjacent_component path noReverse ha hb edge))
        changedQ changedB))
  exact ⟨old, unchanged.trans old⟩

end Boltzmann.Molecule.RawIncidence
