module

public import Boltzmann.Molecule.Cutting.Prop1218LowerNearProperCut

/-!
# Priority-aware distance-two repair geometry in Lemma 13.14

If no adjacent marked pair remains, a three-four-three path has a changed
endpoint. The other endpoint was marked in the proper reference. Every
external neighbour was four: reference properness handles the center and
old endpoint, and pair priority handles neighbours of the changed endpoint.
The same connected-cut induction therefore preserves the geometric
single-loss invariant after removing exactly this triple.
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

/-- A current three-four-three path contains a changed endpoint. -/
theorem p1218_lower_nearProper_triple_has_changed
    {hbond : M.BondOrientationWellFormed} {R S : Finset M.Atom}
    (state : M.proposition1218LowerNearProper hbond R S)
    {a b c : M.Atom} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (distinct : a ≠ c)
    (first : M.proposition1218OvAdjacentIn S a b)
    (last : M.proposition1218OvAdjacentIn S b c)
    (aThree : M.degreeIn S a = 3) (cThree : M.degreeIn S c = 3) :
    M.degreeIn S a ≠ M.degreeIn R a ∨ M.degreeIn S c ≠ M.degreeIn R c := by
  by_contra unchanged
  push Not at unchanged
  exact distinct (state.proper.2.2 a ha c hc
    (unchanged.1 ▸ aThree) (unchanged.2 ▸ cThree)
    (Or.inr (Or.inr ⟨b, hb,
      p1218_lower_nearProper_adjacent_reference state first,
      p1218_lower_nearProper_adjacent_reference state last⟩)))

/-- Pair priority and original properness determine all external reference
boundary degrees of the actual distance-two triple. -/
theorem p1218_lower_nearProper_triple_external_reference_four
    (path : M.LinePathWellFormed)
    {hbond : M.BondOrientationWellFormed} {R S : Finset M.Atom}
    (state : M.proposition1218LowerNearProper hbond R S)
    (noPair : ∀ x ∈ S, ∀ y ∈ S, M.degreeIn S x = 3 → M.degreeIn S y = 3 →
      M.proposition1218OvAdjacentIn S x y → x = y)
    {a b c q : M.Atom} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (distinct : a ≠ c)
    (first : M.proposition1218OvAdjacentIn S a b)
    (last : M.proposition1218OvAdjacentIn S b c)
    (aThree : M.degreeIn S a = 3) (cThree : M.degreeIn S c = 3)
    (hq : q ∈ S) (qa : q ≠ a) (qc : q ≠ c)
    (near : M.proposition1218OvAdjacentIn S q a ∨
      M.proposition1218OvAdjacentIn S q b ∨ M.proposition1218OvAdjacentIn S q c) :
    M.degreeIn R q = 4 := by
  have one {x y z : M.Atom} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
      (xz : x ≠ z) (qx : q ≠ x) (qz : q ≠ z)
      (xy : M.proposition1218OvAdjacentIn S x y) (yz : M.proposition1218OvAdjacentIn S y z)
      (xThree : M.degreeIn S x = 3) (zThree : M.degreeIn S z = 3)
      (changed : M.degreeIn S x ≠ M.degreeIn R x)
      (qEdges : M.proposition1218OvAdjacentIn S q x ∨
        M.proposition1218OvAdjacentIn S q y ∨ M.proposition1218OvAdjacentIn S q z) :
      M.degreeIn R q = 4 := by
    have zOld : M.degreeIn R z = 3 := by
      by_cases same : M.degreeIn S z = M.degreeIn R z
      · exact same ▸ zThree
      · exact False.elim (xz (congrArg Subtype.val (state.separated ⟨x, hx⟩ ⟨z, hz⟩
          (M.postCutSameComponentWithin_trans (adjacent_component path hx hy xy)
            (adjacent_component path hy hz yz)) changed same)))
    rcases state.proper.2.1 q hq with marked | four
    · have current : M.degreeIn S q = 3 := by
        rcases state.changes q hq with same | change <;> omega
      exfalso
      rcases qEdges with atChanged | atCenter | atOld
      · exact qx (noPair q hq x hx current xThree atChanged)
      · exact qz (state.proper.2.2 q hq z hz marked zOld
          (Or.inr (Or.inr ⟨y, hy,
            p1218_lower_nearProper_adjacent_reference state atCenter,
            p1218_lower_nearProper_adjacent_reference state yz⟩)))
      · exact qz (state.proper.2.2 q hq z hz marked zOld
          (Or.inr (Or.inl (p1218_lower_nearProper_adjacent_reference state atOld))))
    · exact four
  rcases p1218_lower_nearProper_triple_has_changed state ha hb hc distinct first last aThree cThree
      with changed | changed
  · exact one ha hb hc distinct qa qc first last aThree cThree changed near
  · exact one hc hb ha distinct.symm qc qa last.symm first.symm cThree aThree changed (by tauto)

/-- The exact triple endpoint inherits the same original reference and
single-loss geometry. Boundary degrees and the changed pivot are derived
from the actual path and the pair-priority condition. -/
theorem p1218_lower_nearProper_triple_cut
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} {R S : Finset M.Atom}
    (state : M.proposition1218LowerNearProper hbond R S)
    (noPair : ∀ x ∈ S, ∀ y ∈ S, M.degreeIn S x = 3 → M.degreeIn S y = 3 →
      M.proposition1218OvAdjacentIn S x y → x = y)
    {a b c : M.Atom} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (distinct : a ≠ c)
    (first : M.proposition1218OvAdjacentIn S a b)
    (last : M.proposition1218OvAdjacentIn S b c)
    (aThree : M.degreeIn S a = 3) (cThree : M.degreeIn S c = 3) :
    M.proposition1218LowerNearProper hbond R (S \ {a, b, c}) := by
  classical
  have inside : ({a, b, c} : Finset M.Atom) ⊆ S := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨ha, hb, hc⟩
  have connected : ∀ x y : M.AtomIn ({a, b, c} : Finset M.Atom),
      M.proposition1218SameOvComponentWithin S {a, b, c} x y := by
    have reach (x : M.AtomIn ({a, b, c} : Finset M.Atom)) :
        M.proposition1218SameOvComponentWithin S {a, b, c} x ⟨b, by simp⟩ := by
      rcases Finset.mem_insert.mp x.property with same | rest
      · apply Relation.EqvGen.rel
        change M.proposition1218OvAdjacentIn S x.val b
        rw [same]
        exact first
      · rcases Finset.mem_insert.mp rest with same | singleton
        · have equal : x = (⟨b, by simp⟩ : M.AtomIn ({a, b, c} : Finset M.Atom)) := Subtype.ext same
          rw [equal]
          exact Relation.EqvGen.refl _
        · apply Relation.EqvGen.rel
          change M.proposition1218OvAdjacentIn S x.val b
          rw [Finset.mem_singleton.mp singleton]
          exact last.symm
    intro x y
    exact Relation.EqvGen.trans _ _ _ (reach x) (Relation.EqvGen.symm _ _ (reach y))
  have boundaryFour : ∀ q ∈ M.proposition1218StageTwoOvBoundary S S {a, b, c},
      M.degreeIn R q = 4 := by
    intro q boundary
    obtain ⟨alive, x, triple, qx⟩ := (p1218_mem_stageTwoOvBoundary S S {a, b, c} q).mp boundary
    have qa : q ≠ a := fun equal => (Finset.mem_sdiff.mp alive).2 (by simp [equal])
    have qc : q ≠ c := fun equal => (Finset.mem_sdiff.mp alive).2 (by simp [equal])
    apply p1218_lower_nearProper_triple_external_reference_four path state noPair
      ha hb hc distinct first last aThree cThree (Finset.mem_sdiff.mp alive).1 qa qc
    rcases Finset.mem_insert.mp triple with same | rest
    · exact Or.inl (same ▸ qx)
    · rcases Finset.mem_insert.mp rest with same | singleton
      · exact Or.inr (Or.inl (same ▸ qx))
      · exact Or.inr (Or.inr ((Finset.mem_singleton.mp singleton) ▸ qx))
  rcases p1218_lower_nearProper_triple_has_changed state ha hb hc distinct first last aThree cThree
      with changed | changed
  · exact p1218_lower_nearProper_cut_connected path acyclic regular noTwo state inside
      connected ⟨a, by simp⟩ changed boundaryFour
  · exact p1218_lower_nearProper_cut_connected path acyclic regular noTwo state inside
      connected ⟨c, by simp⟩ changed boundaryFour

end Boltzmann.Molecule.RawIncidence
