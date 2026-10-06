module

public import Boltzmann.Molecule.Cutting.Prop1218LowerProperSingle
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoPhaseInvariant

/-!
# The general C/O single-loss geometry for Lemma 13.14

A proper reference state controls actual current degrees, with at most
one four-to-three change in each actual current ordinary component. This
is a geometric invariant, containing no execution or output counts. The
first actual singleton cut constructs it from original properness.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Restrict the carrier of an ov-proper reference state. The ambient
state, hence all degrees and intact ov-segments, stays the same. -/
theorem p1218_ovProper_restrict_carrier
    {hbond : M.BondOrientationWellFormed} {R S T : Finset M.Atom}
    (proper : M.proposition1218StageThreeOvProper hbond R S) (subset : T ⊆ S) :
    M.proposition1218StageThreeOvProper hbond R T := by
  refine ⟨M.opt1_isForestIn_of_subset hbond subset proper.1,
    fun a member => proper.2.1 a (subset member), ?_⟩
  intro a ha b hb aThree bThree near
  apply proper.2.2 a (subset ha) b (subset hb) aThree bThree
  rcases near with same | adjacent | ⟨middle, member, first, last⟩
  · exact Or.inl same
  · exact Or.inr (Or.inl adjacent)
  · exact Or.inr (Or.inr ⟨middle, subset member, first, last⟩)

/-- Current ordinary components carry at most one degree loss relative to
the original proper reference. All adjacency and degrees are whole-state. -/
structure proposition1218LowerNearProper (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (R S : Finset M.Atom) : Prop where
  subset : S ⊆ R
  proper : M.proposition1218StageThreeOvProper hbond R S
  changes : ∀ a ∈ S, M.degreeIn S a = M.degreeIn R a ∨
    (M.degreeIn R a = 4 ∧ M.degreeIn S a = 3)
  separated : ∀ a b : M.AtomIn S, M.PostCutSameComponentWithin S S a b →
    M.degreeIn S a.val ≠ M.degreeIn R a.val →
    M.degreeIn S b.val ≠ M.degreeIn R b.val → a = b

/-- A proper state starts with no degree losses. -/
theorem p1218_lower_nearProper_refl
    {hbond : M.BondOrientationWellFormed} {S : Finset M.Atom}
    (proper : M.proposition1218StageThreeOvProper hbond S S) :
    M.proposition1218LowerNearProper hbond S S :=
  ⟨Finset.Subset.refl S, proper, fun _ _ => Or.inl rfl,
    fun _ _ _ changed _ => False.elim (changed rfl)⟩

/-- The single-loss geometry excludes all degrees other than three and four. -/
theorem p1218_lower_nearProper_degrees
    {hbond : M.BondOrientationWellFormed} {R S : Finset M.Atom}
    (state : M.proposition1218LowerNearProper hbond R S) :
    ∀ a ∈ S, M.degreeIn S a = 3 ∨ M.degreeIn S a = 4 := by
  intro a member
  rcases state.changes a member with same | changed
  · rw [same]
    exact state.proper.2.1 a member
  · exact Or.inl changed.2

/-- Current adjacency lifts to the original reference with its literal
port and segment witnesses unchanged. -/
theorem p1218_lower_nearProper_adjacent_reference
    {hbond : M.BondOrientationWellFormed} {R S : Finset M.Atom}
    (state : M.proposition1218LowerNearProper hbond R S)
    {a b : M.Atom} (adjacent : M.proposition1218OvAdjacentIn S a b) :
    M.proposition1218OvAdjacentIn R a b := by
  rcases adjacent with forward | backward
  · exact Or.inl (p1218_ovParentIn_mono state.subset forward)
  · exact Or.inr (p1218_ovParentIn_mono state.subset backward)

/-- The actual degree-three cut of (8) constructs the single-loss
invariant. Its boundary and component separation come from the same cut. -/
theorem p1218_lower_proper_single_nearProper
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {S : Finset M.Atom}
    (proper : M.proposition1218StageThreeOvProper hbond S S)
    {n : M.Atom} (member : n ∈ S) (three : M.degreeIn S n = 3) :
    M.proposition1218LowerNearProper hbond S (S \ {n}) := by
  classical
  let Q := M.proposition1218StageTwoOvBoundary S S {n}
  obtain ⟨_, _, _, marks, one⟩ := p1218_lower_proper_single_cut
    path acyclic regular noTwo hbond proper member three
  have unchanged {a : M.Atom} (alive : a ∈ S \ {n}) (outside : a ∉ Q) :
      M.degreeIn (S \ {n}) a = M.degreeIn S a :=
    p1218_boundary_degree_eq_of_not_mem path regular (Finset.Subset.refl S) alive outside
  have changedBoundary {a : M.Atom} (alive : a ∈ S \ {n})
      (changed : M.degreeIn (S \ {n}) a ≠ M.degreeIn S a) : a ∈ Q := by
    by_contra outside
    exact changed (unchanged alive outside)
  refine ⟨Finset.sdiff_subset, p1218_ovProper_restrict_carrier proper Finset.sdiff_subset, ?_, ?_⟩
  · intro a alive
    by_cases boundary : a ∈ Q
    · refine Or.inr ⟨p1218_lower_proper_single_boundary_four proper member three a boundary, ?_⟩
      have mark : a ∈ M.proposition1218StageTwoDegreeThree (S \ {n}) (S \ {n}) := by
        rw [marks]
        exact Finset.mem_union_right _ boundary
      exact (p1218_mem_stageTwoDegreeThree _ _ _).mp mark |>.2
    · exact Or.inl (unchanged alive boundary)
  · intro a b same aChanged bChanged
    have aBoundary := changedBoundary a.property aChanged
    have bBoundary := changedBoundary b.property bChanged
    have aComp := p1218_lowerComponent_self (S := S \ {n}) a.property
    have bComp := (p1218_mem_lowerComponent_iff a.property b.property).mpr
      (M.postCutSameComponentWithin_symm same)
    exact Subtype.ext ((Finset.card_le_one.mp (one a.val a.property))
      a.val
      (Finset.mem_inter.mpr ⟨aComp, aBoundary⟩)
      b.val
      (Finset.mem_inter.mpr ⟨bComp, bBoundary⟩))

end Boltzmann.Molecule.RawIncidence
