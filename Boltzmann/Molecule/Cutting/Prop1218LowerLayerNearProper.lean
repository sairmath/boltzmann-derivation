module

public import Boltzmann.Molecule.Cutting.Prop1218LowerNearProper

/-!
# Lower single-loss geometry while the upper layer is still present

MAINUD (3)--(7) uses whole-state degrees and intact segments, but repairs
only the lower carrier. Keep these two sets separate. This geometric
invariant records the proper reference and at most one four-to-three loss
per actual lower component; it contains no Run, output or numerical goal.
An actual lower singleton cut constructs it without discarding the upper.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Proper reference geometry of a lower carrier in a larger current
whole state. Component separation uses that actual whole-state incidence. -/
structure proposition1218LowerLayerNearProper (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (R S L : Finset M.Atom) : Prop where
  subset : S ⊆ R
  carrier : L ⊆ S
  proper : M.proposition1218StageThreeOvProper hbond R L
  changes : ∀ a ∈ L, M.degreeIn S a = M.degreeIn R a ∨
    (M.degreeIn R a = 4 ∧ M.degreeIn S a = 3)
  separated : ∀ a b : M.AtomIn L, M.PostCutSameComponentWithin S L a b →
    M.degreeIn S a.val ≠ M.degreeIn R a.val →
    M.degreeIn S b.val ≠ M.degreeIn R b.val → a = b

/-- An original proper lower carrier has no degree losses. -/
theorem p1218_lowerLayer_nearProper_refl
    {hbond : M.BondOrientationWellFormed} {S L : Finset M.Atom}
    (inside : L ⊆ S) (proper : M.proposition1218StageThreeOvProper hbond S L) :
    M.proposition1218LowerLayerNearProper hbond S S L :=
  ⟨Finset.Subset.refl S, inside, proper, fun _ _ => Or.inl rfl,
    fun _ _ _ changed _ => False.elim (changed rfl)⟩

/-- Every lower atom has whole-state degree three or four. -/
theorem p1218_lowerLayer_nearProper_degrees
    {hbond : M.BondOrientationWellFormed} {R S L : Finset M.Atom}
    (state : M.proposition1218LowerLayerNearProper hbond R S L) :
    ∀ a ∈ L, M.degreeIn S a = 3 ∨ M.degreeIn S a = 4 := by
  intro a member
  rcases state.changes a member with same | changed
  · rw [same]
    exact state.proper.2.1 a member
  · exact Or.inl changed.2

/-- A current intact segment lifts to the same proper reference state. -/
theorem p1218_lowerLayer_nearProper_adjacent_reference
    {hbond : M.BondOrientationWellFormed} {R S L : Finset M.Atom}
    (state : M.proposition1218LowerLayerNearProper hbond R S L)
    {a b : M.Atom} (adjacent : M.proposition1218OvAdjacentIn S a b) :
    M.proposition1218OvAdjacentIn R a b := by
  rcases adjacent with forward | backward
  · exact Or.inl (p1218_ovParentIn_mono state.subset forward)
  · exact Or.inr (p1218_ovParentIn_mono state.subset backward)

/-- When no upper carrier remains, this is exactly the already executed
standalone lower geometry, enabling its existing finite producer. -/
theorem p1218_lowerLayer_nearProper_whole_iff
    {hbond : M.BondOrientationWellFormed} {R S : Finset M.Atom} :
    M.proposition1218LowerLayerNearProper hbond R S S ↔
      M.proposition1218LowerNearProper hbond R S :=
  ⟨fun state => ⟨state.subset, state.proper, state.changes, state.separated⟩,
    fun state => ⟨state.subset, Finset.Subset.refl S, state.proper, state.changes, state.separated⟩⟩

/-- Cutting a degree-three lower atom constructs the layer single-loss
geometry with the original upper carrier still present. All degree losses
and component separation follow from the actual general UD boundary law. -/
theorem p1218_lowerLayer_proper_single_nearProper
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) (U : M.proposition1217UD)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (proper : M.proposition1218StageThreeOvProper hbond U.state U.lower)
    {n : M.Atom} (member : n ∈ U.lower) (three : M.degreeIn U.state n = 3) :
    M.proposition1218LowerLayerNearProper hbond U.state (U.state \ {n}) (U.lower \ {n}) := by
  classical
  let Q := M.proposition1218StageTwoOvBoundary U.state U.lower {n}
  have inside : ({n} : Finset M.Atom) ⊆ U.lower := Finset.singleton_subset_iff.mpr member
  have connected : ∀ x y : M.AtomIn ({n} : Finset M.Atom),
      M.proposition1218SameOvComponentWithin U.state {n} x y := by
    intro x y
    have equal : x = y := Subtype.ext ((Finset.mem_singleton.mp x.property).trans
      (Finset.mem_singleton.mp y.property).symm)
    subst y
    exact Relation.EqvGen.refl _
  have boundaryFour : ∀ q ∈ Q, M.degreeIn U.state q = 4 := by
    intro q boundary
    obtain ⟨alive, b, singleton, near⟩ := (p1218_mem_stageTwoOvBoundary U.state U.lower {n} q).mp boundary
    have equal : b = n := Finset.mem_singleton.mp singleton
    exact p1218_lower_proper_neighbour_four proper member three
      (Finset.mem_sdiff.mp alive).1
      (fun same => (Finset.mem_sdiff.mp alive).2 (Finset.mem_singleton.mpr same)) (equal ▸ near)
  have unchanged {q : M.Atom} (alive : q ∈ U.lower \ {n}) (outside : q ∉ Q) :
      M.degreeIn (U.state \ {n}) q = M.degreeIn U.state q :=
    p1218_boundary_degree_eq_of_not_mem path regular (proposition1217_lower_subset_state U) alive outside
  have changedBoundary {q : M.Atom} (alive : q ∈ U.lower \ {n})
      (changed : M.degreeIn (U.state \ {n}) q ≠ M.degreeIn U.state q) : q ∈ Q := by
    by_contra outside
    exact changed (unchanged alive outside)
  refine ⟨Finset.sdiff_subset, ?_, p1218_ovProper_restrict_carrier proper Finset.sdiff_subset, ?_, ?_⟩
  · intro q alive
    exact Finset.mem_sdiff.mpr ⟨proposition1217_lower_subset_state U (Finset.mem_sdiff.mp alive).1,
      (Finset.mem_sdiff.mp alive).2⟩
  · intro q alive
    by_cases boundary : q ∈ Q
    · have four := boundaryFour q boundary
      have law := p1218_boundary_degree_law path acyclic regular noTwo hbond
        proper.1 noReverse inside (Finset.singleton_nonempty n) connected alive
      change M.degreeIn (U.state \ {n}) q + (if q ∈ Q then 1 else 0) = M.degreeIn U.state q at law
      rw [ite_eq_left boundary, four] at law
      exact Or.inr ⟨four, by omega⟩
    · exact Or.inl (unchanged alive boundary)
  · intro q r same qChanged rChanged
    have qBoundary := changedBoundary q.property qChanged
    have rBoundary := changedBoundary r.property rChanged
    have rComp := (p1218_mem_lowerComponent_iff q.property r.property).mpr
      (M.postCutSameComponentWithin_symm same)
    have equal := p1218_boundaryComponent_eq_imp_eq path noTwo hbond (U := U)
      proper.1 noReverse inside (Finset.singleton_nonempty n) connected rBoundary qBoundary
      (p1218_boundaryComponent_eq_of_mem rComp)
    exact Subtype.ext equal.symm

end Boltzmann.Molecule.RawIncidence
