module

public import Boltzmann.Molecule.Cutting.Prop1218StageFiveSelectionSource

/-!
# The actual live descendant focus of a Stage 5 region

The anchor is a lowest degree-three atom in the selected child-closed
region. The focus follows only surviving bonds in the whole current state.
Every other focus atom has degree four, giving the initial local fixed-end
conditions without identifying live paths with ambient descendant paths.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Descendants reached through actual surviving bonds, including the
anchor itself. All vertices remain in the displayed whole current state. -/
noncomputable def proposition1218StageFiveLiveFocus (M : RawIncidence)
    (S : Finset M.Atom) (n : M.Atom) : Finset M.Atom := by
  classical
  exact S.filter fun m => Relation.ReflTransGen (M.proposition1218LiveParent S) n m

/-- A strict live downward path implies the ambient order in the correct
direction. No converse or equality of the two descendant sets is used. -/
theorem p1218_precedes_of_liveDown {S : Finset M.Atom} {a b : M.Atom}
    (chain : Relation.TransGen (M.proposition1218LiveParent S) a b) : M.Precedes b a := by
  induction chain with
  | single edge => exact Relation.TransGen.single (M.p1218_parent_of_liveParent edge)
  | tail _ edge ih => exact ih.tail (M.p1218_parent_of_liveParent edge)

/-- Any nonempty current marked part of a child-closed region supplies a
lowest marked anchor. All other live-focus atoms are full in that state. -/
theorem p1218_stageFive_next_anchor
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) {S A : Finset M.Atom}
    (inside : A ⊆ S) (noTop : M.NoCTopFixedEndIn S S)
    (noTwo : ∀ a ∈ S, M.degreeIn S a ≠ 2)
    (closed : ∀ x ∈ A, ∀ y ∈ S, M.proposition1218LiveParent S x y → y ∈ A)
    (nonempty : (A ∩ M.proposition1218StageTwoDegreeThree S S).Nonempty) :
    ∃ n : M.Atom, n ∈ A ∧ M.degreeIn S n = 3 ∧
      M.IsLowestIn (A ∩ M.proposition1218StageTwoDegreeThree S S) n ∧
      n ∈ M.proposition1218StageFiveLiveFocus S n ∧
      M.proposition1218StageFiveLiveFocus S n ⊆ A ∧
      (∀ m ∈ M.proposition1218StageFiveLiveFocus S n \ {n}, M.degreeIn S m = 4) ∧
      M.NoCBottomFixedEndIn S (M.proposition1218StageFiveLiveFocus S n \ {n}) ∧
      M.NoCTopFixedEndIn S (S \ (M.proposition1218StageFiveLiveFocus S n \ {n})) := by
  classical
  obtain ⟨n, lowest⟩ := M.exists_isLowestIn acyclic nonempty
  obtain ⟨inA, marked⟩ := Finset.mem_inter.mp lowest.1
  have degree := (Finset.mem_filter.mp marked).2
  have focusInside : M.proposition1218StageFiveLiveFocus S n ⊆ A := by
    intro m member
    have chain := (Finset.mem_filter.mp member).2
    clear member
    induction chain with
    | refl => exact inA
    | tail _ edge ih => exact closed _ ih _ (M.p1218_mem_of_liveParent edge).2 edge
  have four : ∀ m ∈ M.proposition1218StageFiveLiveFocus S n \ {n}, M.degreeIn S m = 4 := by
    intro m member
    obtain ⟨inFocus, different⟩ := Finset.mem_sdiff.mp member
    obtain ⟨alive, chain⟩ := Finset.mem_filter.mp inFocus
    have strict := (Relation.reflTransGen_iff_eq_or_transGen.mp chain).resolve_left
      (fun equal => different (Finset.mem_singleton.mpr equal))
    rcases p1218_stageFive_terminal_degrees path acyclic regular top bottom noTop noTwo alive
      with three | full
    · exact False.elim (lowest.2 m (Finset.mem_inter.mpr ⟨focusInside inFocus,
        (p1218_mem_stageTwoDegreeThree S S m).mpr ⟨alive, three⟩⟩)
          (p1218_precedes_of_liveDown strict))
    · exact full
  refine ⟨n, inA, degree, lowest,
    Finset.mem_filter.mpr ⟨inside inA, Relation.ReflTransGen.refl⟩,
    focusInside, four, ?_, noTop.mono Finset.sdiff_subset⟩
  intro p member _ _ fixed
  have full := four _ member
  have empty := (M.r106_degreeIn_eq_four_iff_fixedPortsIn_eq_empty top bottom S
    (M.portAtom p)).mp full
  have fixedMember := (M.mem_fixedPortsIn S (M.portAtom p) p).mpr ⟨rfl, fixed⟩
  rw [empty] at fixedMember
  exact Finset.notMem_empty p fixedMember

/-- The original two-mark source region supplies the first anchor. -/
theorem p1218_stageFive_region_anchor
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) {S A : Finset M.Atom}
    (inside : A ⊆ S) (noTop : M.NoCTopFixedEndIn S S)
    (noTwo : ∀ a ∈ S, M.degreeIn S a ≠ 2)
    (closed : ∀ x ∈ A, ∀ y ∈ S, M.proposition1218LiveParent S x y → y ∈ A)
    (twoMarks : (A ∩ M.proposition1218StageTwoDegreeThree S S).card = 2) :
    ∃ n : M.Atom, n ∈ A ∧ M.degreeIn S n = 3 ∧
      M.IsLowestIn (A ∩ M.proposition1218StageTwoDegreeThree S S) n ∧
      n ∈ M.proposition1218StageFiveLiveFocus S n ∧
      M.proposition1218StageFiveLiveFocus S n ⊆ A ∧
      (∀ m ∈ M.proposition1218StageFiveLiveFocus S n \ {n}, M.degreeIn S m = 4) ∧
      M.NoCBottomFixedEndIn S (M.proposition1218StageFiveLiveFocus S n \ {n}) ∧
      M.NoCTopFixedEndIn S (S \ (M.proposition1218StageFiveLiveFocus S n \ {n})) := by
  have nonempty : (A ∩ M.proposition1218StageTwoDegreeThree S S).Nonempty := by
    apply Finset.card_pos.mp
    rw [twoMarks]
    decide
  exact p1218_stageFive_next_anchor path acyclic regular top bottom inside noTop noTwo closed nonempty

end Boltzmann.Molecule.RawIncidence
