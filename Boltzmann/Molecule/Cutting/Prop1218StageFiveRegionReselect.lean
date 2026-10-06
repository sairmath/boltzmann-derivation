module

public import Boltzmann.Molecule.Cutting.Prop1218StageFiveSingleComponents
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoSurvivorMarks

/-!
# Reselect a two-mark region in the fixed original upper hull

Every original seed has degree three. A full surviving component would
retain an original seed from its old whole component, contradicting degree
monotonicity. Terminal no-C-top geometry therefore supplies a current
three-degree atom. Once single-three components have been removed, at least
two marks remain in each surviving selected component, enabling selection.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Current whole components stay in the original hull of their anchors. -/
theorem p1218_stageFive_currentComponent_subset_hull
    {S₀ S X : Finset M.Atom} (subset : S ⊆ S₀) {a : M.Atom}
    (member : a ∈ M.proposition1218StageTwoComponentHull S₀ S₀ X) :
    M.proposition1218StageTwoLowerComponent S S a ⊆
      M.proposition1218StageTwoComponentHull S₀ S₀ X :=
  (p1218_lowerComponent_mono subset subset a).trans
    (p1218_lowerComponent_subset_componentHull member)

/-- A surviving component in the original marked hull still has a current
mark; the original marked atom itself need not survive. -/
theorem p1218_stageFive_survivor_mark
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) {S₀ S X : Finset M.Atom}
    (originalMarks : ∀ b ∈ X, M.degreeIn S₀ b = 3) (subset : S ⊆ S₀)
    (noTop : M.NoCTopFixedEndIn S S) (terminal : ∀ b ∈ S, M.degreeIn S b ≠ 2)
    {a : M.Atom} (member : a ∈ M.proposition1218StageTwoComponentHull S₀ S₀ X ∩ S) :
    ∃ b ∈ M.proposition1218StageTwoLowerComponent S S a, M.degreeIn S b = 3 := by
  classical
  obtain ⟨inHull, alive⟩ := Finset.mem_inter.mp member
  obtain ⟨b, seed, same⟩ := Finset.mem_biUnion.mp inHull
  have oldMark : ∃ b ∈ M.proposition1218StageTwoLowerComponent S₀ S₀ a,
      M.degreeIn S₀ b = 3 :=
    ⟨b, (p1218_mem_lowerComponent_comm S₀ S₀ a b).mpr same, originalMarks b seed⟩
  have nonfull := p1218_currentComponent_not_full_of_original_mark path regular top bottom
    subset (Finset.mem_inter.mpr ⟨subset alive, alive⟩) oldMark
  rw [Finset.inter_eq_right.mpr subset] at nonfull
  by_contra absent
  apply nonfull
  intro c inComponent
  have live : c ∈ S := p1218_lowerComponent_subset S S a inComponent
  rcases p1218_stageFive_terminal_degrees path acyclic regular top bottom noTop terminal live
    with three | four
  · exact False.elim (absent ⟨c, inComponent, three⟩)
  · exact four

/-- The current no-single condition upgrades a surviving mark to two, and
the actual selector produces a new child-closed two-mark region within the
same fixed original hull. No current region certificate is an input. -/
theorem proposition1218_stageFive_next_region_exists
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) {S₀ S X : Finset M.Atom}
    (originalMarks : ∀ b ∈ X, M.degreeIn S₀ b = 3) (subset : S ⊆ S₀)
    (noTop : M.NoCTopFixedEndIn S S) (terminal : ∀ b ∈ S, M.degreeIn S b ≠ 2)
    (noSingle : M.proposition1218StageTwoNoSingleComponents S S
      (M.proposition1218StageTwoComponentHull S₀ S₀ X))
    (survives : (M.proposition1218StageTwoComponentHull S₀ S₀ X ∩ S).Nonempty) :
    ∃ (a : M.Atom) (A : Finset M.Atom),
      a ∈ M.proposition1218StageTwoComponentHull S₀ S₀ X ∩ S ∧
      A ⊆ M.proposition1218StageTwoLowerComponent S S a ∧
      A ⊆ M.proposition1218StageTwoComponentHull S₀ S₀ X ∩ S ∧
      (∀ x y : M.AtomIn A, M.PostCutSameComponentWithin S A x y) ∧
      (∀ x ∈ A, ∀ y ∈ S, M.proposition1218LiveParent S x y → y ∈ A) ∧
      (A ∩ M.proposition1218StageTwoDegreeThree S S).card = 2 := by
  classical
  obtain ⟨a, member⟩ := survives
  let C := M.proposition1218StageTwoLowerComponent S S a
  have inside : C ⊆ S := p1218_lowerComponent_subset S S a
  obtain ⟨b, inC, degree⟩ := p1218_stageFive_survivor_mark path acyclic regular top bottom
    originalMarks subset noTop terminal member
  have positive : 0 < (C ∩ M.proposition1218StageTwoDegreeThree S S).card :=
    Finset.card_pos.mpr ⟨b, Finset.mem_inter.mpr ⟨inC,
      (p1218_mem_stageTwoDegreeThree S S b).mpr ⟨inside inC, degree⟩⟩⟩
  have marks : M.proposition1218StageTwoDegreeThree S C =
      C ∩ M.proposition1218StageTwoDegreeThree S S := by
    ext c
    simp only [p1218_mem_stageTwoDegreeThree, Finset.mem_inter]
    exact ⟨fun h => ⟨h.1, inside h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  have notOne : (M.proposition1218StageTwoDegreeThree S C).card ≠ 1 := noSingle a member
  rw [marks] at notOne
  have two : 2 ≤ (C ∩ M.proposition1218StageTwoDegreeThree S S).card := by omega
  obtain ⟨A, inComponent, connected, closed, twoMarks⟩ :=
    p1218_stageFive_component_select path acyclic regular top bottom noTop
      (Finset.mem_inter.mp member).2 two
  refine ⟨a, A, member, inComponent, ?_, connected, closed, twoMarks⟩
  intro c inA
  exact Finset.mem_inter.mpr
    ⟨p1218_stageFive_currentComponent_subset_hull subset (Finset.mem_inter.mp member).1
      (inComponent inA), inside (inComponent inA)⟩

end Boltzmann.Molecule.RawIncidence
