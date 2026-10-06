module

public import Boltzmann.Molecule.Cutting.Prop1218StageFiveRegionActions
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoGoodClosure

/-!
# Upper terminal cleanup absorbs the same original marked closure

The good closure is the original region together with the original marked
ov-components meeting it or adjacent to it. Its definition is independent
of cut direction. Global upper no-C-top and completed cleanup supply the
terminal degree bound used to propagate deletion along old marked paths.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Every original atom just outside the marked closure has degree four. -/
theorem p1218_stageFive_goodClosure_boundary_four
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {S A : Finset M.Atom} (noTop : M.NoCTopFixedEndIn S S)
    (terminal : ∀ a ∈ S, M.degreeIn S a ≠ 2) {q : M.Atom}
    (member : q ∈ M.proposition1218StageTwoOvBoundary S S
      (M.proposition1218StageTwoGoodClosure S S A)) : M.degreeIn S q = 4 := by
  have alive := (Finset.mem_sdiff.mp (p1218_stageTwoOvBoundary_subset S S _ member)).1
  have degree := p1218_stageFive_terminal_degrees path acyclic regular top bottom
    noTop terminal alive
  have notThree := p1218_goodClosure_boundary_not_three member
  omega

/-- An old three-degree atom cannot survive a broken adjacent old segment
at a terminal upper state. This uses no lower no-bottom assumption. -/
theorem p1218_stageFive_old_three_removed_of_neighbour
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {S T : Finset M.Atom} (subset : T ⊆ S)
    (noTop : M.NoCTopFixedEndIn T T) (terminal : ∀ a ∈ T, M.degreeIn T a ≠ 2)
    {q r : M.Atom} (three : M.degreeIn S q = 3)
    (adjacent : M.proposition1218OvAdjacentIn S q r) (removed : r ∉ T) : q ∉ T := by
  classical
  intro alive
  obtain ⟨e, intact, onQ, onR⟩ := p1218_boundary_ovAdjacent_segment adjacent
  have broken : ¬ M.SegmentIntact T e := fun after => removed (after onR)
  have fixed := M.r106_newlyFixedPortsAt_nonempty_of_segment_broken
    path regular intact broken onQ alive
  have positive := Finset.card_pos.mpr fixed
  have law := M.degreeIn_add_card_newlyFixedPortsAt path regular subset alive
  have finalDegree := p1218_stageFive_terminal_degrees path acyclic regular top bottom
    noTop terminal alive
  omega

/-- Removal propagates along the original marked path, with all degrees
tested in its original state and only survival tested at the terminal state. -/
theorem p1218_stageFive_old_three_component_removed_iff
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {S T : Finset M.Atom} (subset : T ⊆ S)
    (noTop : M.NoCTopFixedEndIn T T) (terminal : ∀ a ∈ T, M.degreeIn T a ≠ 2)
    {x y : M.AtomIn (M.proposition1218StageTwoDegreeThree S S)}
    (same : M.proposition1218SameOvComponentWithin S
      (M.proposition1218StageTwoDegreeThree S S) x y) :
    (x.1 ∉ T ↔ y.1 ∉ T) := by
  induction same with
  | rel x y adjacent =>
      have hx := (p1218_mem_stageTwoDegreeThree S S x.1).mp x.2
      have hy := (p1218_mem_stageTwoDegreeThree S S y.1).mp y.2
      exact ⟨fun removed => p1218_stageFive_old_three_removed_of_neighbour path acyclic
        regular top bottom subset noTop terminal hy.2 adjacent.symm removed,
        fun removed => p1218_stageFive_old_three_removed_of_neighbour path acyclic
          regular top bottom subset noTop terminal hx.2 adjacent removed⟩
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ihLeft ihRight => exact ihLeft.trans ihRight

/-- Exhausting A with terminal upper cleanup absorbs its whole original
marked closure. This is a geometric conclusion about the actual remainder. -/
theorem p1218_stageFive_goodClosure_absorbed
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {S A T : Finset M.Atom} (subset : T ⊆ S) (removed : A ∩ T = ∅)
    (noTop : M.NoCTopFixedEndIn T T) (terminal : ∀ a ∈ T, M.degreeIn T a ≠ 2) :
    M.proposition1218StageTwoGoodClosure S S A ∩ T = ∅ := by
  classical
  have regionRemoved {a : M.Atom} (member : a ∈ A) : a ∉ T := by
    intro alive
    have impossible := Finset.mem_inter.mpr ⟨member, alive⟩
    rw [removed] at impossible
    exact Finset.notMem_empty a impossible
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q member
  obtain ⟨inClosure, alive⟩ := Finset.mem_inter.mp member
  rcases Finset.mem_union.mp inClosure with inside | hull
  · exact regionRemoved inside alive
  · obtain ⟨_, g, seed, same⟩ := (p1218_mem_goodHull S S A q).mp hull
    have gRemoved : g.1 ∉ T := by
      rcases ((p1218_mem_goodSeed S S A g.1).mp seed).2 with inside | attachment
      · exact regionRemoved inside
      · obtain ⟨a, inA, adjacent⟩ := attachment
        have old := (p1218_mem_stageTwoDegreeThree S S g.1).mp g.2
        exact p1218_stageFive_old_three_removed_of_neighbour path acyclic regular top bottom
          subset noTop terminal old.2 adjacent (regionRemoved inA)
    exact ((p1218_stageFive_old_three_component_removed_iff path acyclic regular top bottom
      subset noTop terminal same).mpr gRemoved) alive

end Boltzmann.Molecule.RawIncidence
