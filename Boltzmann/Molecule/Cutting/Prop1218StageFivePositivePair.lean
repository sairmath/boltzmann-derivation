module

public import Boltzmann.Molecule.Cutting.Prop1218StageFiveRegionActions
public import Boltzmann.Molecule.Cutting.Prop1218StageFiveRegionCycle
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoNoPair
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoRegionSigma

/-!
# A positive pair count in the same actual upper region cycle

At entry the connected two-mark region has signed census at most minus
one. If its actual upper trace had zero 33A pieces, its real negative pair
tests and terminal entry condition would force every cut to be a selected
degree-three singleton. The forest census could then only decrease, in
contradiction to its zero value on the actual exhausted region.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- An exhausted original two-mark region has a pair on its given upper Run. -/
theorem p1218_stageFive_region_positivePair
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {S A : Finset M.Atom}
    (forest : M.IsForestIn hbond A) (inside : A ⊆ S)
    (noTop : M.NoCTopFixedEndIn S S) (terminal : ∀ a ∈ S, M.degreeIn S a ≠ 2)
    (connected : ∀ x y : M.AtomIn A, M.PostCutSameComponentWithin S A x y)
    (marks : (A ∩ M.proposition1218StageTwoDegreeThree S S).card = 2)
    (R : M.proposition1217Run) (start : R.start = S)
    (trace : M.proposition1218StageFiveRegionTrace S A S R.steps R.remaining)
    (exhausted : A ∩ R.remaining = ∅) :
    1 ≤ R.thirtyThreeACount := by
  classical
  have degree : ∀ a ∈ A, M.degreeIn S a = 3 ∨ M.degreeIn S a = 4 :=
    fun a member => p1218_stageFive_terminal_degrees path acyclic regular top bottom
      noTop terminal (inside member)
  have marked : A.filter (fun a => M.degreeIn S a = 3) =
      A ∩ M.proposition1218StageTwoDegreeThree S S := by
    ext a
    constructor
    · intro member
      obtain ⟨inA, three⟩ := Finset.mem_filter.mp member
      exact Finset.mem_inter.mpr ⟨inA,
        (p1218_mem_stageTwoDegreeThree S S a).mpr ⟨inside inA, three⟩⟩
    · intro member
      obtain ⟨inA, three⟩ := Finset.mem_inter.mp member
      exact Finset.mem_filter.mpr
        ⟨inA, ((p1218_mem_stageTwoDegreeThree S S a).mp three).2⟩
  have two : (A.filter fun a => M.degreeIn S a = 3).card = 2 := by rw [marked, marks]
  have initial := p1218_regionSigma_entry_le hbond connected degree two
  have actions := (p1218_stageFive_regionTrace_actions path acyclic regular top bottom
    noTwo trace noTop).1
  by_contra notPositive
  have zero : R.thirtyThreeACount = 0 := by omega
  have ready : ∀ a ∈ S ∩ R.start, M.degreeIn R.start a ≠ 2 := by
    rw [start, Finset.inter_self]
    exact terminal
  have three := p1218_regionRun_noPair_three path acyclic regular noTwo R actions ready zero
  have monotone := p1218_regionSigma_run_le path regular hbond R forest three
  rw [exhausted, p1218_regionSigma_empty, start, Finset.inter_eq_left.mpr inside] at monotone
  omega

/-- The same complete region cycle has a pair; its actual component-finishing
suffix can only add outputs to the already positive prefix. -/
theorem p1218_stageFive_regionCycle_positivePair
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {S₀ H S T : Finset M.Atom}
    (forest : M.IsForestIn hbond S₀)
    (R : M.proposition1217Run)
    (trace : M.proposition1218StageFiveRegionCycleTrace S₀ H S R.steps T)
    (noTop : M.NoCTopFixedEndIn S S) (terminal : ∀ a ∈ S, M.degreeIn S a ≠ 2) :
    1 ≤ R.thirtyThreeACount := by
  classical
  generalize pieces : R.steps = steps at trace
  cases trace with
  | @mk A a P Q subset _ region connected _ marks pStart phases exhausted _ _ _ =>
      have inside : A ⊆ S := region.trans (p1218_lowerComponent_subset S S a)
      have regionForest : M.IsForestIn hbond A :=
        M.opt1_isForestIn_of_subset hbond (inside.trans subset) forest
      have positive := p1218_stageFive_region_positivePair path acyclic regular top bottom
        noTwo hbond regionForest inside noTop terminal connected marks P pStart phases exhausted
      unfold proposition1217Run.thirtyThreeACount
      rw [pieces, List.countP_append]
      exact positive.trans (Nat.le_add_right _ _)

end Boltzmann.Molecule.RawIncidence
