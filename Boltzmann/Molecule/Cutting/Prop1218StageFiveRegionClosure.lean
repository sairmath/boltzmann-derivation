module

public import Boltzmann.Molecule.Cutting.Prop1218StageFiveGoodClosure
public import Boltzmann.Molecule.Cutting.Prop1218RegionActionBarrier

/-!
# The exact original good closure removed by the given upper region Run

The upper trace supplies its own action list and terminal geometry.
Original good-closure connectivity, its degree-four boundary and original
degree lower bounds confine every actual cut. Terminal upper absorption
gives the other inclusion, identifying the endpoint of that same Run.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The same recorded upper region Run removes exactly its original good
closure, before any current single-three component finishing. -/
theorem p1218_stageFive_regionRun_closure
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {S A : Finset M.Atom}
    (forest : M.IsForestIn hbond S) (inside : A ⊆ S) (nonempty : A.Nonempty)
    (connected : ∀ x y : M.AtomIn A, M.PostCutSameComponentWithin S A x y)
    (noTop : M.NoCTopFixedEndIn S S) (terminal : ∀ a ∈ S, M.degreeIn S a ≠ 2)
    (R : M.proposition1217Run) (start : R.start = S)
    (trace : M.proposition1218StageFiveRegionTrace S A S R.steps R.remaining)
    (exhausted : A ∩ R.remaining = ∅) :
    R.remaining = S \ M.proposition1218StageTwoGoodClosure S S A ∧
      (∀ sa ∈ R.steps, sa.2 ⊆ M.proposition1218StageTwoGoodClosure S S A) ∧
      M.NoCTopFixedEndIn R.remaining R.remaining ∧
      (∀ a ∈ R.remaining, M.degreeIn R.remaining a ≠ 2) := by
  classical
  let K := M.proposition1218StageTwoGoodClosure S S A
  let U : M.proposition1217UD := ⟨S, ∅, S, Finset.empty_union S, Finset.disjoint_empty_left S⟩
  have noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b := by
    intro _ _ b empty
    exact False.elim (Finset.notMem_empty b empty)
  obtain ⟨actions, subset, finalNoTop⟩ := p1218_stageFive_regionTrace_actions
    path acyclic regular top bottom noTwo trace noTop
  have finalTerminal := p1218_stageFive_regionTrace_terminal trace terminal
  have closureSubset : K ⊆ S := p1218_goodClosure_subset inside
  have closureNonempty : K.Nonempty := p1218_goodClosure_nonempty nonempty
  have closureConnected : ∀ x y : M.AtomIn K,
      M.proposition1218SameOvComponentWithin S K x y :=
    p1218_goodClosure_connected path connected
  have boundaryFour : ∀ q ∈ M.proposition1218StageTwoOvBoundary S S K,
      M.degreeIn S q = 4 := fun _ member => p1218_stageFive_goodClosure_boundary_four
    path acyclic regular top bottom noTop terminal member
  have oldThree : ∀ q ∈ S, 3 ≤ M.degreeIn S q := by
    intro q member
    have degree := p1218_stageFive_terminal_degrees path acyclic regular top bottom
      noTop terminal member
    omega
  obtain ⟨cuts, keep⟩ := p1218_regionRun_barrier path acyclic regular noTwo hbond
    (U := U) forest noReverse closureSubset closureNonempty closureConnected boundaryFour
    oldThree (p1218_subset_goodClosure S S A) R start actions
  have absorbed : K ∩ R.remaining = ∅ := p1218_stageFive_goodClosure_absorbed
    path acyclic regular top bottom subset exhausted finalNoTop finalTerminal
  refine ⟨Finset.Subset.antisymm ?_ keep, cuts, finalNoTop, finalTerminal⟩
  intro a member
  refine Finset.mem_sdiff.mpr ⟨subset member, ?_⟩
  intro inClosure
  have impossible := Finset.mem_inter.mpr ⟨inClosure, member⟩
  rw [absorbed] at impossible
  exact Finset.notMem_empty a impossible

end Boltzmann.Molecule.RawIncidence
