module

public import Boltzmann.Molecule.Cutting.Prop1218StageFiveRegionClosure
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoCycleClosure

/-!
# Exact old and new marks at the actual upper region endpoint

The original good-closure boundary consists of degree-four atoms. The
whole-state boundary law therefore identifies the post-region marks as
precisely the old marks outside the closure and the new boundary atoms.
The source consumer applies this to the same actual upper region Run.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The original closure complement has exactly the old outside marks and
its new degree-three boundary atoms. -/
theorem p1218_stageFive_goodClosure_markedSet
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {S A : Finset M.Atom}
    (forest : M.IsForestIn hbond S) (inside : A ⊆ S) (nonempty : A.Nonempty)
    (connected : ∀ x y : M.AtomIn A, M.PostCutSameComponentWithin S A x y)
    (noTop : M.NoCTopFixedEndIn S S) (terminal : ∀ a ∈ S, M.degreeIn S a ≠ 2) :
    let B := M.proposition1218StageTwoGoodClosure S S A
    let Q := M.proposition1218StageTwoOvBoundary S S B
    M.proposition1218StageTwoDegreeThree (S \ B) (S \ B) =
      (M.proposition1218StageTwoDegreeThree S S \ B) ∪ Q ∧
      (∀ q ∈ Q, M.degreeIn S q = 4) ∧ (∀ q ∈ Q, M.degreeIn (S \ B) q = 3) := by
  classical
  let B := M.proposition1218StageTwoGoodClosure S S A
  let Q := M.proposition1218StageTwoOvBoundary S S B
  let U : M.proposition1217UD := ⟨S, ∅, S, Finset.empty_union S, Finset.disjoint_empty_left S⟩
  have noReverse : ∀ x ∈ U.lower, ∀ y ∈ U.upper, ¬ M.Parent x y := by
    intro _ _ y empty
    exact False.elim (Finset.notMem_empty y empty)
  have closureInside : B ⊆ S := p1218_goodClosure_subset inside
  have closureNonempty : B.Nonempty := p1218_goodClosure_nonempty nonempty
  have closureConnected : ∀ x y : M.AtomIn B,
      M.proposition1218SameOvComponentWithin S B x y := p1218_goodClosure_connected path connected
  have four : ∀ q ∈ Q, M.degreeIn S q = 4 := fun _ member =>
    p1218_stageFive_goodClosure_boundary_four path acyclic regular top bottom noTop terminal member
  have marked := p1218_boundary_degreeThree_eq_of_old_four path acyclic regular noTwo
    (U := U) forest noReverse closureInside closureNonempty closureConnected four
  refine ⟨marked, four, ?_⟩
  intro q member
  have mark : q ∈ M.proposition1218StageTwoDegreeThree (S \ B) (S \ B) := by
    rw [marked]
    exact Finset.mem_union_right _ member
  exact ((p1218_mem_stageTwoDegreeThree (S \ B) (S \ B) q).mp mark).2

/-- The same actual upper prefix has the exact marked set and boundary degrees. -/
theorem p1218_stageFive_regionRun_markedSet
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
    let B := M.proposition1218StageTwoGoodClosure S S A
    let Q := M.proposition1218StageTwoOvBoundary S S B
    M.proposition1218StageTwoDegreeThree R.remaining R.remaining =
      (M.proposition1218StageTwoDegreeThree S S \ B) ∪ Q ∧
      (∀ q ∈ Q, M.degreeIn S q = 4) ∧ (∀ q ∈ Q, M.degreeIn R.remaining q = 3) := by
  have endpoint := (p1218_stageFive_regionRun_closure path acyclic regular top bottom noTwo
    hbond forest inside nonempty connected noTop terminal R start trace exhausted).1
  dsimp only
  rw [endpoint]
  exact p1218_stageFive_goodClosure_markedSet path acyclic regular top bottom noTwo hbond
    forest inside nonempty connected noTop terminal

end Boltzmann.Molecule.RawIncidence
