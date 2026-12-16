module

public import Boltzmann.Molecule.Cutting.Prop1218StageFiveRegionActions
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoRegionRestoration

/-!
# Original exterior restoration along the given upper region Run

The upper trace supplies its real actions. The direction-independent
first-touch theorem then identifies every intactness test meeting A with
the test after restoring the original exterior. The literal recorded
pre-state consequently has the same region port forms and region degrees.
No restored state is asserted to be another valid cutting execution.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Every literal prefix keeps the same intactness tests on the original
region when its original exterior is restored for the census. -/
theorem p1218_stageFive_region_prefix_restored_intact
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {S A : Finset M.Atom}
    (forest : M.IsForestIn hbond S) (inside : A ⊆ S)
    (connected : ∀ x y : M.AtomIn A, M.PostCutSameComponentWithin S A x y)
    (noTop : M.NoCTopFixedEndIn S S) (terminal : ∀ a ∈ S, M.degreeIn S a ≠ 2)
    (R : M.proposition1217Run) (start : R.start = S)
    (trace : M.proposition1218StageFiveRegionTrace S A S R.steps R.remaining)
    {before after : List (Finset M.Atom × Finset M.Atom)}
    (pieces : R.steps = before ++ after) {e : M.Edge}
    (meets : ∃ a ∈ A, a ∈ M.segmentAtoms e) :
    M.SegmentIntact (M.proposition1217Remaining R.start before) e ↔
      M.SegmentIntact (M.proposition1218StageTwoRestoredState S A
        (M.proposition1217Remaining R.start before)) e := by
  classical
  let U : M.proposition1217UD := ⟨S, ∅, S, Finset.empty_union S, Finset.disjoint_empty_left S⟩
  have noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b := by
    intro _ _ b empty
    exact False.elim (Finset.notMem_empty b empty)
  have ovConnected : ∀ x y : M.AtomIn A,
      M.proposition1218SameOvComponentWithin S A x y :=
    fun x y => p1218_postCutSameComponent_ovConnected path (connected x y)
  have actions := (p1218_stageFive_regionTrace_actions path acyclic regular top bottom
    noTwo trace noTop).1
  exact p1218_region_prefix_restored_intact path regular noTwo hbond (U := U)
    forest noReverse inside ovConnected terminal R start actions pieces meets

/-- The original recorded pre-state and its restored census state agree
on every region segment, port decoration and whole-state degree. -/
theorem p1218_stageFive_region_record_restored
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {S A : Finset M.Atom}
    (forest : M.IsForestIn hbond S) (inside : A ⊆ S)
    (connected : ∀ x y : M.AtomIn A, M.PostCutSameComponentWithin S A x y)
    (noTop : M.NoCTopFixedEndIn S S) (terminal : ∀ a ∈ S, M.degreeIn S a ≠ 2)
    (R : M.proposition1217Run) (start : R.start = S)
    (trace : M.proposition1218StageFiveRegionTrace S A S R.steps R.remaining)
    {sa : Finset M.Atom × Finset M.Atom} (member : sa ∈ R.steps) :
    (∀ e, (∃ a ∈ A, a ∈ M.segmentAtoms e) →
      (M.SegmentIntact sa.1 e ↔
        M.SegmentIntact (M.proposition1218StageTwoRestoredState S A sa.1) e)) ∧
      (∀ p : M.Port, M.portAtom p ∈ A → M.portForm sa.1 p =
        M.portForm (M.proposition1218StageTwoRestoredState S A sa.1) p) ∧
      (∀ a ∈ A, M.degreeIn sa.1 a =
        M.degreeIn (M.proposition1218StageTwoRestoredState S A sa.1) a) := by
  obtain ⟨before, after, pieces⟩ := List.mem_iff_append.mp member
  have state := p1218_run_record_state R pieces
  have agree : ∀ e, (∃ a ∈ A, a ∈ M.segmentAtoms e) →
      (M.SegmentIntact sa.1 e ↔
        M.SegmentIntact (M.proposition1218StageTwoRestoredState S A sa.1) e) := by
    intro e meets
    rw [state]
    exact p1218_stageFive_region_prefix_restored_intact path acyclic regular top bottom
      noTwo hbond forest inside connected noTop terminal R start trace pieces meets
  exact ⟨agree, fun _ inA => p1218_region_portForm_eq_of_intact_iff agree inA,
    fun _ inA => p1218_region_degree_eq_of_intact_iff agree inA⟩

end Boltzmann.Molecule.RawIncidence
