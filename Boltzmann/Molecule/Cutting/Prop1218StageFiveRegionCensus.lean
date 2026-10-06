module

public import Boltzmann.Molecule.Cutting.Prop1218StageFiveRegionRestoration
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoRestoredSigma
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoEndpointSigma

/-!
# The exact census on the same upper two-mark region Run

Restoring the original exterior converts each actual action into its exact
signed sigma change. The original connected region has two degree-three
atoms and otherwise degree four, so its signed endpoint difference is two.
Consequently the actual Two pieces in A plus the actual internal 33A pieces
in A number exactly one on this same recorded execution.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The upper trace derives the exact actual Two/internal-pair census. -/
theorem p1218_stageFive_regionRun_census
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {S A : Finset M.Atom}
    (forest : M.IsForestIn hbond S) (inside : A ⊆ S)
    (connected : ∀ x y : M.AtomIn A, M.PostCutSameComponentWithin S A x y)
    (noTop : M.NoCTopFixedEndIn S S) (terminal : ∀ a ∈ S, M.degreeIn S a ≠ 2)
    (R : M.proposition1217Run) (start : R.start = S)
    (trace : M.proposition1218StageFiveRegionTrace S A S R.steps R.remaining)
    (exhausted : A ∩ R.remaining = ∅) :
    M.sigmaTwo (S \ A) - M.sigmaTwo S =
      2 * ((M.proposition1218StageTwoRegionTwoCount A R +
        M.proposition1218StageTwoInternalPairCount A R : ℕ) : ℤ) := by
  have actions := (p1218_stageFive_regionTrace_actions path acyclic regular top bottom
    noTwo trace noTop).1
  have increment (sa : Finset M.Atom × Finset M.Atom) (member : sa ∈ R.steps) :=
    p1218_regionAction_restored_sigma path acyclic regular noTwo
      (p1218_stageFive_region_record_restored path acyclic regular top bottom noTwo
        hbond forest inside connected noTop terminal R start trace member).1
      (actions sa member)
  have census := p1218_regionChain_restored_sigma S A R.steps R.start R.chain R.head increment
  change M.sigmaTwo (M.proposition1218StageTwoRestoredState S A R.remaining) =
    M.sigmaTwo (M.proposition1218StageTwoRestoredState S A R.start) + _ at census
  rw [start, p1218_restoredState_start] at census
  simp only [proposition1218StageTwoRestoredState, exhausted, Finset.union_empty] at census
  unfold proposition1218StageTwoRegionTwoCount proposition1218StageTwoInternalPairCount
  omega

/-- Original upper terminal degrees and two marks give signed endpoint
difference two, computed directly in the original whole state. -/
theorem p1218_stageFive_region_endpoint_sigmaTwo
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {S A : Finset M.Atom}
    (forest : M.IsForestIn hbond S) (inside : A ⊆ S)
    (connected : ∀ x y : M.AtomIn A, M.PostCutSameComponentWithin S A x y)
    (marks : (A ∩ M.proposition1218StageTwoDegreeThree S S).card = 2)
    (noTop : M.NoCTopFixedEndIn S S) (terminal : ∀ a ∈ S, M.degreeIn S a ≠ 2) :
    M.sigmaTwo (S \ A) - M.sigmaTwo S = 2 := by
  classical
  have degree : ∀ a ∈ A, M.degreeIn S a = 3 ∨ M.degreeIn S a = 4 :=
    fun _ member => p1218_stageFive_terminal_degrees path acyclic regular top bottom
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
      exact Finset.mem_filter.mpr ⟨inA, ((p1218_mem_stageTwoDegreeThree S S a).mp three).2⟩
  have pointwise (a : M.Atom) (member : a ∈ A) :
      (M.degreeIn S a : ℤ) + (if M.degreeIn S a = 3 then 1 else 0) = 4 := by
    rcases degree a member with three | four
    · simp [three]
    · simp [four]
  have degrees : (∑ a ∈ A, (M.degreeIn S a : ℤ)) +
      ((A.filter fun a => M.degreeIn S a = 3).card : ℤ) = 4 * (A.card : ℤ) := by
    calc
      _ = ∑ a ∈ A, ((M.degreeIn S a : ℤ) + (if M.degreeIn S a = 3 then 1 else 0)) := by
        rw [Finset.sum_add_distrib, Finset.sum_boole]
      _ = ∑ _a ∈ A, (4 : ℤ) := Finset.sum_congr rfl pointwise
      _ = _ := by simp [mul_comm]
  rw [marked, marks] at degrees
  have markedNonempty : (A ∩ M.proposition1218StageTwoDegreeThree S S).Nonempty := by
    apply Finset.card_pos.mp
    rw [marks]
    decide
  obtain ⟨a, member⟩ := markedNonempty
  have nonempty : A.Nonempty := ⟨a, (Finset.mem_inter.mp member).1⟩
  let U : M.proposition1217UD := ⟨S, ∅, S, Finset.empty_union S, Finset.disjoint_empty_left S⟩
  have noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b := by
    intro _ _ b empty
    exact False.elim (Finset.notMem_empty b empty)
  have ovConnected : ∀ x y : M.AtomIn A,
      M.proposition1218SameOvComponentWithin S A x y :=
    fun x y => p1218_postCutSameComponent_ovConnected path (connected x y)
  have endpoint := p1218_connected_endpoint_sigmaTwo path acyclic regular noTwo hbond
    (U := U) forest noReverse inside nonempty ovConnected
  change M.sigmaTwo (S \ A) - M.sigmaTwo S =
    8 * (A.card : ℤ) - 2 * (∑ a ∈ A, (M.degreeIn S a : ℤ)) - 2 at endpoint
  omega

/-- Exactly one actual Two-in-A or internal 33A occurs in the same prefix. -/
theorem p1218_stageFive_region_twoPair_budget
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {S A : Finset M.Atom}
    (forest : M.IsForestIn hbond S) (inside : A ⊆ S)
    (connected : ∀ x y : M.AtomIn A, M.PostCutSameComponentWithin S A x y)
    (marks : (A ∩ M.proposition1218StageTwoDegreeThree S S).card = 2)
    (noTop : M.NoCTopFixedEndIn S S) (terminal : ∀ a ∈ S, M.degreeIn S a ≠ 2)
    (R : M.proposition1217Run) (start : R.start = S)
    (trace : M.proposition1218StageFiveRegionTrace S A S R.steps R.remaining)
    (exhausted : A ∩ R.remaining = ∅) :
    M.proposition1218StageTwoRegionTwoCount A R +
      M.proposition1218StageTwoInternalPairCount A R = 1 := by
  have census := p1218_stageFive_regionRun_census path acyclic regular top bottom noTwo
    hbond forest inside connected noTop terminal R start trace exhausted
  have endpoint := p1218_stageFive_region_endpoint_sigmaTwo path acyclic regular top bottom
    noTwo hbond forest inside connected marks noTop terminal
  omega

end Boltzmann.Molecule.RawIncidence
