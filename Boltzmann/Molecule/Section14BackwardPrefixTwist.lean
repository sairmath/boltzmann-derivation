module

public import Boltzmann.Molecule.Section14LastAtomSchedule
public import Boltzmann.Molecule.Definition73BackwardPrefixJoint

/-!
# Proposition 14.2: the actual backward prefix before the twist is unchanged

Use the same original atom schedule and branch presentations on the actual
C/O-twisted incidence. At every count before the selected atom, finite
recursion gives equality of the existing backward history kernels. Every
bottom phase, earlier output pair and signed time is retained. Equality
of a desired history kernel is proved, rather than supplied as a premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory BackwardPrefixSuccessor BackwardPrefixJoint

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- An actual reverse step at any other atom is literally unchanged. -/
theorem section14_backward_step_before_twist
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (current : M.Atom) (index : Fin M.atomCount)
    (different : schedule.atomAt index ≠ current) (epsilon : ℝ) :
    actualReverseLiveKernel (d := d) schedule path presentations index epsilon =
      actualReverseLiveKernel (schedule.section14Twist current)
        (M.section14TwistAt_linePath path current)
        (fun atom => (presentations atom).section14Twist current) index epsilon := by
  unfold actualReverseLiveKernel
  simp only [RawIncidence.Definition73AtomLinearization.section14Twist,
    RawIncidence.section14TwistAt, ite_eq_right different]
  rfl

/-- The entire actual earlier-history kernel agrees before the changed
atom is visited; all original history coordinates remain present. -/
theorem section14_backward_prefix_before_twist
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (current : M.Atom) (epsilon : ℝ) (count : ℕ) (hcount : count ≤ M.atomCount)
    (before : count ≤ (schedule.indexOf current).val) :
    backwardPrefixKernel (d := d) schedule path presentations epsilon count hcount =
      backwardPrefixKernel (schedule.section14Twist current)
        (M.section14TwistAt_linePath path current)
        (fun atom => (presentations atom).section14Twist current) epsilon count hcount := by
  revert hcount before
  induction count with
  | zero =>
      intro hcount _
      rfl
  | succ count ih =>
      intro hcount before
      let index : Fin M.atomCount := ⟨count, by omega⟩
      have different : schedule.atomAt index ≠ current := by
        intro same
        have indices := congrArg schedule.indexOf same
        rw [schedule.indexOf_atomAt] at indices
        have values := congrArg Fin.val indices
        dsimp only [index] at values
        omega
      have previous := ih (by omega) (by omega)
      rw [backwardPrefixKernel_succ, backwardPrefixKernel_succ, ← previous]
      unfold backwardPrefixSuccessor
      rw [section14_backward_step_before_twist schedule path presentations current
        index different epsilon]
      rfl

end

end Boltzmann.Molecule
