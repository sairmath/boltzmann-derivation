module

public import Boltzmann.Molecule.Section14RootPhaseShift

/-!
# Compact tests for the actual single-root localization

To use the existing original joint profile limit at a prescribed root,
recenter the SAME complete test Q at that root and multiply by a compact
root bump. Compact support follows from a compact image of the supports
of Q and the bump. The exact shifted-fiber identity retains all original
phases and signed clocks. This is the test used before (14.28)/P6.1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14RootCenteredTest

open Classical Section14RootPhaseShift
noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- Center the entire original state at the supplied root, with a separate
compact bump in the original root phase. -/
def rootCenteredTest (root : M.Edge) (target : PhasePoint d)
    (bump : PhasePoint d → ℝ) (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M) : ℝ :=
  bump (state.1 root) * Q (stateShift (target - state.1 root) state)

theorem continuous_rootCenteredTest (root : M.Edge) (target : PhasePoint d)
    (bump : PhasePoint d → ℝ) (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
    (hbump : Continuous bump) (hQ : Continuous Q) :
    Continuous (rootCenteredTest root target bump Q) := by
  unfold rootCenteredTest stateShift
  fun_prop

/-- The recentered joint test is compact even though recentering alone
does not give a proper map on the complete original state. -/
theorem hasCompactSupport_rootCenteredTest (root : M.Edge) (target : PhasePoint d)
    (bump : PhasePoint d → ℝ) (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
    (hbump : HasCompactSupport bump) (hQ : HasCompactSupport Q) :
    HasCompactSupport (rootCenteredTest root target bump Q) := by
  let restore := fun input : Definition73AllEdgeRealAssociatedVariables d M × PhasePoint d =>
    stateShift (input.2 - target) input.1
  have continuousRestore : Continuous restore := by
    unfold restore stateShift
    fun_prop
  have compactImage := (hQ.prod hbump).image continuousRestore
  apply HasCompactSupport.of_support_subset_isCompact compactImage
  intro state member
  have nonzero : bump (state.1 root) * Q (stateShift (target - state.1 root) state) ≠ 0 := member
  have bumpNonzero := (mul_ne_zero_iff.mp nonzero).1
  have testNonzero := (mul_ne_zero_iff.mp nonzero).2
  refine ⟨(stateShift (target - state.1 root) state, state.1 root),
    ⟨subset_tsupport Q testNonzero, subset_tsupport bump bumpNonzero⟩, ?_⟩
  change stateShift (state.1 root - target) (stateShift (target - state.1 root) state) = state
  simpa only [neg_sub] using stateShift_neg (target - state.1 root) state

/-- On the actual root fiber, shifting the source only changes the bump;
the entire original Q is recovered pointwise. -/
theorem rootCenteredTest_on_shift (root : M.Edge) (target offset : PhasePoint d)
    (bump : PhasePoint d → ℝ) (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M) (readback : state.1 root = target) :
    rootCenteredTest root target bump Q (stateShift offset state) =
      bump (target + offset) * Q state := by
  change bump (state.1 root + offset) *
      Q (stateShift (target - (state.1 root + offset)) (stateShift offset state)) = _
  rw [readback, show target - (target + offset) = -offset by abel, stateShift_neg]

theorem nonnegative_rootCenteredTest (root : M.Edge) (target : PhasePoint d)
    (bump : PhasePoint d → ℝ) (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
    (hbump : ∀ phase, 0 ≤ bump phase) (hQ : ∀ state, 0 ≤ Q state)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    0 ≤ rootCenteredTest root target bump Q state :=
  mul_nonneg (hbump _) (hQ _)

end
end Boltzmann.Molecule.Section14RootCenteredTest
