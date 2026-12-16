module

public import Boltzmann.Molecule.Section14RootCenteredTest
public import Boltzmann.Molecule.Section14RootSourceShift
public import Boltzmann.Molecule.Section14RetainedPhaseShift

/-!
# The SAME root-centered test in the original profile and retained sources

The actual source covariance evaluates the root-centered test on both
sides of the original common-profile limit. The supplied root value is
arbitrary. The coefficient is the same root bump, and the full original Q
is retained. These are the two fiber identities required to localize the
joint limit before (14.28)/P6.1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14RootCenteredPairings

open Classical MeasureTheory
open Section14RootPhaseShift Section14RootSourceShift Section14RootCenteredTest
open ActualProfileCutTree ActualTerminalClassStarSource RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

/-- The actual retained kernel evaluates the centered full test at every
constant supplied root tuple, using its OWN every-input readback. -/
theorem lintegral_centered_retained {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (root : FixedTopEdge M) (target phase : PhasePoint d)
    (bump : PhasePoint d → ℝ) (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
    (hbump : Continuous bump) (hQ : Continuous Q) (bumpNonnegative : ∀ z, 0 ≤ bump z) :
    (∫⁻ state, ENNReal.ofReal (rootCenteredTest root.val.val target bump Q state)
      ∂retainedFixedTopKernel schedule path presentations epsilon (fun _ => phase)) =
      ENNReal.ofReal (bump phase) *
        ∫⁻ state, ENNReal.ofReal (Q state)
          ∂retainedFixedTopKernel schedule path presentations epsilon (fun _ => target) := by
  have shift := section14_retainedFixedTopKernel_phaseShift schedule path presentations epsilon
    (phase - target) (fun _ => target)
  have boundary : (fun _ : FixedTopEdge M => target + (phase - target)) = fun _ => phase := by
    funext edge
    abel
  change (retainedFixedTopKernel schedule path presentations epsilon (fun _ => target)).map
      (stateShift (phase - target)) =
    retainedFixedTopKernel schedule path presentations epsilon
      (fun _ => target + (phase - target)) at shift
  rw [boundary] at shift
  rw [← shift, lintegral_map
    (continuous_rootCenteredTest root.val.val target bump Q hbump hQ).measurable.ennreal_ofReal
    (show Measurable (stateShift (phase - target) :
      Definition73AllEdgeRealAssociatedVariables d M → _) from
        (stateShiftHomeomorph (phase - target)).measurable),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [retainedFixedTopKernel_ae_readback schedule path presentations epsilon
    (fun _ => target)] with state readback
  have atRoot : state.1 root.val.val = target := congrFun readback root
  rw [rootCenteredTest_on_shift _ _ _ _ _ _ atRoot,
    show target + (phase - target) = phase by abel,
    ENNReal.ofReal_mul (bumpNonnegative phase)]

/-- The literal mixed-tree ordinary profile source has the identical
bump coefficient and the SAME complete test at the supplied target root. -/
theorem lintegral_centered_profile {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (d : ℕ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (measurableProfiles : ∀ atom, Measurable (profiles atom))
    (root : Definition73FixedEdge data.incidence) (target phase : PhasePoint d)
    (bump : PhasePoint d → ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hbump : Continuous bump) (hQ : Continuous Q) (bumpNonnegative : ∀ z, 0 ≤ bump z) :
    let mu := (rootBlockMeasure tree d).prod
      (volume : Measure (Definition73RealAtomTimes data.incidence))
    let state := fun value (input : RootBlocks tree d ×
        Definition73RealAtomTimes data.incidence) =>
      (allEdgeReader tree d (fun _ => value) (rootBlockReader tree d input.1), input.2)
    (∫⁻ input, definition73AllEdgeProfileFluxProduct presentations epsilon profiles (state phase input) *
      ENNReal.ofReal (rootCenteredTest root.val target bump Q (state phase input)) ∂mu) =
      ENNReal.ofReal (bump phase) *
        ∫⁻ input, definition73AllEdgeProfileFluxProduct presentations epsilon profiles
          (state target input) * ENNReal.ofReal (Q (state target input)) ∂mu := by
  intro mu state
  have shift := lintegral_profile_source_shift tree d presentations epsilon profiles measurableProfiles
    (phase - target) (fun _ => target)
    (fun state => ENNReal.ofReal (rootCenteredTest root.val target bump Q state))
    (continuous_rootCenteredTest root.val target bump Q hbump hQ).measurable.ennreal_ofReal
  have boundary : (fun _ : Definition73FixedEdge data.incidence => target + (phase - target)) =
      fun _ => phase := by funext edge; abel
  dsimp only at shift
  rw [boundary] at shift
  refine shift.trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro input
  have atRoot : (state target input).1 root.val = target :=
    allEdgeReader_fixed tree d (fun _ => target) (rootBlockReader tree d input.1) root
  rw [rootCenteredTest_on_shift _ _ _ _ _ _ atRoot,
    show target + (phase - target) = phase by abel,
    ENNReal.ofReal_mul (bumpNonnegative phase)]
  exact mul_left_comm _ _ _

end
end Boltzmann.Molecule.Section14RootCenteredPairings
