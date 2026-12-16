module

public import Boltzmann.Molecule.Section14TerminalTest
public import Boltzmann.Estimates.Prop1217ActualTerminalThreeMeasurableBound

/-!
# Native Three bounds for the actual Section 14 terminal tests

Use the existing terminal factory before the original input, outer
coordinates or fixed-root values. The current fiber test is constructed
from the same complete original case, with pointwise amplitude one and
its actual support. Its normalized native integral has the original
logarithmic bound at every supplied boundary. The readback to the original
observable is pointwise on the actual causal fixed fiber; no whole-source
cut composition is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14TerminalTest
open Classical MeasureTheory ProbabilityTheory HardSphere
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalBoundaryCausality
open scoped ENNReal
noncomputable section

/-- The existing native Three kernel bounds the constructed SAME-Q
terminal test, with its actual inherited fixed tuple kept explicitly. -/
theorem exists_terminal_three_test_bound
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (terminal : TerminalComponent tree)
    (shape : (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ) :
    let target := terminalData tree terminal
    let schedule := (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization
    ∃ presentations : target.incidence.Definition73AtomBranchPresentationFamily,
      ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
        ∃ source : Kernel (Definition73FixedPhaseConfiguration d target.incidence)
            (Definition73AllEdgeRealAssociatedVariables d target.incidence),
          IsSFiniteKernel source ∧
          (∀ T : Definition73FixedPhaseConfiguration d target.incidence ×
              Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
            Measurable T →
              (∫⁻ state, T (definition73RestrictFixedPhase d target.incidence state.1, state)
                ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
                ∫⁻ fixed, ∫⁻ state, T (fixed, state) ∂source fixed ∂volume) ∧
          ∀ (tau : PositiveLayerWidth),
            epsilon ≤ Real.exp (-(max 1
              (2 * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
                (Estimates.euclideanBallVolumeConstant d).toReal))) →
            ∀ (Cx Cv : ℝ) (centers : target.incidence.Edge → Position d)
              (fixed : Definition73FixedPhaseConfiguration d data.incidence)
              (inputs : ∀ part : TerminalComponent tree,
                Definition73RealAssociatedVariables d (terminalData tree part).incidence)
              (q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ),
              Measurable q → (∀ state, 0 ≤ q state ∧ |q state| ≤ 1) →
              (∀ state, q state ≠ 0 →
                let value := terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
                  (definition73RestrictStarPhase d data.incidence state.1, state.2) terminal
                value.2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
                ∀ edge, ‖(value.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
                  ‖(value.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) →
              ∃ test : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ,
                Measurable test ∧ (∀ state, 0 ≤ test state ∧ |test state| ≤ 1) ∧
                (∀ state, definition73RestrictFixedPhase d target.incidence state.1 =
                  terminalFixedParameters tree d fixed inputs terminal →
                    test state = q (reassemble tree d fixed inputs terminal state)) ∧
                ∀ boundary, Integrable test (source boundary) ∧
                  |definition73AssociatedEpsilonFactor d target.incidence epsilon *
                    ∫ state, test state ∂source boundary| ≤
                    |Real.log epsilon| ^ (((d : ℝ) + 1) * Cv + 1) := by
  intro target schedule
  obtain ⟨presentations, factory⟩ := q1217_actual_terminal_three_measurable_bound tree terminal shape
  refine ⟨presentations, ?_⟩
  intro d hd epsilon positive
  obtain ⟨source, sfinite, joint, gain⟩ := factory d hd epsilon positive
  refine ⟨source, sfinite, joint, ?_⟩
  intro tau small Cx Cv centers fixed inputs q measurableQ bounded support
  obtain ⟨test, measurableTest, testBound, testSupport, _, readback⟩ :=
    exists_supported_terminal_test tree d fixed inputs terminal tau centers
      (|Real.log epsilon| ^ Cx) (|Real.log epsilon| ^ Cv) q measurableQ bounded support
  refine ⟨test, measurableTest, testBound, readback, ?_⟩
  intro boundary
  have bound := (gain tau small Cx Cv centers test measurableTest 1 (by norm_num)
    (fun state => (testBound state).2) testSupport).2 boundary
  simpa only [one_mul] using bound

end
end Boltzmann.Molecule.Section14TerminalTest
