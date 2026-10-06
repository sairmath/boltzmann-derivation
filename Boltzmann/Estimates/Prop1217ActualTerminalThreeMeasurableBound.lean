module

public import Boltzmann.Estimates.Prop1217ActualTallyTerminalShapes
public import Boltzmann.Estimates.Prop1217ActualComponentThreeMeasurableBound

/-!
# Normal Three measurable-test bounds on the exact actual terminals

Induct on the literal actual tree and use each leaf's actual canonical
component. The genuine native joint law and pointwise-amplitude logarithmic
bound hold for measurable supported tests, including cell indicators. The
input B is a pointwise bound, never an arbitrary Borel raw essential norm.
Whole-source fixed-continuation composition is not asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open ActualCutTreeFinalComponentOrder
open scoped ENNReal

/-- A Three terminal of the actual tree has its native joint law,
source L1 and pointwise-amplitude log bound on the exact terminal data. -/
theorem q1217_actual_terminal_three_measurable_bound
    {data : MoleculeData} {wf : data.WellFormed} (tree : ActualProfileCutTree.CutTree data wf) :
    ∀ terminal : TerminalComponent tree,
      (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ →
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
                ∫⁻ fixed : Definition73FixedPhaseConfiguration d target.incidence,
                  ∫⁻ state, T (fixed, state) ∂source fixed ∂volume) ∧
          ∀ (tau : PositiveLayerWidth),
            epsilon ≤ Real.exp (-(max 1
              (2 * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
                (Estimates.euclideanBallVolumeConstant d).toReal))) →
            ∀ (Cx Cv : ℝ) (centers : target.incidence.Edge → Position d)
              (Q : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ),
              Measurable Q → ∀ (B : ℝ), 0 ≤ B → (∀ state, |Q state| ≤ B) →
              (∀ state, Q state ≠ 0 →
                state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
                ∀ edge : target.incidence.Edge,
                  ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
                  ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) →
              Measurable (fun fixed => definition73AssociatedEpsilonFactor d target.incidence epsilon *
                ∫ state, Q state ∂source fixed) ∧
              ∀ fixed, Integrable Q (source fixed) ∧
                |definition73AssociatedEpsilonFactor d target.incidence epsilon *
                  ∫ state, Q state ∂source fixed| ≤
                  B * |Real.log epsilon| ^ (((d : ℝ) + 1) * Cv + 1) := by
  induction tree with
  | leaf data wellFormed =>
    intro terminal shape
    exact q1217_actual_component_three_measurable_bound
      data wellFormed terminal
      (terminalWellFormed (.leaf data wellFormed) terminal).parentAcyclic.definition73AtomLinearization shape
  | @cut data wellFormed selection free fixed ihFree ihFixed =>
    intro terminal shape
    cases terminal with
    | inl value => exact ihFree value shape
    | inr value => exact ihFixed value shape

end Boltzmann.HardSphere
