module

public import Boltzmann.Estimates.Prop1217ActualTallyTerminalShapes
public import Boltzmann.Estimates.ActualSingleFixedComponentSharpLogBound

/-!
# Actual native Three kernels at every terminal of the same tree

Induction follows the literal actual free/fixed tree. At each leaf, use
its actual source and canonical component, with the native schedule from
proved terminal well-formedness. The resulting joint law and sharp bound
therefore belong to that SAME terminal. This is a local terminal law;
whole-source mixed composition and arbitrary Borel sharp tests are not
asserted. The original-tally shape producer supplies the shape branch.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open ActualCutTreeFinalComponentOrder
open scoped ENNReal

/-- A Three terminal of the actual tree has its native joint law,
source L1 and sharp own-norm bound on the exact terminal data. -/
theorem q1217_actual_terminal_three_native_bound
    {data : MoleculeData} {wf : data.WellFormed} (tree : ActualProfileCutTree.CutTree data wf) :
    ∀ terminal : TerminalComponent tree,
      (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ →
      let target := terminalData tree terminal
      let schedule := (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization
    ∃ presentations : target.incidence.Definition73AtomBranchPresentationFamily,
      ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
        ∃ source : Kernel (Definition73FixedPhaseConfiguration d target.incidence)
          (Definition73AllEdgeRealAssociatedVariables d target.incidence),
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
              Continuous Q → HasCompactSupport Q →
              (∀ state, Q state ≠ 0 →
                state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau →
                ∀ edge : target.incidence.Edge,
                  ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
                  ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) →
              let rawAmbient :=
                (volume : Measure (Definition73AllEdgePhaseConfiguration d target.incidence)).prod
                  (volume : Measure (Definition73RealAtomTimes target.incidence))
              let sharpQ := {state : Definition73AllEdgeRealAssociatedVariables d target.incidence |
                state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau}.indicator Q
              let output := fun fixed => definition73AssociatedEpsilonFactor d target.incidence epsilon *
                ∫ state, sharpQ state ∂source fixed
              MemLp sharpQ ∞ rawAmbient ∧ Measurable output ∧
                (∀ fixed, Integrable sharpQ (source fixed) ∧
                  |output fixed| ≤ lpNorm sharpQ ∞ rawAmbient *
                    |Real.log epsilon| ^ (((d : ℝ) + 1) * Cv + 1)) ∧
                eLpNorm output ∞
                    (volume : Measure (Definition73FixedPhaseConfiguration d target.incidence)) ≤
                  ENNReal.ofReal (lpNorm sharpQ ∞ rawAmbient *
                    |Real.log epsilon| ^ (((d : ℝ) + 1) * Cv + 1)) := by
  induction tree with
  | leaf data wellFormed =>
    intro terminal shape
    exact ActualSingleFixedComponentSharpLogBound.exists_actual_joint_kernel_and_sharp_log_bound
      data wellFormed terminal
      (terminalWellFormed (.leaf data wellFormed) terminal).parentAcyclic.definition73AtomLinearization shape
  | @cut data wellFormed selection free fixed ihFree ihFixed =>
    intro terminal shape
    cases terminal with
    | inl value => exact ihFree value shape
    | inr value => exact ihFixed value shape

end Boltzmann.HardSphere
