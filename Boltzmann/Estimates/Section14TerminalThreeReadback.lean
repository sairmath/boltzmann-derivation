module

public import Boltzmann.Estimates.Prop1217ActualTerminalThreeMeasurableBound

/-!
# Every-input fixed readback for the same actual Three normal bound

The existing component factory now explicitly retains its concrete
kernel's every-input readback. The same actual-tree induction supplies
this fact at each complete terminal. No source or kernel is replaced.
The Section 14 same-input consumer uses it to recover its original q.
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
theorem q1217_actual_terminal_three_bound_with_readback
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
          (∀ fixed, ∀ᵐ state ∂source fixed,
            definition73RestrictFixedPhase d target.incidence state.1 = fixed) ∧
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
    exact q1217_actual_component_three_measurable_bound_with_readback
      data wellFormed terminal
      (terminalWellFormed (.leaf data wellFormed) terminal).parentAcyclic.definition73AtomLinearization shape
  | @cut data wellFormed selection free fixed ihFree ihFixed =>
    intro terminal shape
    cases terminal with
    | inl value => exact ihFree value shape
    | inr value => exact ihFixed value shape

end Boltzmann.HardSphere
