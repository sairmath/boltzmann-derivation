module

public import Boltzmann.Molecule.Section14TerminalTest
public import Boltzmann.Estimates.Section14TerminalThreeReadback

/-!
# Native Three bounds for the original reassembled Section 14 input

The SAME concrete factory now exposes its proved every-input fixed
readback. At the actual causal tuple, the supported local test therefore
agrees almost everywhere with the original complete input reassembled at
this terminal. Integrability, signed bounds and normalized absolute lower
integral bounds are transferred to that original input. No complete
ancestor-source cut composition is assumed or claimed.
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

/-- The original reassembled input itself satisfies the native Three
normal bound at its actual inherited boundary, with a finite integral. -/
theorem exists_terminal_three_original_bound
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
          (∀ boundary, ∀ᵐ state ∂source boundary,
            definition73RestrictFixedPhase d target.incidence state.1 = boundary) ∧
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
              let localQ := fun state => q (reassemble tree d fixed inputs terminal state)
              let native := source (terminalFixedParameters tree d fixed inputs terminal)
              let bound := |Real.log epsilon| ^ (((d : ℝ) + 1) * Cv + 1)
              Integrable localQ native ∧
                |definition73AssociatedEpsilonFactor d target.incidence epsilon *
                  ∫ state, localQ state ∂native| ≤ bound ∧
                ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                  (∫⁻ state, ENNReal.ofReal |localQ state| ∂native) ≤ ENNReal.ofReal bound := by
  intro target schedule
  obtain ⟨presentations, factory⟩ := q1217_actual_terminal_three_bound_with_readback tree terminal shape
  refine ⟨presentations, ?_⟩
  intro d hd epsilon positive
  obtain ⟨source, sfinite, joint, sourceReadback, gain⟩ := factory d hd epsilon positive
  refine ⟨source, sfinite, joint, sourceReadback, ?_⟩
  intro tau small Cx Cv centers fixed inputs q measurableQ bounded support localQ native bound
  obtain ⟨test, measurableTest, testBound, testSupport, _, readback⟩ :=
    exists_supported_terminal_test tree d fixed inputs terminal tau centers
      (|Real.log epsilon| ^ Cx) (|Real.log epsilon| ^ Cv) q measurableQ bounded support
  have result := (gain tau small Cx Cv centers test measurableTest 1 (by norm_num)
    (fun state => (testBound state).2) testSupport).2
      (terminalFixedParameters tree d fixed inputs terminal)
  have same : test =ᵐ[native] localQ := by
    filter_upwards [sourceReadback (terminalFixedParameters tree d fixed inputs terminal)] with state hstate
    exact readback state hstate
  have integrable : Integrable localQ native := result.1.congr same
  have signed : |definition73AssociatedEpsilonFactor d target.incidence epsilon *
      ∫ state, localQ state ∂native| ≤ bound := by
    have estimate : |definition73AssociatedEpsilonFactor d target.incidence epsilon *
        ∫ state, test state ∂native| ≤ bound := by
      simpa only [one_mul] using result.2
    rwa [integral_congr_ae same] at estimate
  refine ⟨integrable, signed, ?_⟩
  have nonnegative (state) : 0 ≤ localQ state := (bounded _).1
  have integralAbs : (∫ state, |localQ state| ∂native) = ∫ state, localQ state ∂native := by
    apply integral_congr_ae
    exact ae_of_all _ fun state => abs_of_nonneg (nonnegative state)
  have conversion := ofReal_integral_eq_lintegral_ofReal integrable.abs (ae_of_all _ fun _ => abs_nonneg _)
  rw [integralAbs] at conversion
  have factor : 0 ≤ definition73AssociatedEpsilonFactor d target.incidence epsilon := by
    unfold definition73AssociatedEpsilonFactor
    positivity
  rw [← conversion, ← ENNReal.ofReal_mul factor]
  exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans signed)

end
end Boltzmann.Molecule.Section14TerminalTest
