module

public import Boltzmann.Molecule.Section14CausalSupportEnvelope
public import Boltzmann.Estimates.Prop1217ActualTwoNativeBoundaryMass

/-!
# Coefficient-one integration of the actual Two causal support factor

Use the existing three-orientation native factory at the SAME complete
terminal. It supplies its joint source, exact Dirac value on every regular
state, and the coefficient-one bound for measurable pointwise bounded
tests. Apply that bound to the causal support factor after complete
original reassembly. Consumer: unselected Two factors in (14.28)/P6.1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14TerminalTest
open Classical MeasureTheory ProbabilityTheory HardSphere
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalBoundaryCausality ActualTerminalCoordinateChart
open scoped ENNReal
noncomputable section

private theorem terminal_factory
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf) :
    ∀ terminal : TerminalComponent tree,
      (terminalData tree terminal).incidence.PieceIsTwo Finset.univ Finset.univ →
      let target := terminalData tree terminal
      let schedule := (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization
      ∃ p : target.incidence.Definition73AtomBranchPresentationFamily,
        ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
          ∃ source : Kernel (Definition73FixedPhaseConfiguration d target.incidence)
            (Definition73AllEdgeRealAssociatedVariables d target.incidence),
            IsSFiniteKernel source ∧
            (∀ T : Definition73FixedPhaseConfiguration d target.incidence ×
                Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
              Measurable T →
              (∫⁻ state, T (definition73RestrictFixedPhase d target.incidence state.1, state)
                ∂schedule.definition73ScheduledRegularJointMeasure p epsilon) =
                ∫⁻ fixed, ∫⁻ state, T (fixed, state) ∂source fixed ∂volume) ∧
            (∀ state : Definition73AllEdgeRealAssociatedVariables d target.incidence,
              (∀ atom, state ∈ (p atom).definition73RegularContactStateSet epsilon) →
                source (definition73RestrictFixedPhase d target.incidence state.1) = Measure.dirac state) ∧
            ∀ (Q : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ),
              Measurable Q → ∀ B : ℝ, (∀ state, |Q state| ≤ B) →
                ∀ fixed, Integrable Q (source fixed) ∧
                  |definition73AssociatedEpsilonFactor d target.incidence epsilon *
                    ∫ state, Q state ∂source fixed| ≤ B := by
  induction tree with
  | leaf data wf =>
    intro terminal shape
    exact q1217_actual_two_native_boundary_mass data wf terminal
      (terminalWellFormed (.leaf data wf) terminal).parentAcyclic.definition73AtomLinearization shape
  | @cut data wf selection free fixed ihFree ihFixed =>
    intro terminal
    cases terminal with
    | inl terminal => exact ihFree terminal
    | inr terminal => exact ihFixed terminal

/-- Actual Two causal support has normalized absolute integral at most
one, with no logarithmic loss or extra support/smallness premise. -/
theorem exists_two_causal_normal_bound
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (terminal : TerminalComponent tree)
    (shape : (terminalData tree terminal).incidence.PieceIsTwo Finset.univ Finset.univ) :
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
          (∀ state : Definition73AllEdgeRealAssociatedVariables d target.incidence,
            (∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon) →
              source (definition73RestrictFixedPhase d target.incidence state.1) = Measure.dirac state) ∧
          ∀ (tau : PositiveLayerWidth) (centers : target.incidence.Edge → Position d) (radius speed : ℝ)
              (fixed : Definition73FixedPhaseConfiguration d data.incidence)
              (inputs : ∀ part : TerminalComponent tree,
                Definition73RealAssociatedVariables d (terminalData tree part).incidence),
              let localQ := fun state => Section14CausalSupportEnvelope.envelope tree d terminal tau centers
                radius speed (reassemble tree d fixed inputs terminal state)
              let native := source (terminalFixedParameters tree d fixed inputs terminal)
              Integrable localQ native ∧
                |definition73AssociatedEpsilonFactor d target.incidence epsilon *
                  ∫ state, localQ state ∂native| ≤ 1 ∧
                ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                  (∫⁻ state, ENNReal.ofReal |localQ state| ∂native) ≤ 1 := by
  intro target schedule
  obtain ⟨presentations, factory⟩ := terminal_factory tree terminal shape
  refine ⟨presentations, ?_⟩
  intro d dimension epsilon positive
  obtain ⟨source, sfinite, joint, mass, bound⟩ := factory d dimension epsilon positive
  refine ⟨source, sfinite, joint, mass, ?_⟩
  intro tau centers radius speed fixed inputs localQ native
  have localInput : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d target.incidence =>
      (definition73RestrictStarPhase d target.incidence state.1, state.2)) :=
    ((measurable_definition73RestrictStarPhase d _).comp measurable_fst).prodMk measurable_snd
  have originalInput := (terminalMeasurableEquiv tree d).symm.measurable.comp
    ((measurable_update inputs).comp localInput)
  have originalMeasurable : Measurable (reassemble tree d fixed inputs terminal) :=
    ((measurable_definition73GlueFixedPhase d data.incidence fixed).comp originalInput.fst).prodMk originalInput.snd
  have measurableQ : Measurable localQ :=
    (Section14CausalSupportEnvelope.measurable_envelope tree d terminal tau centers radius speed).comp originalMeasurable
  have nonnegative (state) : 0 ≤ localQ state := by
    rcases Section14CausalSupportEnvelope.envelope_binary tree d terminal tau centers radius speed
      (reassemble tree d fixed inputs terminal state) with zero | one
    · simpa only [localQ, zero] using (le_refl (0 : ℝ))
    · simpa only [localQ, one] using (zero_le_one : (0 : ℝ) ≤ 1)
  have bounded (state) : |localQ state| ≤ 1 := by
    rcases Section14CausalSupportEnvelope.envelope_binary tree d terminal tau centers radius speed
      (reassemble tree d fixed inputs terminal state) with zero | one
    · simpa only [localQ, zero, abs_zero] using (zero_le_one : (0 : ℝ) ≤ 1)
    · simpa only [localQ, one, abs_one] using (le_refl (1 : ℝ))
  have result := bound localQ measurableQ 1 bounded (terminalFixedParameters tree d fixed inputs terminal)
  refine ⟨result.1, result.2, ?_⟩
  have integralAbs : (∫ state, |localQ state| ∂native) = ∫ state, localQ state ∂native := by
    apply integral_congr_ae
    exact ae_of_all _ fun state => abs_of_nonneg (nonnegative state)
  have conversion := ofReal_integral_eq_lintegral_ofReal result.1.abs (ae_of_all _ fun _ => abs_nonneg _)
  rw [integralAbs] at conversion
  have factor : 0 ≤ definition73AssociatedEpsilonFactor d target.incidence epsilon := (zpow_pos positive _).le
  rw [← conversion, ← ENNReal.ofReal_mul factor]
  exact ENNReal.ofReal_le_one.mpr ((le_abs_self _).trans result.2)

end
end Boltzmann.Molecule.Section14TerminalTest
