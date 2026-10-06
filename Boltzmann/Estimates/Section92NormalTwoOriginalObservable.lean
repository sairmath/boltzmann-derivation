module

public import Boltzmann.Molecule.Section14TerminalTest
public import Boltzmann.Estimates.Prop1217ActualTwoNativeBoundaryMass

/-!
# The normal Two branch for the same original nonnegative observable

Definition 9.4 always classifies a Two component as normal. The existing
three-orientation native factory supplies a joint source and a genuine
coefficient-one bound on arbitrary measurable pointwise-bounded tests.
Apply it to the COMPLETE original observable after actual reassembly,
at every inherited terminal boundary. Nonnegative observables include
the original PLUS magnitude, original links and exactly one initial gain.

This proves the local Two consumer needed by (9.78). It does not replace
the still necessary full legal-word source/reader alignment with terminal
shape assumptions, or transfer an ambient AE estimate to a native fiber.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92NormalTwoOriginalObservable

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule HardSphere
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalBoundaryCausality ActualTerminalCoordinateChart Section14TerminalTest
open scoped ENNReal

noncomputable section

private theorem actual_terminal_two_factory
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
            ∀ (Q : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ),
              Measurable Q → ∀ B : ℝ, (∀ state, |Q state| ≤ B) →
                ∀ fixed, Integrable Q (source fixed) ∧
                  |definition73AssociatedEpsilonFactor d target.incidence epsilon *
                    ∫ state, Q state ∂source fixed| ≤ B := by
  induction tree with
  | leaf data wf =>
    intro terminal shape
    obtain ⟨p, factory⟩ := q1217_actual_two_native_boundary_mass data wf terminal
      (terminalWellFormed (.leaf data wf) terminal).parentAcyclic.definition73AtomLinearization shape
    refine ⟨p, ?_⟩
    intro d dimension epsilon positive
    obtain ⟨source, finite, joint, _regularMass, bound⟩ := factory d dimension epsilon positive
    exact ⟨source, finite, joint, bound⟩
  | @cut data wf selection free fixed ihFree ihFixed =>
    intro terminal
    cases terminal with
    | inl terminal => exact ihFree terminal
    | inr terminal => exact ihFixed terminal

/-- Coefficient-one nonnegative integration of the COMPLETE original Q,
including all its correlations, at the same actual Two terminal. Native
integrability is produced, and the source precedes Q and every boundary. -/
theorem exists_terminal_two_original_observable_bound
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
          ∀ (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞),
            Measurable Q → ∀ (B : ℝ), 0 ≤ B →
            (∀ state, Q state ≤ ENNReal.ofReal B) →
            ∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence)
              (inputs : ∀ part : TerminalComponent tree,
                Definition73RealAssociatedVariables d (terminalData tree part).incidence),
              let localQ := fun state => Q (reassemble tree d fixed inputs terminal state)
              let native := source (terminalFixedParameters tree d fixed inputs terminal)
              Integrable (fun state => (localQ state).toReal) native ∧
                ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                  (∫⁻ state, localQ state ∂native) ≤ ENNReal.ofReal B := by
  intro target schedule
  obtain ⟨presentations, factory⟩ := actual_terminal_two_factory tree terminal shape
  refine ⟨presentations, ?_⟩
  intro d dimension epsilon positive
  obtain ⟨source, finite, joint, bound⟩ := factory d dimension epsilon positive
  refine ⟨source, finite, joint, ?_⟩
  intro Q measurableQ B nonnegativeB amplitude fixed inputs localQ native
  have localInput : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d target.incidence =>
      (definition73RestrictStarPhase d target.incidence state.1, state.2)) :=
    ((measurable_definition73RestrictStarPhase d _).comp measurable_fst).prodMk measurable_snd
  have originalInput := (terminalMeasurableEquiv tree d).symm.measurable.comp
    ((measurable_update inputs).comp localInput)
  have originalMeasurable : Measurable (reassemble tree d fixed inputs terminal) :=
    ((measurable_definition73GlueFixedPhase d data.incidence fixed).comp originalInput.fst).prodMk originalInput.snd
  let realQ := fun state => (localQ state).toReal
  have realMeasurable : Measurable realQ :=
    ENNReal.measurable_toReal.comp (measurableQ.comp originalMeasurable)
  have bounded (state) : |realQ state| ≤ B := by
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (amplitude (reassemble tree d fixed inputs terminal state))).trans_eq
        (ENNReal.toReal_ofReal nonnegativeB)
  have result := bound realQ realMeasurable B bounded
    (terminalFixedParameters tree d fixed inputs terminal)
  refine ⟨result.1, ?_⟩
  have notTop (state) : localQ state ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (amplitude (reassemble tree d fixed inputs terminal state))
  have same : (fun state => ENNReal.ofReal (realQ state)) = localQ := by
    funext state
    exact ENNReal.ofReal_toReal (notTop state)
  have conversion := ofReal_integral_eq_lintegral_ofReal result.1
    (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
  rw [same] at conversion
  have factor : 0 ≤ definition73AssociatedEpsilonFactor d target.incidence epsilon :=
    (zpow_pos positive _).le
  rw [← conversion, ← ENNReal.ofReal_mul factor]
  exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans result.2)

end

end Boltzmann.Estimates.Section92NormalTwoOriginalObservable
