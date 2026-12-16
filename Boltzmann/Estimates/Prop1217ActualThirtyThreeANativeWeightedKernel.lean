module

public import Boltzmann.Estimates.Prop1217ActualThirtyThreeANativeContactKernel
public import Boltzmann.Molecule.Definition818ActualTerminalLocalLaws

/-!
# Actual 33A terminal kernels retain every original measurable weight

Lift the genuine component construction through the SAME actual cut tree.
One kernel, chosen before any test, has the complete native joint law and
regular contact with exact ALL-fixed readback in every fiber. For every
measurable nonnegative native weight, its entire original weighted fixed
marginal is native boundary volume with density the SAME kernel integral.
This also identifies the weighted RN derivative, only native-volume AE.
Infinite weights and all complete terminal coordinates remain present.

The identity concerns the native terminal source. Correlated ancestor
source compatibility and canonical fixed-tail identification remain open;
the RN equality is not traced to arbitrary singular boundary laws.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalLocalLaws
open scoped ENNReal ProbabilityTheory

noncomputable section

private theorem weighted_marginal
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (mu : Measure Y) (base : Measure X) (reader : Y → X) (hr : Measurable reader)
    (K : Kernel X Y) [IsSFiniteKernel K]
    (source : ∀ T : X × Y → ℝ≥0∞, Measurable T →
      (∫⁻ state, T (reader state, state) ∂mu) =
        ∫⁻ fixed, ∫⁻ state, T (fixed, state) ∂K fixed ∂base)
    (P : Y → ℝ≥0∞) (hP : Measurable P) :
    (mu.withDensity P).map reader = base.withDensity (fun fixed => ∫⁻ state, P state ∂K fixed) := by
  apply Measure.ext_of_lintegral
  intro W hW
  have hcomposed : Measurable (fun state => W (reader state)) := hW.comp hr
  rw [lintegral_map hW hr,
    lintegral_withDensity_eq_lintegral_mul _ hP hcomposed,
    lintegral_withDensity_eq_lintegral_mul _ hP.lintegral_kernel hW]
  have law := source (fun pair => P pair.2 * W pair.1)
    ((hP.comp measurable_snd).mul (hW.comp measurable_fst))
  refine law.trans ?_
  apply lintegral_congr
  intro fixed
  change (∫⁻ state, P state * W fixed ∂K fixed) =
    (∫⁻ state, P state ∂K fixed) * W fixed
  exact lintegral_mul_const (W fixed) hP

/-- Every actual complete regular 33A terminal has one supported native
joint kernel before all weights, with exact entire weighted fixed
marginals and their native-volume AE RN identities. -/
theorem q1217_actual_terminal_thirtyThreeA_native_weighted_kernel
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf) :
    ∀ terminal : TerminalComponent tree,
      (terminalData tree terminal).incidence.PieceIsThirtyThreeA Finset.univ Finset.univ →
      (terminalData tree terminal).incidence.IsRegular →
      let target := terminalData tree terminal
      ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
        ∀ (p : target.incidence.Definition73AtomBranchPresentationFamily)
          (schedule : target.incidence.Definition73AtomLinearization),
        ∃ K : Kernel (Definition73FixedPhaseConfiguration d target.incidence)
            (Definition73AllEdgeRealAssociatedVariables d target.incidence),
          IsSFiniteKernel K ∧
          (∀ T : Definition73FixedPhaseConfiguration d target.incidence ×
              Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
            Measurable T →
              (∫⁻ state, T (definition73RestrictFixedPhase d target.incidence state.1, state)
                ∂schedule.definition73ScheduledRegularJointMeasure p epsilon) =
                ∫⁻ fixed, ∫⁻ state, T (fixed, state) ∂K fixed ∂volume) ∧
          (∀ fixed, ∀ᵐ state ∂K fixed,
            definition73RestrictFixedPhase d target.incidence state.1 = fixed ∧
              ∀ atom : target.incidence.Atom,
                state ∈ (p atom).definition73RegularContactStateSet epsilon) ∧
          ∀ P : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
            Measurable P →
            let density := fun fixed => ∫⁻ state, P state ∂K fixed
            let marginal :=
              ((schedule.definition73ScheduledRegularJointMeasure p epsilon).withDensity P).map
                (fun state => definition73RestrictFixedPhase d target.incidence state.1)
            Measurable density ∧ marginal = volume.withDensity density ∧
              marginal.rnDeriv volume =ᵐ[volume] density := by
  induction tree with
  | leaf data wellFormed =>
      intro terminal shape regular target d hd epsilon he p schedule
      obtain ⟨K, hK, source, support⟩ := q1217_actual_component_thirtyThreeA_native_contact_kernel
        data wellFormed terminal shape regular d hd epsilon he p schedule
      letI : IsSFiniteKernel K := hK
      refine ⟨K, hK, source, support, ?_⟩
      intro P hP density marginal
      have hdensity : Measurable density := hP.lintegral_kernel
      have law : marginal = volume.withDensity density := @weighted_marginal _ _ _ _
        (schedule.definition73ScheduledRegularJointMeasure p epsilon) volume
        (fun state => definition73RestrictFixedPhase d target.incidence state.1)
        ((measurable_definition73RestrictFixedPhase d target.incidence).comp measurable_fst)
        K hK source P hP
      refine ⟨hdensity, law, ?_⟩
      letI : SigmaFinite (volume : Measure (Definition73FixedPhaseConfiguration d target.incidence)) := by
        rw [volume_pi]
        exact Measure.pi.sigmaFinite _
      rw [law]
      exact Measure.rnDeriv_withDensity volume hdensity
  | @cut data wellFormed selection free fixed ihFree ihFixed =>
      intro terminal shape regular
      cases terminal with
      | inl terminal => exact ihFree terminal shape regular
      | inr terminal => exact ihFixed terminal shape regular

end

end Boltzmann.HardSphere
