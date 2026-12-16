module

public import Boltzmann.Estimates.Section14NormalOriginalClockInput
public import Boltzmann.Molecule.Definition73FixedTopContactSupport

/-!
# The supported original input is the same test on the physical root source

The original retained fixed-top source supplies every original contact
equation at EACH root tuple. Actual cut covariance and presentation
invariance then supply the terminal contact mask used by1195–1199,
including the genuine native choices of their factories. That mask does
not change the literal velocity-localized, root-weighted mixed Q.
Consumer: the physical-source connection required by14.28/P6.1/Theorem1.
This is a source-side test identity, not an identification of the original
source with a composed terminal kernel word or a mixed33A payment.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14OriginalSupportedReadback
open Classical MeasureTheory RetainedFixedTopDisintegration
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalLocalLaws
open ActualCutTreeRegularContact Section14CausalNearEnvelope
open Section14AllNormalOriginalInput
open scoped ENNReal
noncomputable section
attribute [local instance 900] Fintype.ofFinite

private theorem terminal_contacts {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (d : ℕ)
    (original : data.incidence.Definition73AtomBranchPresentationFamily)
    (p : (terminal : TerminalComponent tree) →
      (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (regular : ∀ atom, state ∈ (original atom).definition73RegularContactStateSet epsilon) :
    ∀ (terminal : TerminalComponent tree) (atom : (terminalData tree terminal).incidence.Atom),
      originalRead tree d terminal state ∈ (p terminal atom).definition73RegularContactStateSet epsilon := by
  let fixed := definition73RestrictFixedPhase d data.incidence state.1
  let input := (definition73RestrictStarPhase d data.incidence state.1, state.2)
  have glued : definition73GlueFixedPhase d data.incidence fixed input.1 = state.1 :=
    congrArg Subtype.val ((definition73StarPhaseFixedFiberMeasurableEquiv d data.incidence fixed).apply_symm_apply
      ⟨state.1, fun _ => rfl⟩)
  have originalContacts : ∀ atom,
      (definition73GlueFixedPhase d data.incidence fixed input.1, input.2) ∈
        (original atom).definition73RegularContactStateSet epsilon := by
    rw [glued]
    exact regular
  intro terminal atom
  have actual := terminal_regularContact_of_original tree d original epsilon fixed input
    originalContacts terminal atom
  rw [RawIncidence.Definition73AtomBranchPresentation.definition73RegularContactStateSet_eq_of_presentation
    (terminalWellFormed tree terminal).linePathWellFormed
    (terminalPresentations tree original terminal atom) (p terminal atom) epsilon] at actual
  exact actual

/-- The actual original retained source itself discharges the complete
terminal-contact mask. EACH supplied root tuple keeps exactly the SAME
literal localized mixed Q and its weighted lower integral. -/
theorem original_supported_input_readback
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf) (d : ℕ)
    (schedule : data.incidence.Definition73AtomLinearization)
    (original : data.incidence.Definition73AtomBranchPresentationFamily)
    (p : (terminal : TerminalComponent tree) →
      (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (positive : 0 < epsilon)
    (speed rootWeight : ℝ) (root : data.incidence.Edge)
    (f remainder : PhasePoint d → ℝ) (V : Finset data.incidence.Edge)
    (fixed : FixedTopPhase d data.incidence) :
    let physical := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      if (∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ speed) then
        ENNReal.ofReal (Real.exp (rootWeight * ‖(state.1 root).2‖ ^ 2) *
          |data.section14SubleadingInputQ tau f remainder V state|)
      else 0
    (∀ᵐ state ∂retainedFixedTopKernel schedule wf.linePathWellFormed original epsilon fixed,
      supportedInput tree d p tau epsilon speed rootWeight root f remainder V state = physical state) ∧
    (∫⁻ state, supportedInput tree d p tau epsilon speed rootWeight root f remainder V state
      ∂retainedFixedTopKernel schedule wf.linePathWellFormed original epsilon fixed) =
      ∫⁻ state, physical state
        ∂retainedFixedTopKernel schedule wf.linePathWellFormed original epsilon fixed := by
  intro physical
  have same : ∀ᵐ state ∂retainedFixedTopKernel schedule wf.linePathWellFormed original epsilon fixed,
      supportedInput tree d p tau epsilon speed rootWeight root f remainder V state = physical state := by
    filter_upwards [FixedTopContactSupport.retainedFixedTopKernel_ae_contact
      schedule wf.linePathWellFormed original positive fixed] with state regular
    have contacts := terminal_contacts tree d original p epsilon state regular
    unfold supportedInput
    by_cases velocities : ∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ speed
    · rw [ite_eq_left ⟨velocities, contacts⟩]
      exact (ite_eq_left velocities).symm
    · rw [ite_eq_right (fun event => velocities event.1)]
      exact (ite_eq_right velocities).symm
  exact ⟨same, lintegral_congr_ae same⟩

end
end Boltzmann.Molecule.Section14OriginalSupportedReadback
