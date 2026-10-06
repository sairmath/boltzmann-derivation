module

public import Boltzmann.Estimates.Section14SupportedTerminalInput
public import Boltzmann.Estimates.Section14ActualTwoEndGaussian
public import Boltzmann.Molecule.Section14SelectedNativeIntegration
public import Boltzmann.Molecule.Section14CausalNearEnvelope

/-!
# Supported original terminal factors on their actual copied native fibers

Use the SAME Two/Three factories and genuine every-fixed readback. The
actual inverse chart reads back the current local state at that fiber;
thus the supported1189 original factor equals the existing native1186/87
factor almost everywhere in EVERY supplied copied fiber. Earlier factors
stay unchanged under later replacement. Consumer: the ordered reverse
integral for14.28/P6.1. No physical whole-source identity is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.Molecule.Section14SupportedCausalNormal
open Classical MeasureTheory ProbabilityTheory HardSphere
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalLocalLaws ActualTerminalBoundaryCausality
open Section14TerminalTest Section14CausalNearEnvelope Section14SelectedNativeIntegration
open scoped ENNReal
noncomputable section
attribute [local instance 900] Fintype.ofFinite

/-- The SAME supported1189 factor read from the entire original state. -/
def envelope {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (d : ℕ) (terminal : TerminalComponent tree)
    (p : (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) (epsilon beta : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) : ℝ :=
  Section14SupportedTerminalAmplitude.factor (terminalData tree terminal) p tau epsilon (beta / 8)
    (originalRead tree d terminal state)

/-- Every earlier supported factor is fixed during later integration. -/
theorem envelope_reassemble_later {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (d : ℕ) (terminal later : TerminalComponent tree)
    (before : terminalEquivFin tree terminal < terminalEquivFin tree later)
    (p : (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) (epsilon beta : ℝ)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence) (inputs : Inputs tree d)
    (first second : Definition73AllEdgeRealAssociatedVariables d (terminalData tree later).incidence) :
    envelope tree d terminal p tau epsilon beta (reassemble tree d fixed inputs later first) =
      envelope tree d terminal p tau epsilon beta (reassemble tree d fixed inputs later second) := by
  unfold envelope originalRead
  simp only [earlier_terminal_readback tree d fixed inputs later terminal before]

private theorem native_agreement {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (d : ℕ) (terminal : TerminalComponent tree)
    (one : (terminalData tree terminal).incidence.atomCount = 1)
    (p : (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily)
    (side : Side) (tau : PositiveLayerWidth) {epsilon : ℝ} (positive : 0 < epsilon) (beta : ℝ)
    (source : Kernel (Definition73FixedPhaseConfiguration d (terminalData tree terminal).incidence)
      (Definition73AllEdgeRealAssociatedVariables d (terminalData tree terminal).incidence))
    (readback : ∀ fixed, ∀ᵐ state ∂source fixed,
      definition73RestrictFixedPhase d (terminalData tree terminal).incidence state.1 = fixed)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence) (inputs : Inputs tree d) :
    let schedule := (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization
    let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
    ∀ᵐ state ∂source (terminalFixedParameters tree d fixed inputs terminal),
      envelope tree d terminal p tau epsilon beta (reassemble tree d fixed inputs terminal state) =
        section14ThreeEndGaussianFactor (terminalData tree terminal) tau epsilon beta atom side p state := by
  intro schedule atom
  have onlyAtom (other : (terminalData tree terminal).incidence.Atom) : other = atom := by
    apply schedule.indexOf_injective
    apply Fin.ext
    have first := (schedule.indexOf other).isLt
    have second := (schedule.indexOf atom).isLt
    omega
  filter_upwards [readback (terminalFixedParameters tree d fixed inputs terminal)] with state boundary
  unfold envelope originalRead
  rw [Section14TerminalTest.readback tree d fixed inputs terminal state boundary]
  exact Section14SupportedTerminalAmplitude.factor_eq_native_one_atom
    (terminalData tree terminal) p atom onlyAtom tau positive beta side state

/-- Actual Two integrates the supported ORIGINAL factor at coefficient
one in every copied fiber, with the same genuine joint kernel. -/
theorem terminal_two_supported_causal_normal
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (terminal : TerminalComponent tree)
    (shape : (terminalData tree terminal).incidence.PieceIsTwo Finset.univ Finset.univ) :
    let target := terminalData tree terminal
    let schedule := (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization
    ∃ one : target.incidence.atomCount = 1,
      let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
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
            (∀ fixed, ∀ᵐ state ∂source fixed,
              definition73RestrictFixedPhase d target.incidence state.1 = fixed) ∧
            ∀ (tau : PositiveLayerWidth) (beta : ℝ),
              let Q := section14ThreeEndGaussianFactor target tau epsilon beta atom .bottom p
              ∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence) (inputs : Inputs tree d),
                let native := source (terminalFixedParameters tree d fixed inputs terminal)
                let localQ := fun state => envelope tree d terminal p tau epsilon beta
                  (reassemble tree d fixed inputs terminal state)
                (localQ =ᵐ[native] Q) ∧ Integrable localQ native ∧
                  ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                    (∫⁻ state, ENNReal.ofReal |localQ state| ∂native) ≤ 1 ∧
                  |definition73AssociatedEpsilonFactor d target.incidence epsilon *
                    ∫ state, localQ state ∂native| ≤ 1 := by
  intro target schedule
  obtain ⟨one, p, _energyZero, factory⟩ :=
    section14_actual_terminal_two_end_gaussian_normal tree terminal shape
  refine ⟨one, p, ?_⟩
  intro d dimension epsilon positive
  obtain ⟨source, sfinite, joint, readback, normal⟩ := factory d dimension epsilon positive
  refine ⟨source, sfinite, joint, readback, ?_⟩
  intro tau beta Q fixed inputs native localQ
  have agreement : localQ =ᵐ[native] Q := native_agreement tree d terminal one p .bottom
    tau positive beta source readback fixed inputs
  have facts := normal tau beta (terminalFixedParameters tree d fixed inputs terminal)
  refine ⟨agreement, facts.1.congr agreement.symm, ?_, ?_⟩
  · rw [lintegral_congr_ae (agreement.mono fun _ equal => congrArg (fun v : ℝ => ENNReal.ofReal |v|) equal)]
    exact facts.2.2
  · rw [integral_congr_ae agreement]
    exact facts.2.1

/-- Actual normal Three integrates the supported ORIGINAL factor at
beta/8 with cost tau times its Gaussian mass, in every copied fiber. -/
theorem terminal_three_supported_causal_normal
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (terminal : TerminalComponent tree)
    (shape : (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ) :
    let target := terminalData tree terminal
    let schedule := (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization
    ∃ one : target.incidence.atomCount = 1,
      let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
      ∃ (side : Side) (p : target.incidence.Definition73AtomBranchPresentationFamily),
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
            (∀ fixed, ∀ᵐ state ∂source fixed,
              definition73RestrictFixedPhase d target.incidence state.1 = fixed) ∧
            ∀ (tau : PositiveLayerWidth) (beta : ℝ), 0 < beta →
              let Q := section14ThreeEndGaussianFactor target tau epsilon beta atom side p
              ∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence) (inputs : Inputs tree d),
                let native := source (terminalFixedParameters tree d fixed inputs terminal)
                let localQ := fun state => envelope tree d terminal p tau epsilon beta
                  (reassemble tree d fixed inputs terminal state)
                let coefficient := ENNReal.ofReal (tau.1 : ℝ) * Estimates.collisionLocalizationMass (beta / 8) d
                (localQ =ᵐ[native] Q) ∧ Integrable localQ native ∧
                  ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                    (∫⁻ state, ENNReal.ofReal |localQ state| ∂native) ≤ coefficient ∧
                  |definition73AssociatedEpsilonFactor d target.incidence epsilon *
                    ∫ state, localQ state ∂native| ≤ coefficient.toReal := by
  intro target schedule
  obtain ⟨one, side, p, factory⟩ :=
    section14_actual_terminal_three_end_gaussian_normal tree terminal shape
  refine ⟨one, side, p, ?_⟩
  intro d dimension epsilon positive
  obtain ⟨source, sfinite, joint, readback, normal⟩ := factory d dimension epsilon positive
  refine ⟨source, sfinite, joint, readback, ?_⟩
  intro tau beta betaPositive Q fixed inputs native localQ coefficient
  have agreement : localQ =ᵐ[native] Q := native_agreement tree d terminal one p side
    tau positive beta source readback fixed inputs
  have facts := normal tau beta betaPositive (terminalFixedParameters tree d fixed inputs terminal)
  refine ⟨agreement, facts.1.congr agreement.symm, ?_, ?_⟩
  · rw [lintegral_congr_ae (agreement.mono fun _ equal => congrArg (fun v : ℝ => ENNReal.ofReal |v|) equal)]
    exact facts.2.1
  · rw [integral_congr_ae agreement]
    exact facts.2.2

end
end Boltzmann.Molecule.Section14SupportedCausalNormal
