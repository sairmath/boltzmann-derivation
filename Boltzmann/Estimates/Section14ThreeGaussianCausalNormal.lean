module

public import Boltzmann.Estimates.Section14ThreeOriginalAngularNormal
public import Boltzmann.Molecule.Section14ThreeGaussianEnvelope

/-!
# Genuine native integration of the causal normal Three Gaussian factor

The source is the SAME actual normal Three factory, selected before the
Gaussian width or test. Its causal factor is the one used in reverse
integration for (14.28)/P6.1: original strict clocks, actual partner Gaussian
and the exact relative-speed denominator. Its normalized coefficient is
tau times the sphere/Gaussian mass, with no per-Three logarithmic loss.
This does not identify the whole fixed-spine operator with the physical
retained source or supply the global original-q Gaussian allocation.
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
attribute [local instance 900] Fintype.ofFinite

/-- The actual normal Three Gaussian factor has a genuine every-boundary
L1/absolute/signed estimate under its independently selected native source. -/
theorem exists_terminal_three_gaussian_causal_normal
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (terminal : TerminalComponent tree)
    (shape : (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ) :
    let target := terminalData tree terminal
    let schedule := (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization
    ∃ one : target.incidence.atomCount = 1,
      let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
      ∃ (side : Side) (presentations : target.incidence.Definition73AtomBranchPresentationFamily),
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
          (∀ fixed, ∀ᵐ state ∂source fixed,
            definition73RestrictFixedPhase d target.incidence state.1 = fixed) ∧
          ∀ (tau : PositiveLayerWidth) (gamma : ℝ), 0 < gamma →
            ∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence)
              (inputs : ∀ part : TerminalComponent tree,
                Definition73RealAssociatedVariables d (terminalData tree part).incidence),
              let q := Section14ThreeGaussianEnvelope.envelope tree d terminal atom side presentations tau gamma
              let localQ := fun state => q (reassemble tree d fixed inputs terminal state)
              let native := source (terminalFixedParameters tree d fixed inputs terminal)
              let coefficient := ENNReal.ofReal (tau.1 : ℝ) * Estimates.collisionLocalizationMass gamma d
              Integrable localQ native ∧
                ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                  (∫⁻ state, ENNReal.ofReal |localQ state| ∂native) ≤ coefficient ∧
                |definition73AssociatedEpsilonFactor d target.incidence epsilon *
                  ∫ state, localQ state ∂native| ≤ coefficient.toReal := by
  intro target schedule
  with_reducible obtain ⟨one, side, presentations, factory⟩ :=
    exists_terminal_three_original_angular_normal tree terminal shape
  refine ⟨one, side, presentations, ?_⟩
  intro d dimension epsilon positive
  obtain ⟨source, sfinite, joint, readback, normal⟩ := factory d dimension epsilon positive
  refine ⟨source, sfinite, joint, readback, ?_⟩
  intro tau gamma gammaPositive fixed inputs q localQ native coefficient
  have weighted := Section14ThreeGaussianEnvelope.envelope_weighted_bound tree d terminal
    (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) side presentations tau gamma
  have supported := Section14ThreeGaussianEnvelope.envelope_support tree d terminal
    (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) side presentations tau gamma
  with_reducible have result := (normal tau gamma gammaPositive fixed inputs q
    (Section14ThreeGaussianEnvelope.measurable_envelope tree d terminal
      (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) side presentations tau gamma)
    1 zero_le_one (by cases side <;> simpa only [one_mul] using weighted) supported)
  with_reducible simpa only [ENNReal.ofReal_one, one_mul] using result

end
end Boltzmann.Molecule.Section14TerminalTest
