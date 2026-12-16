module

public import Boltzmann.Molecule.Section14CausalSupportEnvelope
public import Boltzmann.Estimates.Section14TerminalThreeOriginalBound

/-!
# The genuine normal Three bound on its causal support factor

Choose the actual Three presentation before dimension and epsilon, and
its native source before the support cutoffs or original q. Apply the
existing signed/L1/absolute original-input theorem to the causal support
indicator itself, with its entire original readback. This is the unselected
Three factor used in reverse integration for (14.28)/P6.1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14TerminalTest
open Classical MeasureTheory ProbabilityTheory HardSphere
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalBoundaryCausality Section14CausalNearEnvelope
open scoped ENNReal
noncomputable section

/-- An unselected actual Three terminal has a finite normal integral of
its causal support factor at every inherited boundary. -/
theorem exists_three_causal_normal_bound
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
                Definition73RealAssociatedVariables d (terminalData tree part).incidence),
              let localQ := fun state => Section14CausalSupportEnvelope.envelope tree d terminal tau centers
                (|Real.log epsilon| ^ Cx) (|Real.log epsilon| ^ Cv)
                (reassemble tree d fixed inputs terminal state)
              let native := source (terminalFixedParameters tree d fixed inputs terminal)
              let bound := |Real.log epsilon| ^ (((d : ℝ) + 1) * Cv + 1)
              Integrable localQ native ∧
                |definition73AssociatedEpsilonFactor d target.incidence epsilon *
                  ∫ state, localQ state ∂native| ≤ bound ∧
                ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                  (∫⁻ state, ENNReal.ofReal |localQ state| ∂native) ≤ ENNReal.ofReal bound := by
  intro target schedule
  obtain ⟨presentations, factory⟩ := exists_terminal_three_original_bound tree terminal shape
  refine ⟨presentations, ?_⟩
  intro d dimension epsilon positive
  obtain ⟨source, sfinite, joint, readback, bound⟩ := factory d dimension epsilon positive
  refine ⟨source, sfinite, joint, readback, ?_⟩
  intro tau small Cx Cv centers fixed inputs localQ native estimate
  let q := Section14CausalSupportEnvelope.envelope tree d terminal tau centers
    (|Real.log epsilon| ^ Cx) (|Real.log epsilon| ^ Cv)
  have binary := Section14CausalSupportEnvelope.envelope_binary tree d terminal tau centers
    (|Real.log epsilon| ^ Cx) (|Real.log epsilon| ^ Cv)
  have bounded (state) : 0 ≤ q state ∧ |q state| ≤ 1 := by
    rcases binary state with zero | one
    · simp only [q, zero, abs_zero, zero_le_one, le_refl, and_self]
    · simp only [q, one, abs_one, zero_le_one, le_refl, and_self]
  with_reducible exact (bound tau small Cx Cv centers fixed inputs q
      (Section14CausalSupportEnvelope.measurable_envelope tree d terminal tau centers _ _) bounded
      (fun state nonzero => by
        simpa only [originalRead] using Section14CausalSupportEnvelope.envelope_support tree d terminal tau centers
          (|Real.log epsilon| ^ Cx) (|Real.log epsilon| ^ Cv) state nonzero))

end
end Boltzmann.Molecule.Section14TerminalTest
