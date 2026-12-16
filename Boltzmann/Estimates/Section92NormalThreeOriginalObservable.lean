module

public import Boltzmann.Estimates.Section14ThreeOriginalAngularNormal

/-!
# Original nonnegative normal Three integration with retained Gaussian

The actual angular native source is chosen before the complete original
observable, its Gaussian width and the physical clock width. Its original
partner Gaussian and relative-speed weight make every nonnegative test
finite before the real-valued estimate is used. The original normalized
nonnegative integral has a coefficient proportional to the physical tau,
which is bounded by the fixed numerical Delta without changing the source,
reader, strict clock domain or Gaussian. There is no logarithmic loss per
normal Three and no epsilon threshold depending on tau inverse here.

This is a local terminal consumer for (9.66)/(9.78). The full legal-word
terminal provenance, original Gaussian allocation and joint delayed
integration still need to be supplied by their actual producers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92NormalThreeOriginalObservable

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule HardSphere
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalBoundaryCausality Section14TerminalTest
open Section14CausalNearEnvelope
open scoped ENNReal

noncomputable section
attribute [local instance 900] Fintype.ofFinite

private theorem real_of_weighted_nonnegative
    {value : ℝ≥0∞} {weight rhs : ℝ}
    (one : 1 ≤ weight) (nonnegative : 0 ≤ rhs)
    (estimate : value * ENNReal.ofReal weight ≤ ENNReal.ofReal rhs) :
    value ≠ ⊤ ∧ |value.toReal| * weight ≤ rhs := by
  have weightNonnegative : 0 ≤ weight := zero_le_one.trans one
  have weightOne : (1 : ℝ≥0∞) ≤ ENNReal.ofReal weight := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal one
  have finite : value ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((le_mul_of_one_le_right (zero_le : (0 : ℝ≥0∞) ≤ value) weightOne).trans estimate)
  have realEstimate := ENNReal.toReal_mono ENNReal.ofReal_ne_top estimate
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal weightNonnegative,
    ENNReal.toReal_ofReal nonnegative] at realEstimate
  exact ⟨finite, by simpa only [abs_of_nonneg ENNReal.toReal_nonneg] using realEstimate⟩

/-- Integrate the SAME complete original nonnegative Q at the actual
normal Three boundary, retaining its Gaussian and angular compensation.
Only the resulting numerical coefficient is enlarged from tau to Delta. -/
theorem exists_terminal_three_original_gaussian_bound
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
          ∀ (Delta tau : PositiveLayerWidth), (tau.1 : ℝ) ≤ (Delta.1 : ℝ) →
            ∀ (gamma : ℝ), 0 < gamma →
            ∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence)
              (inputs : ∀ part : TerminalComponent tree,
                Definition73RealAssociatedVariables d (terminalData tree part).incidence)
              (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞),
              Measurable Q → ∀ (B : ℝ), 0 ≤ B →
              (∀ state,
                let value := originalRead tree d terminal state
                Q state * ENNReal.ofReal
                  ((1 : ℝ) + ‖(value.1 (match side with
                    | .bottom => (presentations atom).bottomEdgeAtSlot 0
                    | .top => (presentations atom).topEdgeAtSlot 0)).2 -
                    (value.1 (match side with
                    | .bottom => (presentations atom).bottomEdgeAtSlot 1
                    | .top => (presentations atom).topEdgeAtSlot 1)).2‖) ≤
                  ENNReal.ofReal (B * Real.exp (-gamma * ‖(value.1 (match side with
                    | .bottom => (presentations atom).bottomEdgeAtSlot 1
                    | .top => (presentations atom).topEdgeAtSlot 1)).2‖ ^ 2))) →
              (∀ state, Q state ≠ 0 →
                (originalRead tree d terminal state).2 ∈
                  definition73RealAssociatedTimeDomain target.layers tau) →
              let localQ := fun state => Q (reassemble tree d fixed inputs terminal state)
              let native := source (terminalFixedParameters tree d fixed inputs terminal)
              Integrable (fun state => (localQ state).toReal) native ∧
                ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                  (∫⁻ state, localQ state ∂native) ≤
                  ENNReal.ofReal B * ENNReal.ofReal (Delta.1 : ℝ) * collisionLocalizationMass gamma d := by
  intro target schedule
  with_reducible obtain ⟨one, side, presentations, factory⟩ :=
    exists_terminal_three_original_angular_normal tree terminal shape
  refine ⟨one, side, presentations, ?_⟩
  intro d dimension epsilon positive
  obtain ⟨source, finite, joint, readback, normal⟩ := factory d dimension epsilon positive
  refine ⟨source, finite, joint, readback, ?_⟩
  intro Delta tau width gamma gammaPositive fixed inputs Q measurableQ B nonnegativeB weighted support localQ native
  let q := fun state => (Q state).toReal
  have converted (state) := real_of_weighted_nonnegative (le_add_of_nonneg_right (norm_nonneg _))
    (mul_nonneg nonnegativeB (Real.exp_nonneg _)) (weighted state)
  have realSupport (state) (nonzero : q state ≠ 0) : Q state ≠ 0 := by
    intro zero
    exact nonzero (by simp only [q, zero, ENNReal.toReal_zero])
  have result := normal tau gamma gammaPositive fixed inputs q
    (ENNReal.measurable_toReal.comp measurableQ) B nonnegativeB
    (fun state => (converted state).2)
    (fun state nonzero => support state (realSupport state nonzero))
  refine ⟨result.1, ?_⟩
  have same : (fun state => ENNReal.ofReal |q (reassemble tree d fixed inputs terminal state)|) =
      localQ := by
    funext state
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal (converted _).1
  have estimate := result.2.1
  rw [same] at estimate
  exact estimate.trans (mul_le_mul_left
    (mul_le_mul_right (ENNReal.ofReal_le_ofReal width) (ENNReal.ofReal B))
      (collisionLocalizationMass gamma d))

end

end Boltzmann.Estimates.Section92NormalThreeOriginalObservable
