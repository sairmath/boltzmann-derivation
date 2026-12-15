module

public import Boltzmann.Molecule.ActualSingleFixedComponentPresentation
public import Boltzmann.Molecule.ActualSingleFixedNativeChart
public import Boltzmann.Estimates.ActualOneFixedOriginalSupportLogBound
public import Boltzmann.Estimates.ActualOneFixedTopLayerBound
public import Boltzmann.Molecule.OriginalSharpRawAmbientNorm
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# The actual whole-{3} component: native sharp-input logarithmic bound


Locked Definition 8.11(2) and Proposition 9.1(2), printed pages 71 and
75--77. The literal whole-{3} predicate on the SAME canonical complete
component derives the sole atom, unique original fixed port, its actual
side, a genuine presentation family and both exhaustive end carriers.
That family is chosen before dimension and epsilon. On the derived side,
the existing retained kernel is pulled back by the scalar-one ALL-fixed
chart, before the layer width or any test is chosen. Its arbitrary
measurable ALL-fixed/raw-state joint identity is retained explicitly.

For a continuous compact original raw test, cut by the inherited target
layers' strict D, the SAME sharp test's own native ambient infinity norm
is a proved pointwise bound, including norm zero. Original phase boxes
are required only where Q is nonzero inside D. The two actual retained
side estimates have the same coefficient 2*tau*sphereMass*c_d and the
same real logarithmic exponent. Their exact threshold absorbs that
coefficient, with no inverse epsilon factor or additional weak event.

Every native ALL-fixed tuple has unscaled source L1 and the coefficient-
one signed normalized bound. The output is measurable and has the stated
native ALL-fixed essential bound. No numerical B, source L1, finite mass,
source identity, atom count, fixed side/port, presentation, end carrier,
fullness or no-empty premise is supplied. Unselected source components,
including isolated empty edges, are untouched. This is the continuous
compact sharp-input event-free estimate, not an arbitrary measurable
trace theorem, conditional uniqueness, a physical Delta identification,
an angular-formula restatement or complete Proposition 9.2.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSingleFixedComponentSharpLogBound

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedBottomDisintegration RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

attribute [local instance 900] Fintype.ofFinite

/-- Actual whole-{3} data supplies a genuine ALL-fixed source, its complete
joint law and the event-free output bound by the SAME sharp input's own norm. -/
theorem exists_actual_joint_kernel_and_sharp_log_bound
    (sourceData : MoleculeData) (wellFormed : sourceData.WellFormed)
    (component : sourceData.incidence.MoleculeComponent)
    (schedule :
      (componentRestrictionData sourceData wellFormed {component}).incidence.Definition73AtomLinearization)
    (shape : (componentRestrictionData sourceData wellFormed {component}).incidence.PieceIsThree
      Finset.univ Finset.univ) :
    let target := componentRestrictionData sourceData wellFormed {component}
    ∃ presentations : target.incidence.Definition73AtomBranchPresentationFamily,
      ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
        ∃ source : Kernel (Definition73FixedPhaseConfiguration d target.incidence)
          (Definition73AllEdgeRealAssociatedVariables d target.incidence),
          (∀ T : Definition73FixedPhaseConfiguration d target.incidence ×
              Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
            Measurable T →
              (∫⁻ state, T (definition73RestrictFixedPhase d target.incidence state.1, state)
                ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
                ∫⁻ fixed : Definition73FixedPhaseConfiguration d target.incidence,
                  ∫⁻ state, T (fixed, state) ∂source fixed ∂volume) ∧
          ∀ (tau : PositiveLayerWidth),
            epsilon ≤ Real.exp (-(max 1
              (2 * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
                (Estimates.euclideanBallVolumeConstant d).toReal))) →
            ∀ (Cx Cv : ℝ) (centers : target.incidence.Edge → Position d)
              (Q : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ),
              Continuous Q → HasCompactSupport Q →
              (∀ state, Q state ≠ 0 →
                state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau →
                ∀ edge : target.incidence.Edge,
                  ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
                  ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) →
              let rawAmbient :=
                (volume : Measure (Definition73AllEdgePhaseConfiguration d target.incidence)).prod
                  (volume : Measure (Definition73RealAtomTimes target.incidence))
              let sharpQ := {state : Definition73AllEdgeRealAssociatedVariables d target.incidence |
                state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau}.indicator Q
              let output := fun fixed => definition73AssociatedEpsilonFactor d target.incidence epsilon *
                ∫ state, sharpQ state ∂source fixed
              MemLp sharpQ ∞ rawAmbient ∧ Measurable output ∧
                (∀ fixed, Integrable sharpQ (source fixed) ∧
                  |output fixed| ≤ lpNorm sharpQ ∞ rawAmbient *
                    |Real.log epsilon| ^ (((d : ℝ) + 1) * Cv + 1)) ∧
                eLpNorm output ∞
                    (volume : Measure (Definition73FixedPhaseConfiguration d target.incidence)) ≤
                  ENNReal.ofReal (lpNorm sharpQ ∞ rawAmbient *
                    |Real.log epsilon| ^ (((d : ℝ) + 1) * Cv + 1)) := by
  let target := componentRestrictionData sourceData wellFormed {component}
  let hpath : target.incidence.LinePathWellFormed :=
    (ComponentRestrictionConstruction.canonicalRestrictionWellFormed
      wellFormed {component}).linePathWellFormed
  obtain ⟨one, _port, presentations, _atAtom, _fixedForm, _uniqueFixed,
      sides, bottom_shape, top_shape⟩ :=
    ActualSingleFixedComponentPresentation.exists_original_single_fixed_family_and_carriers
      sourceData wellFormed component schedule shape
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  refine ⟨presentations, ?_⟩
  intro d hd epsilon he
  have actual :
      ∃ source : Kernel (Definition73FixedPhaseConfiguration d target.incidence)
          (Definition73AllEdgeRealAssociatedVariables d target.incidence),
        (∀ T : Definition73FixedPhaseConfiguration d target.incidence ×
            Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
          Measurable T →
            (∫⁻ state, T (definition73RestrictFixedPhase d target.incidence state.1, state)
              ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
              ∫⁻ fixed : Definition73FixedPhaseConfiguration d target.incidence,
                ∫⁻ state, T (fixed, state) ∂source fixed ∂volume) ∧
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
            ∀ fixed, Integrable Q (source fixed) ∧
              |definition73AssociatedEpsilonFactor d target.incidence epsilon *
                ∫ state, Q state ∂source fixed| ≤
                B * |Real.log epsilon| ^ (((d : ℝ) + 1) * Cv + 1) := by
    rcases sides with ⟨_side, _portRead, fixed_shape⟩ | ⟨_side, _portRead, fixed_shape⟩
    · let chart := ActualSingleFixedNativeChart.fixedTopChart
        atom presentations fixed_shape d
      refine ⟨(retainedFixedTopKernel (d := d) schedule hpath presentations epsilon).comap
        chart chart.measurable, ?_, ?_⟩
      · intro T hT
        exact ActualSingleFixedNativeChart.lintegral_joint_allFixed_retainedTop_test
          atom presentations fixed_shape schedule hpath hd he hT
      · intro tau hsmall Cx Cv centers Q hQ B hB bound support fixed
        exact ActualOneFixedTopLayerBound.integrable_and_abs_normalizedIntegral_le_layer_log
          hd schedule hpath presentations one top_shape fixed_shape target.layers tau
          he hsmall (chart fixed) Cx Cv centers Q hQ B hB bound support
    · let chart := ActualSingleFixedNativeChart.fixedBottomChart
        atom presentations fixed_shape d
      refine ⟨(retainedFixedBottomKernel (d := d) schedule presentations epsilon).comap
        chart chart.measurable, ?_, ?_⟩
      · intro T hT
        exact ActualSingleFixedNativeChart.lintegral_joint_allFixed_retainedBottom_test
          atom presentations fixed_shape schedule hpath epsilon hT
      · intro tau hsmall Cx Cv centers Q hQ B hB bound support fixed
        exact ActualOneFixedOriginalSupportLogBound.integrable_and_abs_normalizedIntegral_le_original_support_log
          hd schedule hpath presentations one bottom_shape fixed_shape target.layers tau
          he hsmall (chart fixed) Cx Cv centers Q hQ B hB bound support
  obtain ⟨source, joint, sourceBound⟩ := actual
  refine ⟨source, joint, ?_⟩
  intro tau hsmall Cx Cv centers Q continuousQ compactQ support
  let rawAmbient :=
    (volume : Measure (Definition73AllEdgePhaseConfiguration d target.incidence)).prod
      (volume : Measure (Definition73RealAtomTimes target.incidence))
  let timeEvent := {state : Definition73AllEdgeRealAssociatedVariables d target.incidence |
    state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau}
  let sharpQ := timeEvent.indicator Q
  let output := fun fixed => definition73AssociatedEpsilonFactor d target.incidence epsilon *
    ∫ state, sharpQ state ∂source fixed
  let B := lpNorm sharpQ ∞ rawAmbient
  have ambientFacts := OriginalSharpRawAmbientNorm.memLp_and_pointwise_bound
    d target.incidence target.layers tau Q continuousQ compactQ
  have nonnegativeB : 0 ≤ B := lpNorm_nonneg
  have measurableTime : MeasurableSet timeEvent :=
    (measurableSet_definition73RealAssociatedTimeDomain target.layers tau).preimage measurable_snd
  have measurableSharp : Measurable sharpQ := continuousQ.measurable.indicator measurableTime
  have measurableOutput : Measurable output :=
    measurable_const.mul measurableSharp.stronglyMeasurable.integral_kernel.measurable
  have sharpSupport (state) (nonzero : sharpQ state ≠ 0) :
      state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
      ∀ edge : target.incidence.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv := by
    have member : state ∈ timeEvent := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside Q)
    have original : Q state ≠ 0 := by
      simpa only [sharpQ, Set.indicator_of_mem member] using nonzero
    exact ⟨member, support state original member⟩
  have pointwise (fixed : Definition73FixedPhaseConfiguration d target.incidence) :
      Integrable sharpQ (source fixed) ∧
        |output fixed| ≤ B * |Real.log epsilon| ^ (((d : ℝ) + 1) * Cv + 1) :=
    sourceBound tau hsmall Cx Cv centers sharpQ measurableSharp B nonnegativeB
      ambientFacts.2 sharpSupport fixed
  refine ⟨ambientFacts.1, measurableOutput, pointwise, ?_⟩
  rw [eLpNorm_exponent_top measurableOutput.aestronglyMeasurable]
  apply eLpNormEssSup_le_of_ae_bound
  exact Filter.Eventually.of_forall fun fixed => by
    simpa only [Real.norm_eq_abs] using (pointwise fixed).2

end

end Boltzmann.Molecule.ActualSingleFixedComponentSharpLogBound
