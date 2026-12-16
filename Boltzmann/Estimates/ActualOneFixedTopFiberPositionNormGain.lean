module

public import Boltzmann.Estimates.ActualOneFixedTopExternalPositionLogGain
public import Boltzmann.Molecule.OriginalSharpRawAmbientNorm
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# The actual second-TOP position center may depend on the fixed tuple


Locked Proposition 9.2(1), the external-position alternative of (9.14)
and (9.15), printed pages 77--78. The external center is an ARBITRARY
function of the literal original fixed-top reader, with no measurability
assumption on that function. Only the actual second top slot is selected.

For each fixed tuple, its constant-center near-position event is
measurable. The SAME original sharp-D test is bounded at every raw point
by its OWN native ambient infinity norm. The actual top1 position-log
provider gives L1 and a bound for the selected test. The proved EVERY-input
fixed-top source readback identifies this selection with sharpQ SOURCE-
almost everywhere. No ambient almost-everywhere bound is restricted to a
singular source, and no source identity is assumed.

The final output integrates globally measurable sharpQ, not the potentially
nonmeasurable parameterized family of selections. Original D, all original
phase boxes, BOTH C/O clock conventions, free real upsilon and arbitrary
real Cx/Cv remain; negative Cv is retained by the full max(0,Cv) exponent.
The threshold depends only on d and tau, before the center, fixed tuple,
exponents and test vary. No numerical B, L1, finite-source or measurable-
center premise is supplied. This is the continuous compact sharp subclass
and top1 near-position branch, not near/far weighting, other legal slots,
arbitrary measurable trace, unrestricted Delta or full Proposition 9.2.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOneFixedTopFiberPositionNormGain

open MeasureTheory RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

attribute [local instance 900] Fintype.ofFinite

/-- Actual retained-top source readback permits an arbitrary fixed-tuple
position center, with the SAME sharp original test and its own norm. -/
theorem measurable_output_and_ambient_norm_gain
    {M : RawIncidence} {d : ℕ} (hd : 0 < d)
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (top_shape : ∀ edge : M.Edge, M.IsTopEnd edge ↔
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall : epsilon ≤ Real.exp (-(max 1
      ((HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (Estimates.euclideanBallVolumeConstant d).toReal *
        (4 + (2 : ℝ) ^ d *
          (8 * (1 + 1 / Real.log 2) + 2 * (tau.1 : ℝ)))))))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (center : FixedTopPhase d M → Position d)
    (Cx Cv : ℝ) (centers : M.Edge → Position d)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau →
      (∀ edge : M.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) ∧
      ‖(state.1 ((presentations (schedule.atomAt
          (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 1)).1 -
          center (fixedTopReader state)‖ ≤ epsilon ^ (1 - upsilon)) :
    let rawAmbient := (volume : Measure (Definition73AllEdgePhaseConfiguration d M)).prod
      (volume : Measure (Definition73RealAtomTimes M))
    let sharpQ := {state : Definition73AllEdgeRealAssociatedVariables d M |
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau}.indicator Q
    let source := retainedFixedTopKernel (d := d) schedule hpath presentations epsilon
    let output := fun fixed => definition73AssociatedEpsilonFactor d M epsilon *
      ∫ state, sharpQ state ∂source fixed
    let gain := epsilon ^ upsilon *
      |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 2)
    MemLp sharpQ ∞ rawAmbient ∧ Measurable output ∧
      (∀ fixed, Integrable sharpQ (source fixed) ∧
        |output fixed| ≤ gain * lpNorm sharpQ ∞ rawAmbient) ∧
      eLpNorm output ∞ (volume : Measure (FixedTopPhase d M)) ≤
        ENNReal.ofReal gain * eLpNorm sharpQ ∞ rawAmbient := by
  let rawAmbient := (volume : Measure (Definition73AllEdgePhaseConfiguration d M)).prod
    (volume : Measure (Definition73RealAtomTimes M))
  let timeEvent := {state : Definition73AllEdgeRealAssociatedVariables d M |
    state.2 ∈ definition73RealAssociatedTimeDomain layers tau}
  let sharpQ := timeEvent.indicator Q
  let atom := schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount)
  let second := (presentations atom).topEdgeAtSlot 1
  let source := retainedFixedTopKernel (d := d) schedule hpath presentations epsilon
  let output := fun fixed => definition73AssociatedEpsilonFactor d M epsilon *
    ∫ state, sharpQ state ∂source fixed
  let gain := epsilon ^ upsilon *
    |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 2)
  let B := lpNorm sharpQ ∞ rawAmbient
  have ambientFacts := OriginalSharpRawAmbientNorm.memLp_and_pointwise_bound
    d M layers tau Q continuousQ compactQ
  have nonnegativeB : 0 ≤ B := lpNorm_nonneg
  have measurableTime : MeasurableSet timeEvent :=
    (measurableSet_definition73RealAssociatedTimeDomain layers tau).preimage measurable_snd
  have measurableSharp : Measurable sharpQ := continuousQ.measurable.indicator measurableTime
  have measurableOutput : Measurable output :=
    measurable_const.mul measurableSharp.stronglyMeasurable.integral_kernel.measurable
  have sharpSupport (state) (nonzero : sharpQ state ≠ 0) :
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      (∀ edge : M.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) ∧
      ‖(state.1 second).1 - center (fixedTopReader state)‖ ≤
        epsilon ^ (1 - upsilon) := by
    have member : state ∈ timeEvent := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside Q)
    have original : Q state ≠ 0 := by
      simpa only [sharpQ, Set.indicator_of_mem member] using nonzero
    exact ⟨member, support state original member⟩
  have pointwise (fixed : FixedTopPhase d M) :
      Integrable sharpQ (source fixed) ∧ |output fixed| ≤ gain * B := by
    let event := {state : Definition73AllEdgeRealAssociatedVariables d M |
      ‖(state.1 second).1 - center fixed‖ ≤ epsilon ^ (1 - upsilon)}
    let selected := event.indicator sharpQ
    have measurableEvent : MeasurableSet event := by
      dsimp only [event]
      exact measurableSet_le (by fun_prop) measurable_const
    have measurableSelected : Measurable selected := measurableSharp.indicator measurableEvent
    have selectedBound (state) : |selected state| ≤ B := by
      by_cases member : state ∈ event
      · simpa only [selected, Set.indicator_of_mem member] using ambientFacts.2 state
      · simpa only [selected, Set.indicator_of_notMem member, abs_zero] using nonnegativeB
    have selectedSupport (state) (nonzero : selected state ≠ 0) :
        state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
        (∀ edge : M.Edge,
          ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
          ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) ∧
        ‖(state.1 second).1 - center fixed‖ ≤ epsilon ^ (1 - upsilon) := by
      have member : state ∈ event := by
        by_contra outside
        exact nonzero (Set.indicator_of_notMem outside sharpQ)
      have sharpNonzero : sharpQ state ≠ 0 := by
        simpa only [selected, Set.indicator_of_mem member] using nonzero
      have facts := sharpSupport state sharpNonzero
      exact ⟨facts.1, facts.2.1, member⟩
    have equalOnSource : selected =ᵐ[source fixed] sharpQ := by
      filter_upwards [retainedFixedTopKernel_ae_readback
        schedule hpath presentations epsilon fixed] with state readback
      by_cases nonzero : sharpQ state ≠ 0
      · have member : state ∈ event := by
          change ‖(state.1 second).1 - center fixed‖ ≤ epsilon ^ (1 - upsilon)
          simpa only [readback] using (sharpSupport state nonzero).2.2
        exact Set.indicator_of_mem member sharpQ
      · have zero : sharpQ state = 0 := not_ne_iff.mp nonzero
        by_cases member : state ∈ event
        · exact Set.indicator_of_mem member sharpQ
        · change event.indicator sharpQ state = sharpQ state
          rw [Set.indicator_of_notMem member sharpQ, zero]
    have estimate :=
      ActualOneFixedTopExternalPositionLogGain.integrable_and_abs_normalizedIntegral_le_top_position_log
        hd schedule hpath presentations one top_shape fixed_shape layers tau he hsmall
        upsilon hupsilon fixed Cx Cv centers (center fixed) selected measurableSelected
        B nonnegativeB selectedBound selectedSupport
    refine ⟨estimate.1.congr equalOnSource, ?_⟩
    have integralBound := estimate.2
    rw [integral_congr_ae equalOnSource] at integralBound
    exact integralBound.trans_eq (by dsimp only [gain]; ring)
  refine ⟨ambientFacts.1, measurableOutput, pointwise, ?_⟩
  have bounded : eLpNorm output ∞ (volume : Measure (FixedTopPhase d M)) ≤
      ENNReal.ofReal (gain * B) := by
    rw [eLpNorm_exponent_top measurableOutput.aestronglyMeasurable]
    apply eLpNormEssSup_le_of_ae_bound
    exact Filter.Eventually.of_forall fun fixed => by
      simpa only [Real.norm_eq_abs] using (pointwise fixed).2
  have scalar : ENNReal.ofReal (gain * B) =
      ENNReal.ofReal gain * eLpNorm sharpQ ∞ rawAmbient := by
    rw [mul_comm gain B, ENNReal.ofReal_mul nonnegativeB]
    change ENNReal.ofReal (lpNorm sharpQ ∞ rawAmbient) * ENNReal.ofReal gain = _
    rw [ofReal_lpNorm ambientFacts.1, mul_comm]
  exact bounded.trans_eq scalar

end

end Boltzmann.Molecule.ActualOneFixedTopFiberPositionNormGain
