module

public import Boltzmann.Estimates.ActualFixedTopOPositionEventGain
public import Boltzmann.Molecule.OriginalSharpRawAmbientNorm
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# The original O-legal position-event output and the SAME sharp input norm


Locked Proposition 9.2(1), the fourth alternative in (9.14), complete
printed pages 75--78. The original position witness varies with the state;
both unordered serial pairs are excluded literally by legalPair. The
SAME continuous compact base Q is cut by original strict D, and its OWN
unselected sharp-input ambient infinity norm bounds EVERY raw point.

The actual O position-event estimate derives source L1 at EVERY fixed
TOP0 tuple, using its already proved source-AE position identities.
The normalized selected output is globally measurable and has the native
fixed-top essential bound. The exact full-tube dimension/tau threshold
and real exponent (d+1)*max(0,Cv)+2 remain, with no finite-sum loss and
no restrictions on the sign of Cv.

No numerical B, source L1, finite mass, source/readback law or ambient-AE
trace is assumed. This is not the selected test's own norm, a C result,
a supported-unselected endpoint, a profile claim or full Proposition 9.2.
The separate O module avoids combining formal and scratch support modules.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFixedTopOPositionNormGain

open MeasureTheory RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

attribute [local instance 900] Fintype.ofFinite

/-- The original O-legal position-event restriction retains its no-sum-loss
gain with the SAME unselected sharp input's own ambient norm. -/
theorem measurable_output_and_ambient_norm_gain
    {M : RawIncidence} {d : ℕ} (hd : 0 < d)
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (top_shape : ∀ edge : M.Edge, M.IsTopEnd edge ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0)
    (hO : M.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .O)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall : epsilon ≤ Real.exp (-(max 1
      ((HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (Estimates.euclideanBallVolumeConstant d).toReal *
        (4 + (2 : ℝ) ^ d *
          (8 * (1 + 1 / Real.log 2) + 2 * (tau.1 : ℝ)))))))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (Cx Cv : ℝ) (centers : M.Edge → Position d)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau →
      ∀ edge : M.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) :
    let rawAmbient := (volume : Measure (Definition73AllEdgePhaseConfiguration d M)).prod
      (volume : Measure (Definition73RealAtomTimes M))
    let sharpQ := {state : Definition73AllEdgeRealAssociatedVariables d M |
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau}.indicator Q
    let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
    let p := presentations atom
    let event : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
      {state | ∃ edge edge' : M.Edge, edge ∈ M.edgesAtAtom atom ∧
        edge' ∈ M.edgesAtAtom atom ∧ ActualOCompositeWeakEvent.legalPair p edge edge' ∧
        ‖(state.1 edge).1 - (state.1 edge').1‖ ≤ epsilon ^ (1 - upsilon)}
    let selected := event.indicator sharpQ
    let source := retainedFixedTopKernel (d := d) schedule hpath presentations epsilon
    let output := fun fixed => definition73AssociatedEpsilonFactor d M epsilon *
      ∫ state, selected state ∂source fixed
    let gain := epsilon ^ upsilon *
      |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 2)
    MemLp sharpQ ∞ rawAmbient ∧ Measurable output ∧
      (∀ fixed, Integrable selected (source fixed) ∧
        |output fixed| ≤ gain * lpNorm sharpQ ∞ rawAmbient) ∧
      eLpNorm output ∞ (volume : Measure (FixedTopPhase d M)) ≤
        ENNReal.ofReal gain * eLpNorm sharpQ ∞ rawAmbient := by
  let rawAmbient := (volume : Measure (Definition73AllEdgePhaseConfiguration d M)).prod
    (volume : Measure (Definition73RealAtomTimes M))
  let timeEvent := {state : Definition73AllEdgeRealAssociatedVariables d M |
    state.2 ∈ definition73RealAssociatedTimeDomain layers tau}
  let sharpQ := timeEvent.indicator Q
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let p := presentations atom
  let event : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
    {state | ∃ edge edge' : M.Edge, edge ∈ M.edgesAtAtom atom ∧
      edge' ∈ M.edgesAtAtom atom ∧ ActualOCompositeWeakEvent.legalPair p edge edge' ∧
      ‖(state.1 edge).1 - (state.1 edge').1‖ ≤ epsilon ^ (1 - upsilon)}
  let selected := event.indicator sharpQ
  let source := retainedFixedTopKernel (d := d) schedule hpath presentations epsilon
  let output := fun fixed => definition73AssociatedEpsilonFactor d M epsilon *
    ∫ state, selected state ∂source fixed
  let gain := epsilon ^ upsilon *
    |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 2)
  let B := lpNorm sharpQ ∞ rawAmbient
  have ambientFacts := OriginalSharpRawAmbientNorm.memLp_and_pointwise_bound
    d M layers tau Q continuousQ compactQ
  have nonnegativeB : 0 ≤ B := lpNorm_nonneg
  have measurableTime : MeasurableSet timeEvent :=
    (measurableSet_definition73RealAssociatedTimeDomain layers tau).preimage measurable_snd
  have measurableSharp : Measurable sharpQ := continuousQ.measurable.indicator measurableTime
  have measurableEvent : MeasurableSet event := by
    simp only [event, Set.ofPred_exists, Set.ofPred_and]
    exact MeasurableSet.iUnion fun edge => MeasurableSet.iUnion fun edge' =>
      (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
        ((MeasurableSet.const _).inter
          (measurableSet_le
            (show Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
              ‖(state.1 edge).1 - (state.1 edge').1‖) from by fun_prop)
            measurable_const)))
  have measurableSelected : Measurable selected := measurableSharp.indicator measurableEvent
  have measurableOutput : Measurable output :=
    measurable_const.mul measurableSelected.stronglyMeasurable.integral_kernel.measurable
  have sharpSupport (state) (nonzero : sharpQ state ≠ 0) :
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      (∀ edge : M.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) := by
    have member : state ∈ timeEvent := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside Q)
    have original : Q state ≠ 0 := by
      simpa only [sharpQ, Set.indicator_of_mem member] using nonzero
    exact ⟨member, support state original member⟩
  have pointwise (fixed : FixedTopPhase d M) :
      Integrable selected (source fixed) ∧ |output fixed| ≤ gain * B := by
    have estimate :=
      ActualFixedTopOPositionEventGain.integrable_and_abs_normalizedIntegral_le_O_weak_position_event_log
        hd schedule hpath presentations one top_shape fixed_shape hO layers tau he hsmall
        upsilon hupsilon fixed Cx Cv centers sharpQ measurableSharp
        B nonnegativeB ambientFacts.2 sharpSupport
    exact ⟨estimate.1, estimate.2.trans_eq (by dsimp only [gain]; ring)⟩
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

end Boltzmann.Molecule.ActualFixedTopOPositionNormGain
