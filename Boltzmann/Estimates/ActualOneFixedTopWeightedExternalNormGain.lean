module

public import Boltzmann.Estimates.ActualOneFixedTopWeightedExternalPositionLogGain
public import Boltzmann.Molecule.OriginalSharpRawAmbientNorm
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Actual fixed-TOP weighted output with its own sharp ambient norm


Locked Proposition9.2(4)/(9.20), printed77--78. This is the literal second
original TOP edge near a measurable function of the actual fixed-top
reader. The near ball is closed; its complement has weight epsilon^upsilon.
The SAME original continuous compact base is restricted to original open D,
and its unweighted sharp test's OWN ambient norm bounds every raw point.
No ambient almost-everywhere bound is restricted to the singular source.

The measurable global raw weight reads the actual fixed tuple. On each
source fiber, genuine retained-top readback equates it almost everywhere
to the constant-center weight covered by the actual near/far estimate.
Weighted source L1, normalized pointwise gain, measurable output and its
native fixed-top essential bound follow. Thresholds depend only on d and
fixed tau, before exponents, centers, fixed tuples and tests vary. Both C
and O, original D/all boxes, real negative Cv and native measures remain.

Only this legal top1 weighted external-position case is addressed. No
input source L1, finite-source or source-law premise, arbitrary Borel trace,
other-slot/pair law, unrestricted Delta or full P9.2/Section6 claim is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOneFixedTopWeightedExternalNormGain

open MeasureTheory RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

attribute [local instance 900] Fintype.ofFinite

/-- The literal near/far external weight has actual source L1 and an
own-sharp-norm gain, including measurable retained-parameter centers. -/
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
    (layers : LayerData M) (tau : PositiveLayerWidth)
    {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall :
      let sigma := (HardSphere.collisionSphereMeasure d Set.univ).toReal
      let c := (Estimates.euclideanBallVolumeConstant d).toReal
      let nearCoefficient := sigma * c *
        (4 + (2 : ℝ) ^ d * (8 * (1 + 1 / Real.log 2) + 2 * (tau.1 : ℝ)))
      let baseCoefficient := 2 * (tau.1 : ℝ) * sigma * c
      epsilon ≤ Real.exp (-(max 2 (max nearCoefficient baseCoefficient))))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (Cx Cv : ℝ) (centers : M.Edge → Position d)
    (center : FixedTopPhase d M → Position d) (measurableCenter : Measurable center)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau →
      ∀ edge : M.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) :
    let rawAmbient := (volume : Measure (Definition73AllEdgePhaseConfiguration d M)).prod
      (volume : Measure (Definition73RealAtomTimes M))
    let p := presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))
    let edge := p.topEdgeAtSlot 1
    let sharpQ := {state : Definition73AllEdgeRealAssociatedVariables d M |
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau}.indicator Q
    let W : Definition73AllEdgeRealAssociatedVariables d M → ℝ := fun state =>
      if ‖(state.1 edge).1 - center (fixedTopReader state)‖ ≤ epsilon ^ (1 - upsilon)
        then 1 else epsilon ^ upsilon
    let source := retainedFixedTopKernel (d := d) schedule hpath presentations epsilon
    let output := fun fixed => definition73AssociatedEpsilonFactor d M epsilon *
      ∫ state, W state * sharpQ state ∂source fixed
    let P := max (((d : ℝ) + 1) * max 0 Cv + 2) (((d : ℝ) + 1) * Cv + 1)
    let gain := epsilon ^ upsilon * |Real.log epsilon| ^ (P + 1)
    MemLp sharpQ ∞ rawAmbient ∧ Measurable output ∧
      (∀ fixed, Integrable (fun state => W state * sharpQ state) (source fixed) ∧
        |output fixed| ≤ gain * lpNorm sharpQ ∞ rawAmbient) ∧
      eLpNorm output ∞ (volume : Measure (FixedTopPhase d M)) ≤
        ENNReal.ofReal gain * eLpNorm sharpQ ∞ rawAmbient := by
  let rawAmbient := (volume : Measure (Definition73AllEdgePhaseConfiguration d M)).prod
    (volume : Measure (Definition73RealAtomTimes M))
  let p := presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))
  let edge := p.topEdgeAtSlot 1
  let timeEvent := {state : Definition73AllEdgeRealAssociatedVariables d M |
    state.2 ∈ definition73RealAssociatedTimeDomain layers tau}
  let sharpQ := timeEvent.indicator Q
  let W : Definition73AllEdgeRealAssociatedVariables d M → ℝ := fun state =>
    if ‖(state.1 edge).1 - center (fixedTopReader state)‖ ≤ epsilon ^ (1 - upsilon)
      then 1 else epsilon ^ upsilon
  let source := retainedFixedTopKernel (d := d) schedule hpath presentations epsilon
  let output := fun fixed => definition73AssociatedEpsilonFactor d M epsilon *
    ∫ state, W state * sharpQ state ∂source fixed
  let P := max (((d : ℝ) + 1) * max 0 Cv + 2) (((d : ℝ) + 1) * Cv + 1)
  let gain := epsilon ^ upsilon * |Real.log epsilon| ^ (P + 1)
  let B := lpNorm sharpQ ∞ rawAmbient
  have ambientFacts := OriginalSharpRawAmbientNorm.memLp_and_pointwise_bound
    d M layers tau Q continuousQ compactQ
  have measurableTime : MeasurableSet timeEvent :=
    (measurableSet_definition73RealAssociatedTimeDomain layers tau).preimage measurable_snd
  have measurableSharp : Measurable sharpQ := continuousQ.measurable.indicator measurableTime
  have measurableNear : MeasurableSet
      {state : Definition73AllEdgeRealAssociatedVariables d M |
        ‖(state.1 edge).1 - center (fixedTopReader state)‖ ≤ epsilon ^ (1 - upsilon)} :=
    measurableSet_le
      ((((measurable_pi_apply edge).comp measurable_fst).fst.sub
        (measurableCenter.comp measurable_fixedTopReader)).norm) measurable_const
  have measurableW : Measurable W :=
    Measurable.ite measurableNear measurable_const measurable_const
  have measurableOutput : Measurable output :=
    measurable_const.mul (measurableW.mul measurableSharp).stronglyMeasurable.integral_kernel.measurable
  have sharpSupport (state) (nonzero : sharpQ state ≠ 0) :
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      (∀ original : M.Edge,
        ‖(state.1 original).1 - centers original‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(state.1 original).2‖ ≤ |Real.log epsilon| ^ Cv) := by
    have member : state ∈ timeEvent := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside Q)
    have original : Q state ≠ 0 := by
      simpa only [sharpQ, Set.indicator_of_mem member] using nonzero
    exact ⟨member, support state original member⟩
  have pointwise (fixed : FixedTopPhase d M) :
      Integrable (fun state => W state * sharpQ state) (source fixed) ∧
      |output fixed| ≤ gain * B := by
    let frozenW : Definition73AllEdgeRealAssociatedVariables d M → ℝ := fun state =>
      if ‖(state.1 edge).1 - center fixed‖ ≤ epsilon ^ (1 - upsilon)
        then 1 else epsilon ^ upsilon
    have equalOnSource : (fun state => frozenW state * sharpQ state) =ᵐ[source fixed]
        (fun state => W state * sharpQ state) := by
      filter_upwards [retainedFixedTopKernel_ae_readback
        schedule hpath presentations epsilon fixed] with state readback
      simp only [frozenW, W, readback]
    have estimate :=
      ActualOneFixedTopWeightedExternalPositionLogGain.integrable_and_abs_normalizedIntegral_le_weighted_external_position_log
        hd schedule hpath presentations one top_shape fixed_shape layers tau
        he hsmall upsilon hupsilon fixed Cx Cv centers (center fixed) sharpQ measurableSharp
        B lpNorm_nonneg ambientFacts.2 sharpSupport
    change Integrable (fun state => frozenW state * sharpQ state) (source fixed) ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, frozenW state * sharpQ state ∂source fixed| ≤
        epsilon ^ upsilon * B * |Real.log epsilon| ^ (P + 1) at estimate
    refine ⟨estimate.1.congr equalOnSource, ?_⟩
    rw [integral_congr_ae equalOnSource] at estimate
    exact estimate.2.trans_eq (by dsimp only [gain]; ring)
  refine ⟨ambientFacts.1, measurableOutput, pointwise, ?_⟩
  have bounded : eLpNorm output ∞ (volume : Measure (FixedTopPhase d M)) ≤
      ENNReal.ofReal (gain * B) := by
    rw [eLpNorm_exponent_top measurableOutput.aestronglyMeasurable]
    apply eLpNormEssSup_le_of_ae_bound
    exact Filter.Eventually.of_forall fun fixed => by
      simpa only [Real.norm_eq_abs] using (pointwise fixed).2
  have scalar : ENNReal.ofReal (gain * B) =
      ENNReal.ofReal gain * eLpNorm sharpQ ∞ rawAmbient := by
    rw [mul_comm gain B, ENNReal.ofReal_mul lpNorm_nonneg]
    rw [ofReal_lpNorm ambientFacts.1, mul_comm]
  exact bounded.trans_eq scalar

end

end Boltzmann.Molecule.ActualOneFixedTopWeightedExternalNormGain
