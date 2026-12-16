module

public import Boltzmann.Estimates.ActualFixedTopOWeightedExternalPositionNormGain

/-!
# Actual O external-position weights with a measurable fixed-parameter center


Locked Proposition9.2(4)/(9.20) and its parameter convention in (9.14),
complete printed77--78. The original incident edge excludes TOP0 AND its
serial BOTTOM0. The external center is a measurable function of the
literal retained fixed-top tuple. The GLOBAL weight reads that function
at fixedTopReader state, with value one on the closed near ball and
epsilon^upsilon on its complement.

For EVERY supplied fixed tuple the actual retained-top readback theorem
freezes this center almost everywhere under that tuple's OWN source.
Thus the already proved constant-center O own-norm bound applies to the
SAME original Q and the SAME unweighted strict-D sharp ambient norm.
Its weighted source L1 and integral estimate transfer by actual source-AE
equality. No ambient-AE assertion is restricted to a singular source,
and no source law, finiteness, SFinite or integrability premise is added.

Measurability of the parameter function supplies global weight and output
measurability. The native fixed-top essential bound follows from the
every-fixed estimate, including norm zero without division. The existing
positive dimension/radius, exact max2 threshold, free upsilon, full real
near/far exponents, original phase boxes, inherited clock domain, labels
and epsilon normalization are unchanged. This is not an excluded O serial
edge, arbitrary Borel trace, physical Delta or weighted-profile assertion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFixedTopOWeightedParameterCenterNormGain

open Classical MeasureTheory RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

attribute [local instance 900] Fintype.ofFinite

/-- The legal original O external weight may use any measurable native
fixed-top center, with SAME unweighted sharp norm and every-fixed source L1. -/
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
    (edge : M.Edge)
    (incident : edge ∈ M.edgesAtAtom (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))))
    (notTop : edge ≠ (presentations (schedule.atomAt
      (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0)
    (notBottom : edge ≠ (presentations (schedule.atomAt
      (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0)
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
    let sharpQ := {state : Definition73AllEdgeRealAssociatedVariables d M |
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau}.indicator Q
    let W : Definition73AllEdgeRealAssociatedVariables d M → ℝ := fun state =>
      if ‖(state.1 edge).1 - center (fixedTopReader state)‖ ≤ epsilon ^ (1 - upsilon)
        then 1 else epsilon ^ upsilon
    let selected := fun state => W state * sharpQ state
    let source := retainedFixedTopKernel (d := d) schedule hpath presentations epsilon
    let output := fun fixed => definition73AssociatedEpsilonFactor d M epsilon *
      ∫ state, selected state ∂source fixed
    let gain := epsilon ^ upsilon *
      |Real.log epsilon| ^ (max (((d : ℝ) + 1) * max 0 Cv + 2) (((d : ℝ) + 1) * Cv + 1) + 1)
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
  let W : Definition73AllEdgeRealAssociatedVariables d M → ℝ := fun state =>
    if ‖(state.1 edge).1 - center (fixedTopReader state)‖ ≤ epsilon ^ (1 - upsilon)
      then 1 else epsilon ^ upsilon
  let selected := fun state => W state * sharpQ state
  let source := retainedFixedTopKernel (d := d) schedule hpath presentations epsilon
  let output := fun fixed => definition73AssociatedEpsilonFactor d M epsilon *
    ∫ state, selected state ∂source fixed
  let gain := epsilon ^ upsilon *
    |Real.log epsilon| ^ (max (((d : ℝ) + 1) * max 0 Cv + 2) (((d : ℝ) + 1) * Cv + 1) + 1)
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
  have measurableWeight : Measurable W :=
    Measurable.ite measurableNear measurable_const measurable_const
  have measurableSelected : Measurable selected := measurableWeight.mul measurableSharp
  have measurableOutput : Measurable output :=
    measurable_const.mul measurableSelected.stronglyMeasurable.integral_kernel.measurable
  have pointwise (fixed : FixedTopPhase d M) :
      Integrable selected (source fixed) ∧ |output fixed| ≤ gain * B := by
    let frozenW : Definition73AllEdgeRealAssociatedVariables d M → ℝ := fun state =>
      if ‖(state.1 edge).1 - center fixed‖ ≤ epsilon ^ (1 - upsilon)
        then 1 else epsilon ^ upsilon
    have equalOnSource : (fun state => frozenW state * sharpQ state) =ᵐ[source fixed]
        selected := by
      filter_upwards [retainedFixedTopKernel_ae_readback
        schedule hpath presentations epsilon fixed] with state readback
      simp only [selected, frozenW, W, readback]
    have estimate :=
      (ActualFixedTopOWeightedExternalPositionNormGain.measurable_output_and_ambient_norm_gain
        hd schedule hpath presentations one top_shape fixed_shape hO
        edge incident notTop notBottom layers tau he hsmall
        upsilon hupsilon Cx Cv centers (center fixed) Q continuousQ compactQ support).2.2.1 fixed
    change Integrable (fun state => frozenW state * sharpQ state) (source fixed) ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, frozenW state * sharpQ state ∂source fixed| ≤ gain * B at estimate
    refine ⟨estimate.1.congr equalOnSource, ?_⟩
    rw [integral_congr_ae equalOnSource] at estimate
    exact estimate.2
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

end Boltzmann.Molecule.ActualFixedTopOWeightedParameterCenterNormGain
