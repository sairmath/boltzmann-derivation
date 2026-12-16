module

public import Boltzmann.Estimates.ActualFixedTopCWeightedExternalPositionNormGain

/-!
# Original C external weights with a measurable retained-parameter center


Locked Proposition9.2(1),(4), equations (9.14),(9.20), complete printed77--78.
An original incident edge other than fixed TOP0 is chosen before Q. The
external center may be any measurable function of the literal original
fixed-top tuple. The global raw weight reads that tuple from the SAME
original state and is one on CLOSED near, epsilon^upsilon otherwise.

For EACH fixed tuple the proved actual retained-top readback identifies
this global weight source-almost-everywhere with its frozen-center weight.
The existing constant-center C weighted own-norm theorem then gives source
L1 and its exact signed bound. No new angular or analytic estimate occurs.
Global measurability follows from measurable center and the original
reader; the every-fixed bound gives the native fixed-top essential bound.

The input is the SAME continuous compact base Q cut by inherited strict D.
The norm is its OWN UNWEIGHTED sharp ambient norm, not the weighted norm;
norm zero is included without division. Original all-edge boxes, real
support exponents including negative Cv, free upsilon, signed clocks,
normalization and the exact dimension/tau threshold are unchanged.

No numerical B, source L1, source equality, finite mass, SFinite premise
or ambient-AE restriction to a singular source is assumed. The fiber AE
step uses the proved EVERY-input kernel readback. No O-case, arbitrary
Borel trace, physical Delta/profile identity or full P9.2 closure is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFixedTopCWeightedParameterCenterNormGain

open Classical MeasureTheory RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

attribute [local instance 900] Fintype.ofFinite

/-- A measurable literal fixed-top parameter center preserves the exact C
weighted gain with the SAME unweighted sharp input's own ambient norm. -/
theorem measurable_output_and_ambient_norm_gain
    {M : RawIncidence} {d : ℕ} (hd : 2 ≤ d)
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
    (hC : M.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .C)
    (edge : M.Edge)
    (incident : edge ∈ M.edgesAtAtom (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))))
    (notTop : edge ≠ (presentations (schedule.atomAt
      (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall :
      let sigma := (HardSphere.collisionSphereMeasure d Set.univ).toReal
      let c := (Estimates.euclideanBallVolumeConstant d).toReal
      let normalCoefficient := sigma *
        (4 * c + (2 : ℝ) ^ (d + 1) * (4 * (1 + 1 / Real.log 2) + (tau.1 : ℝ)))
      let perpendicularCoefficient := sigma *
        (4 * c + (2 : ℝ) ^ (2 * d - 1) *
          (8 * (1 + 1 / Real.log 2) + 2 * (tau.1 : ℝ)))
      let fullCoefficient := sigma * c *
        (4 + (2 : ℝ) ^ d * (8 * (1 + 1 / Real.log 2) + 2 * (tau.1 : ℝ)))
      let nearCoefficient := max normalCoefficient (max perpendicularCoefficient fullCoefficient)
      let baseCoefficient := 2 * (tau.1 : ℝ) * sigma * c
      epsilon ≤ Real.exp (-(max 3 (max nearCoefficient baseCoefficient))))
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
      |Real.log epsilon| ^ (max (((d : ℝ) + 1) * max 0 Cv + 3) (((d : ℝ) + 1) * Cv + 1) + 1)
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
    |Real.log epsilon| ^ (max (((d : ℝ) + 1) * max 0 Cv + 3) (((d : ℝ) + 1) * Cv + 1) + 1)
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
    have frozenFacts :=
      ActualFixedTopCWeightedExternalPositionNormGain.measurable_output_and_ambient_norm_gain
        hd schedule hpath presentations one top_shape fixed_shape hC
        edge incident notTop layers tau he hsmall upsilon hupsilon
        Cx Cv centers (center fixed) Q continuousQ compactQ support
    have estimate := frozenFacts.2.2.1 fixed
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

end Boltzmann.Molecule.ActualFixedTopCWeightedParameterCenterNormGain
