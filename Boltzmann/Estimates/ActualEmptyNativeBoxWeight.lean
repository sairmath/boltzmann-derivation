module

public import Boltzmann.Molecule.Definition92ActualEmptyWeightedBound
public import Boltzmann.Molecule.ActualNativeFreeSpine

/-!
# The literal actual empty-source box with a near/far weight

The actual source and its own epsilon normalization are unchanged. Fullness
is derived from the supplied literal single empty edge. The existing weighted
original-carrier estimate is transported through its proved full-real chart.
There is no graph, clock, event, finite-tail or source-matching premise.
The external center is a parameter, not a claim of independence from other
components; a later joint consumer must instantiate its actual other reader.
Verification evidence and scope are recorded in the accompanying source map.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualEmptyNativeBoxWeight

open Classical MeasureTheory Boltzmann.Molecule
open ActualNativeFreeSpine
open scoped ENNReal

noncomputable section

/-- The actual normalized one-empty-edge source integral over its literal
position/velocity box, with the near-closed weight kept at that same edge.
All real epsilon and natural dimensions retain their totalized conventions. -/
theorem normalized_actualSource_near_far_box_bound
    {d : ℕ} (data : MoleculeData) (wf : data.WellFormed)
    (edge : data.incidence.Edge) (only : ∀ other : data.incidence.Edge, other = edge)
    (empty : data.incidence.edgeForm edge = .emptyEnd)
    (zero : data.incidence.atomCount = 0)
    (epsilon : ℝ) (center : Position d) (positionRadius velocityRadius : ℝ)
    (externalCenter : Position d) (nearRadius farWeight : ℝ)
    (hr : 0 ≤ nearRadius) (ha : 0 ≤ farWeight) (haOne : farWeight ≤ 1) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (∫⁻ state, ({state : Definition73AllEdgeRealAssociatedVariables d data.incidence |
            ‖(state.1 edge).1 - center‖ ≤ positionRadius ∧
              ‖(state.1 edge).2‖ ≤ velocityRadius}).indicator
          (fun output => ENNReal.ofReal
            (if ‖(output.1 edge).1 - externalCenter‖ ≤ nearRadius
              then 1 else farWeight)) state ∂actualSource data wf d epsilon) ≤
      ENNReal.ofReal ((epsilon ^ (d - 1))⁻¹) *
        volume (Metric.closedBall (0 : Velocity d) velocityRadius) *
        (volume (Metric.closedBall externalCenter nearRadius) +
          ENNReal.ofReal farWeight * volume (Metric.closedBall center positionRadius)) := by
  let full := ActualEmptyEndSource.isFull edge only empty
  let star : Definition73StarEdge data.incidence :=
    ⟨edge, (data.incidence.mem_starEdges edge).mpr (Or.inr (Or.inr empty))⟩
  let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
  let W : Definition73RealAssociatedVariables d data.incidence → ℝ := fun input =>
    if ‖(input.1 star).1 - externalCenter‖ ≤ nearRadius then 1 else farWeight
  let whole : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence) :=
    {state | ‖(state.1 edge).1 - center‖ ≤ positionRadius ∧
      ‖(state.1 edge).2‖ ≤ velocityRadius}
  let box : Set (Definition73RealAssociatedVariables d data.incidence) :=
    {input | (input.1 star).1 ∈ Metric.closedBall center positionRadius ∧
      (input.1 star).2 ∈ Metric.closedBall (0 : Velocity d) velocityRadius}
  let Q : Definition73RealAssociatedVariables d data.incidence → ℝ :=
    box.indicator (fun _ => 1)
  have phaseMeasurable : Measurable
      (fun input : Definition73RealAssociatedVariables d data.incidence => input.1 star) :=
    (measurable_pi_apply star).comp measurable_fst
  have boxMeasurable : MeasurableSet box :=
    (measurableSet_closedBall.preimage phaseMeasurable.fst).inter
      (measurableSet_closedBall.preimage phaseMeasurable.snd)
  have hQ : Measurable Q := measurable_const.indicator boxMeasurable
  have bounded (input : Definition73RealAssociatedVariables d data.incidence) :
      |Q input| ≤ 1 := by
    by_cases inside : input ∈ box
    · rw [show Q input = 1 from Set.indicator_of_mem inside _]
      norm_num
    · rw [show Q input = 0 from Set.indicator_of_notMem inside _]
      norm_num
  have support (input : Definition73RealAssociatedVariables d data.incidence)
      (nonzero : Q input ≠ 0) :
      (input.1 star).1 ∈ Metric.closedBall center positionRadius ∧
        (input.1 star).2 ∈ Metric.closedBall (0 : Velocity d) velocityRadius := by
    change input ∈ box
    by_contra outside
    exact nonzero (Set.indicator_of_notMem outside _)
  have weightNonnegative (input : Definition73RealAssociatedVariables d data.incidence) :
      0 ≤ W input := by
    dsimp only [W]
    split_ifs
    · exact zero_le_one
    · exact ha
  have weightMeasurable : Measurable W :=
    Measurable.ite
      (measurableSet_le ((phaseMeasurable.fst.sub measurable_const).norm) measurable_const)
      measurable_const measurable_const
  let mu := (canonicalSchedule wf).definition73FullRegularAssociatedMeasure
    (d := d) full wf.linePathWellFormed (canonicalFamily wf) epsilon
  have originalBound : (∫⁻ input, ENNReal.ofReal |W input * Q input| ∂mu) ≤
      volume (Metric.closedBall (0 : Velocity d) velocityRadius) *
        (volume (Metric.closedBall externalCenter nearRadius) +
          ENNReal.ofReal farWeight * volume (Metric.closedBall center positionRadius)) := by
    have bound := (ActualEmptyWeightedBound.lintegral_integrable_and_abs_associatedIntegral_le
      (canonicalSchedule wf) wf.linePathWellFormed (canonicalFamily wf)
      edge only empty zero epsilon 1 center positionRadius velocityRadius
      externalCenter nearRadius farWeight hr ha haOne zero_le_one hQ bounded support).1
    simpa only [ENNReal.ofReal_one, one_mul] using bound
  have sourceMap : mu.map chart = actualSource data wf d epsilon :=
    (canonicalSchedule wf).definition73FullRegularAssociatedMeasure_map_allEdge
      full wf.linePathWellFormed (canonicalFamily wf) epsilon
  have majorantMeasurable : Measurable
      (fun input : Definition73RealAssociatedVariables d data.incidence =>
        ENNReal.ofReal |W input * Q input|) :=
    (weightMeasurable.mul hQ).abs.ennreal_ofReal
  have boxMember (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
      (member : state ∈ whole) : chart.symm state ∈ box := by
    have read : (chart.symm state).1 star = state.1 edge := rfl
    change ((chart.symm state).1 star).1 ∈ Metric.closedBall center positionRadius ∧
      ((chart.symm state).1 star).2 ∈ Metric.closedBall (0 : Velocity d) velocityRadius
    rw [read]
    constructor
    · simpa only [Metric.mem_closedBall, dist_eq_norm] using member.1
    · simpa only [Metric.mem_closedBall, dist_zero_right] using member.2
  have rawBound :
      (∫⁻ state, whole.indicator (fun output => ENNReal.ofReal (W (chart.symm output))) state
        ∂actualSource data wf d epsilon) ≤
      volume (Metric.closedBall (0 : Velocity d) velocityRadius) *
        (volume (Metric.closedBall externalCenter nearRadius) +
          ENNReal.ofReal farWeight * volume (Metric.closedBall center positionRadius)) := by
    calc
      _ ≤ ∫⁻ state, ENNReal.ofReal |W (chart.symm state) * Q (chart.symm state)|
          ∂actualSource data wf d epsilon := by
        apply lintegral_mono
        intro state
        change whole.indicator (fun output => ENNReal.ofReal (W (chart.symm output))) state ≤
          ENNReal.ofReal |W (chart.symm state) * Q (chart.symm state)|
        by_cases member : state ∈ whole
        · rw [Set.indicator_of_mem member,
            show Q (chart.symm state) = 1 from Set.indicator_of_mem (boxMember state member) _,
            mul_one, abs_of_nonneg (weightNonnegative _)]
        · rw [Set.indicator_of_notMem member]
          exact bot_le
      _ = ∫⁻ input, ENNReal.ofReal |W input * Q input| ∂mu := by
        rw [← sourceMap]
        simpa only [Function.comp_apply, MeasurableEquiv.symm_apply_apply] using
          (lintegral_map (μ := mu) (majorantMeasurable.comp chart.symm.measurable)
            chart.measurable)
      _ ≤ _ := originalBound
  change ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
      (∫⁻ state, whole.indicator (fun output => ENNReal.ofReal (W (chart.symm output))) state
        ∂actualSource data wf d epsilon) ≤ _
  rw [ActualEmptyEndSource.associatedEpsilonFactor_eq_inv_pow edge only empty zero epsilon]
  exact (mul_le_mul_right rawBound _).trans_eq (mul_assoc _ _ _).symm

end

end Boltzmann.Estimates.ActualEmptyNativeBoxWeight
