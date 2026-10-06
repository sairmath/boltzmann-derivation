module

public import Boltzmann.Molecule.ActualEmptyComponentGeometry
public import Boltzmann.Molecule.Definition92ActualEmptyWeightedBound
public import Boltzmann.Molecule.ActualMixedCommonScalar

/-!
# The actual original empty-component leaf with literal near/far weight

UNCOMPILED scratch draft.

The original empty edge determines its canonical complete component.
Its literal target edge, original decoder, zero atoms and fullness are
proved before any analytic parameter. The canonical leaf trace keeps its
graph, original-chart event, whole clock domain and all-edge boxes/cap.
Only a measurable original-star box majorant is transported to the actual
source. The inverse epsilon power occurs exactly once.

The near-closed weight is explicitly named; no identification with a
physical initial-link weight is asserted. No other original component,
including another empty component, is deleted or integrated out here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualEmptyLeafNativeBound

open Classical MeasureTheory Boltzmann.Molecule
open ActualProfileCutTree ActualNativeFreeSpine ActualMixedSelectedSpine
open ActualMixedSelectedSource ActualMixedUnweightedTrace
open ActualMixedParameterReader ActualMixedParameterGraphMajorant
open scoped ENNReal

noncomputable section

/-- The canonical complete component of an original empty edge has this
native weighted leaf bound. The literal target edge and its geometry are
chosen before dimension, epsilon, support boxes, event and near/far data. -/
theorem exists_original_empty_leaf_near_far_bound
    (source : MoleculeData) (wellFormed : source.WellFormed)
    (edge : source.incidence.Edge) (empty : source.incidence.edgeForm edge = .emptyEnd) :
    let component := source.incidence.moleculeComponentOfEdge edge
    let target := componentRestrictionData source wellFormed {component}
    let realization := ComponentRestrictionConstruction.canonicalComponentRestrictionRealization
      wellFormed {component}
    let wf := realization.targetWellFormed
    ∃ (targetEdge : target.incidence.Edge)
      (targetEmpty : target.incidence.edgeForm targetEdge = .emptyEnd)
      (full : target.IsFull),
      (realization.edgeEquiv.symm targetEdge).1 = edge ∧
      (∀ other : target.incidence.Edge, other = targetEdge) ∧
      target.incidence.atomCount = 0 ∧
      ∀ {d : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth) (L : ℝ)
        (center : target.incidence.Edge → Position d)
        (radius : target.incidence.Edge → ℝ)
        (event : Set (Definition73RealAssociatedVariables d target.incidence))
        (externalCenter : Position d) (nearRadius farWeight : ℝ),
        0 ≤ nearRadius → 0 ≤ farWeight → farWeight ≤ 1 →
        let star : Definition73StarEdge target.incidence :=
          ⟨targetEdge, (target.incidence.mem_starEdges targetEdge).mpr
            (Or.inr (Or.inr targetEmpty))⟩
        let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
        let W : Definition73RealAssociatedVariables d target.incidence → ℝ := fun input =>
          if ‖(input.1 star).1 - externalCenter‖ ≤ nearRadius then 1 else farWeight
        let whole : Set (Definition73AllEdgeRealAssociatedVariables d target.incidence) :=
          {state | (parameterProjection (.leaf target wf) d PUnit.unit, state) ∈
              readbackGraph (.leaf target wf) PUnit.unit PUnit.unit full d epsilon
                (canonicalFamily wf) ∧
            (∀ e : target.incidence.Edge, ‖(state.1 e).1 - center e‖ ≤ radius e) ∧
            state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
            (∀ e : target.incidence.Edge, ‖(state.1 e).2‖ ≤ L) ∧
            chart.symm state ∈ event}
        normalizedUnweightedTracePairing (.leaf target wf) PUnit.unit full d epsilon PUnit.unit
            (fun obs => whole.indicator
              (fun state => ENNReal.ofReal (W (chart.symm state))) obs.2) ≤
          ENNReal.ofReal ((epsilon ^ (d - 1))⁻¹) *
            volume (Metric.closedBall (0 : Velocity d) L) *
            (volume (Metric.closedBall externalCenter nearRadius) +
              ENNReal.ofReal farWeight *
                volume (Metric.closedBall (center targetEdge) (radius targetEdge))) := by
  intro component target realization wf
  obtain ⟨targetEdge, decoder, only, targetEmpty, zero, full⟩ :=
    ActualEmptyComponentGeometry.exists_original_empty_edge_zero_atoms_and_full
      source wellFormed edge empty
  refine ⟨targetEdge, targetEmpty, full, decoder, only, zero, ?_⟩
  intro d epsilon tau L center radius event externalCenter nearRadius farWeight hr ha haOne
    star chart W whole
  let box : Set (Definition73RealAssociatedVariables d target.incidence) :=
    {input | (input.1 star).1 ∈ Metric.closedBall (center targetEdge) (radius targetEdge) ∧
      (input.1 star).2 ∈ Metric.closedBall (0 : Velocity d) L}
  let Q : Definition73RealAssociatedVariables d target.incidence → ℝ :=
    box.indicator (fun _ => 1)
  have phaseMeasurable : Measurable
      (fun input : Definition73RealAssociatedVariables d target.incidence => input.1 star) :=
    (measurable_pi_apply star).comp measurable_fst
  have boxMeasurable : MeasurableSet box :=
    (measurableSet_closedBall.preimage phaseMeasurable.fst).inter
      (measurableSet_closedBall.preimage phaseMeasurable.snd)
  have hQ : Measurable Q := measurable_const.indicator boxMeasurable
  have bounded (input : Definition73RealAssociatedVariables d target.incidence) :
      |Q input| ≤ 1 := by
    by_cases inside : input ∈ box
    · rw [show Q input = 1 from Set.indicator_of_mem inside _]
      norm_num
    · rw [show Q input = 0 from Set.indicator_of_notMem inside _]
      norm_num
  have support (input : Definition73RealAssociatedVariables d target.incidence)
      (nonzero : Q input ≠ 0) :
      (input.1 star).1 ∈ Metric.closedBall (center targetEdge) (radius targetEdge) ∧
        (input.1 star).2 ∈ Metric.closedBall (0 : Velocity d) L := by
    change input ∈ box
    by_contra outside
    exact nonzero (Set.indicator_of_notMem outside _)
  have weightNonnegative (input : Definition73RealAssociatedVariables d target.incidence) :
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
      volume (Metric.closedBall (0 : Velocity d) L) *
        (volume (Metric.closedBall externalCenter nearRadius) +
          ENNReal.ofReal farWeight *
            volume (Metric.closedBall (center targetEdge) (radius targetEdge))) := by
    have bound := (ActualEmptyWeightedBound.lintegral_integrable_and_abs_associatedIntegral_le
      (canonicalSchedule wf) wf.linePathWellFormed (canonicalFamily wf)
      targetEdge only targetEmpty zero epsilon 1 (center targetEdge) (radius targetEdge) L
      externalCenter nearRadius farWeight hr ha haOne zero_le_one hQ bounded support).1
    simpa only [ENNReal.ofReal_one, one_mul] using bound
  have sourceMap : mu.map chart = actualSource target wf d epsilon :=
    (canonicalSchedule wf).definition73FullRegularAssociatedMeasure_map_allEdge
      full wf.linePathWellFormed (canonicalFamily wf) epsilon
  have majorantMeasurable : Measurable
      (fun input : Definition73RealAssociatedVariables d target.incidence =>
        ENNReal.ofReal |W input * Q input|) :=
    (weightMeasurable.mul hQ).abs.ennreal_ofReal
  have boxMember (state : Definition73AllEdgeRealAssociatedVariables d target.incidence)
      (member : state ∈ whole) : chart.symm state ∈ box := by
    have read : (chart.symm state).1 star = state.1 targetEdge := rfl
    change ((chart.symm state).1 star).1 ∈
        Metric.closedBall (center targetEdge) (radius targetEdge) ∧
      ((chart.symm state).1 star).2 ∈ Metric.closedBall (0 : Velocity d) L
    rw [read]
    constructor
    · simpa only [Metric.mem_closedBall, dist_eq_norm] using member.2.1 targetEdge
    · simpa only [Metric.mem_closedBall, dist_zero_right] using member.2.2.2.1 targetEdge
  have rawBound :
      (∫⁻ state, whole.indicator (fun output => ENNReal.ofReal (W (chart.symm output))) state
        ∂actualSource target wf d epsilon) ≤
      volume (Metric.closedBall (0 : Velocity d) L) *
        (volume (Metric.closedBall externalCenter nearRadius) +
          ENNReal.ofReal farWeight *
            volume (Metric.closedBall (center targetEdge) (radius targetEdge))) := by
    calc
      _ ≤ ∫⁻ state, ENNReal.ofReal |W (chart.symm state) * Q (chart.symm state)|
          ∂actualSource target wf d epsilon := by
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
  change ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
      (∫⁻ state, whole.indicator (fun output => ENNReal.ofReal (W (chart.symm output))) state
        ∂actualSource target wf d epsilon) ≤ _
  rw [ActualEmptyEndSource.associatedEpsilonFactor_eq_inv_pow
    targetEdge only targetEmpty zero epsilon]
  exact (mul_le_mul_right rawBound _).trans_eq (mul_assoc _ _ _).symm

end

end Boltzmann.Estimates.ActualEmptyLeafNativeBound
