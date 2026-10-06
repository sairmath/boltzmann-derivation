module

public import Boltzmann.Molecule.Definition73RegularExtensionIntegral
public import Boltzmann.Molecule.ActualMixedCommonScalar

/-!
# The actual leaf unit integral is finite in fixed spatial/velocity boxes

The literal leaf may have arbitrarily many atoms and components; it is
not assumed elementary. Its own scheduled regular
source has the PROVED ordinary-volume bottom marginal restricted to actual
regular extensions. All-edge boxes imply the same bottom boxes, so that
identity gives an explicit finite upper bound without a mass assumption.

The left test retains the same actual graph, whole strict real clock domain,
all-edge cap and arbitrary original event. Only a measurable bottom-box
majorant is transported; the event need not be measurable. Every empty
edge remains a bottom coordinate, and an empty bottom carrier remains its
genuine empty product. The exact leaf epsilon factor is never cancelled.
In particular, this is finiteness, not sharp epsilon/logarithmic (9.77).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualTerminalSpatialBox

open Classical MeasureTheory Boltzmann.Kinetic Boltzmann.Molecule
open ActualProfileCutTree ActualNativeFreeSpine ActualMixedSelectedSpine
open ActualMixedSelectedSource ActualMixedUnweightedTrace
open ActualMixedParameterReader ActualMixedParameterGraphMajorant
open scoped ENNReal

noncomputable section

-- Enumerate only the already finite literal coordinate carriers.
attribute [local instance] Fintype.ofFinite

/-- Any actual full leaf has a finite graph/clock/cap unit trace in the
given per-edge spatial boxes. The explicit majorant is the SAME leaf
epsilon factor times ordinary volume of its literal bottom phase box.
No elementary, nonempty, finite-source or measurable-event premise occurs. -/
theorem leaf_box_unit_le_and_lt_top
    {d : ℕ} (data : MoleculeData) (wf : data.WellFormed) (full : data.IsFull)
    (epsilon : ℝ) (tau : PositiveLayerWidth) (L : ℝ)
    (center : data.incidence.Edge → Position d)
    (radius : data.incidence.Edge → ℝ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (event : Set (Definition73RealAssociatedVariables d data.incidence)) :
    let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
    let bottomBox : Set (Definition73BottomEndPhaseConfiguration d data.incidence) :=
      Set.univ.pi (fun bottom : data.incidence.BottomEnd =>
        Metric.closedBall (center bottom.1) (radius bottom.1) ×ˢ
          Metric.closedBall (0 : Velocity d) L)
    let whole : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence) :=
      {state | (parameterProjection (.leaf data wf) d PUnit.unit, state) ∈
          readbackGraph (.leaf data wf) PUnit.unit PUnit.unit full d epsilon presentations ∧
        (∀ edge : data.incidence.Edge, ‖(state.1 edge).1 - center edge‖ ≤ radius edge) ∧
        state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
        (∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ L) ∧
        chart.symm state ∈ event}
    normalizedUnweightedTracePairing (.leaf data wf) PUnit.unit full d epsilon PUnit.unit
        (fun obs => whole.indicator (fun _ => (1 : ℝ≥0∞)) obs.2) ≤
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence)) bottomBox ∧
    normalizedUnweightedTracePairing (.leaf data wf) PUnit.unit full d epsilon PUnit.unit
        (fun obs => whole.indicator (fun _ => (1 : ℝ≥0∞)) obs.2) < ∞ := by
  classical
  intro chart bottomBox whole
  have compactBox : IsCompact bottomBox :=
    isCompact_univ_pi (fun _ => (isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have measurableBox : MeasurableSet bottomBox := compactBox.measurableSet
  let reader : Definition73AllEdgeRealAssociatedVariables d data.incidence →
      Definition73BottomEndPhaseConfiguration d data.incidence :=
    fun state => definition73BottomEndPhaseRestriction state.1
  have measurableReader : Measurable reader :=
    measurable_definition73BottomEndPhaseRestriction.comp measurable_fst
  let extensions := definition73RegularExtensionBottomSet (canonicalFamily wf) epsilon
    (Set.univ : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence))
  have bottomMap : (actualSource data wf d epsilon).map reader =
      (volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence)).restrict
        extensions := by
    have exactMap := (canonicalSchedule wf).definition73ScheduledRegularJointMeasure_restrict_map_bottom
      wf.linePathWellFormed (canonicalFamily wf) epsilon
      (Set.univ : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence))
      MeasurableSet.univ
    have finiteCarrier : (Fintype.ofFinite data.incidence.BottomEnd) =
        (inferInstance : Fintype data.incidence.BottomEnd) := Subsingleton.elim _ _
    rw [finiteCarrier] at exactMap
    simpa only [Measure.restrict_univ, actualSource, reader, extensions] using exactMap
  have bottomMember (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
      (member : state ∈ whole) : reader state ∈ bottomBox := by
    intro bottom _
    change (state.1 bottom.1).1 ∈ Metric.closedBall (center bottom.1) (radius bottom.1) ∧
      (state.1 bottom.1).2 ∈ Metric.closedBall (0 : Velocity d) L
    constructor
    · simpa only [Metric.mem_closedBall, dist_eq_norm] using member.2.1 bottom.1
    · simpa only [Metric.mem_closedBall, dist_zero_right] using member.2.2.2.1 bottom.1
  have rawBound : (∫⁻ state, whole.indicator (fun _ => (1 : ℝ≥0∞)) state
      ∂actualSource data wf d epsilon) ≤
      (volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence)) bottomBox := by
    calc
      _ ≤ ∫⁻ state, bottomBox.indicator (fun _ => (1 : ℝ≥0∞)) (reader state)
          ∂actualSource data wf d epsilon := by
        apply lintegral_mono
        intro state
        change whole.indicator (fun _ => (1 : ℝ≥0∞)) state ≤
          bottomBox.indicator (fun _ => (1 : ℝ≥0∞)) (reader state)
        by_cases member : state ∈ whole
        · rw [Set.indicator_of_mem member, Set.indicator_of_mem (bottomMember state member)]
        · rw [Set.indicator_of_notMem member]
          exact bot_le
      _ = ∫⁻ bottom, bottomBox.indicator (fun _ => (1 : ℝ≥0∞)) bottom
          ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence)).restrict
            extensions := by
        rw [← bottomMap]
        exact (lintegral_map (measurable_const.indicator measurableBox) measurableReader).symm
      _ ≤ ∫⁻ bottom, bottomBox.indicator (fun _ => (1 : ℝ≥0∞)) bottom
          ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence)) :=
        lintegral_mono' Measure.restrict_le_self le_rfl
      _ = _ := by
        rw [lintegral_indicator_const measurableBox, one_mul]
  have normalizedBound :
      normalizedUnweightedTracePairing (.leaf data wf) PUnit.unit full d epsilon PUnit.unit
          (fun obs => whole.indicator (fun _ => (1 : ℝ≥0∞)) obs.2) ≤
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
          (volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence)) bottomBox :=
    mul_le_mul_right rawBound _
  have finite : ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
      (volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence)) bottomBox ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top compactBox.measure_lt_top.ne
  exact ⟨normalizedBound, normalizedBound.trans_lt (lt_top_iff_ne_top.mpr finite)⟩

end

end Boltzmann.Estimates.ActualTerminalSpatialBox
