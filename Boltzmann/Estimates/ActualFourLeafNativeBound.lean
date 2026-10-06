module

public import Boltzmann.Molecule.ActualFourComponentFullCarriers
public import Boltzmann.Molecule.Definition91ActualFullOneAtomBound
public import Boltzmann.Estimates.ActualTerminalSpatialBox

/-!
# The actual whole-four component leaf with its contact normalization

The literal complete-component whole-four predicate derives fullness and
one atom. Its original bottom shape is proved for the SAME canonical
presentation used by `actualSource`, not a replacement factory family.
The original full-real source chart then identifies the actual leaf with
the existing one-atom normalized associated functional.

A measurable real indicator majorizes the arbitrary graph/event test.
The existing contact-source support theorem retains one position volume,
two velocity volumes, the real layer width and unnormalized sphere mass.
Its original contact compensation leaves exactly one inverse epsilon
power, rather than the coarse raw leaf epsilon factor. No continuity,
event measurability, source identity, support or finite-mass premise is
supplied. Other components and their empty edges are not modified.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualFourLeafNativeBound

open Classical MeasureTheory Boltzmann.Kinetic Boltzmann.Molecule
open ActualProfileCutTree ActualNativeFreeSpine ActualMixedSelectedSpine
open ActualMixedSelectedSource ActualMixedUnweightedTrace
open ActualMixedParameterReader ActualMixedParameterGraphMajorant
open scoped ENNReal

noncomputable section

/-- A genuine whole-four component has an actual native leaf bound with
one bad-component epsilon cost. Fullness and the singleton atom are derived
before dimension, epsilon, boxes, presentations and arbitrary event vary.
Only the canonical first bottom position box enters the explicit majorant. -/
theorem exists_four_leaf_box_unit_bound
    (source : MoleculeData) (wellFormed : source.WellFormed)
    (component : source.incidence.MoleculeComponent)
    (shape : (componentRestrictionData source wellFormed {component}).incidence.PieceIsFour
      Finset.univ Finset.univ) :
    let target := componentRestrictionData source wellFormed {component}
    let targetWf := ComponentRestrictionConstruction.canonicalRestrictionWellFormed
      wellFormed {component}
    ∃ full : target.IsFull, ∃ one : target.incidence.atomCount = 1,
      ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
        ∀ (tau : PositiveLayerWidth) (L : ℝ), 0 ≤ L →
          ∀ (center : target.incidence.Edge → Position d)
            (radius : target.incidence.Edge → ℝ)
            (presentations : target.incidence.Definition73AtomBranchPresentationFamily)
            (event : Set (Definition73RealAssociatedVariables d target.incidence)),
            let atom := (canonicalSchedule targetWf).atomAt
              (Fin.cast one.symm (0 : Fin 1))
            let first := (canonicalFamily targetWf atom).bottomEdgeAtSlot 0
            let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
              (d := d) full
            let whole : Set (Definition73AllEdgeRealAssociatedVariables d target.incidence) :=
              {state | (parameterProjection (.leaf target targetWf) d PUnit.unit, state) ∈
                  readbackGraph (.leaf target targetWf) PUnit.unit PUnit.unit full d epsilon
                    presentations ∧
                (∀ edge : target.incidence.Edge,
                  ‖(state.1 edge).1 - center edge‖ ≤ radius edge) ∧
                state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
                (∀ edge : target.incidence.Edge, ‖(state.1 edge).2‖ ≤ L) ∧
                chart.symm state ∈ event}
            normalizedUnweightedTracePairing (.leaf target targetWf) PUnit.unit full d
                epsilon PUnit.unit (fun obs => whole.indicator (fun _ => (1 : ℝ≥0∞)) obs.2) ≤
              ENNReal.ofReal ((epsilon ^ (d - 1))⁻¹) *
                (ENNReal.ofReal (2 * L) * ENNReal.ofReal (tau.1 : ℝ) *
                  HardSphere.collisionSphereMeasure d Set.univ *
                  volume (Metric.closedBall (center first) (radius first)) *
                  volume (Metric.closedBall (0 : Velocity d) L) *
                  volume (Metric.closedBall (0 : Velocity d) L)) := by
  classical
  intro target targetWf
  let schedule := canonicalSchedule targetWf
  obtain ⟨full, one, _family, _bottom, _top⟩ :=
    ActualFourComponentFullCarriers.exists_full_family_and_original_carriers
      source wellFormed component schedule shape
  refine ⟨full, one, ?_⟩
  intro d hd epsilon he tau L hL center radius presentations event atom first chart whole
  let second := (canonicalFamily targetWf atom).bottomEdgeAtSlot 1
  have bottomShape (edge : target.incidence.Edge) : target.incidence.IsBottomEnd edge ↔
      edge = (canonicalFamily targetWf atom).bottomEdgeAtSlot 0 ∨
        edge = (canonicalFamily targetWf atom).bottomEdgeAtSlot 1 :=
    ActualSingleAtomComponentBottomShape.canonical_singleton_bottom_shape
      source wellFormed component one atom (canonicalFamily targetWf atom) edge
  let firstStar := (definition73FullStarEdgeEquiv full).symm first
  let secondStar := (definition73FullStarEdgeEquiv full).symm second
  let timeLower := (((target.layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ)
  let timeUpper := ((target.layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ)
  let supportSet : Set (Definition73RealAssociatedVariables d target.incidence) :=
    {input | input.2 atom ∈ Set.Icc timeLower timeUpper ∧
      (input.1 firstStar).1 ∈ Metric.closedBall (center first) (radius first) ∧
      (input.1 firstStar).2 ∈ Metric.closedBall (0 : Velocity d) L ∧
      (input.1 secondStar).2 ∈ Metric.closedBall (0 : Velocity d) L}
  have measurableSupport : MeasurableSet supportSet :=
    (measurableSet_Icc.preimage ((measurable_pi_apply atom).comp measurable_snd)).inter
      ((measurableSet_closedBall.preimage
        (((measurable_pi_apply firstStar).comp measurable_fst).fst)).inter
        ((measurableSet_closedBall.preimage
          (((measurable_pi_apply firstStar).comp measurable_fst).snd)).inter
          (measurableSet_closedBall.preimage
            (((measurable_pi_apply secondStar).comp measurable_fst).snd))))
  let Q : Definition73RealAssociatedVariables d target.incidence → ℝ :=
    supportSet.indicator (fun _ => 1)
  have measurableQ : Measurable Q := measurable_const.indicator measurableSupport
  have bounded (input : Definition73RealAssociatedVariables d target.incidence) :
      |Q input| ≤ 1 := by
    by_cases member : input ∈ supportSet
    · simp only [Q, Set.indicator_of_mem member, abs_one, le_refl]
    · simp only [Q, Set.indicator_of_notMem member, abs_zero, zero_le_one]
  have supported (input : Definition73RealAssociatedVariables d target.incidence)
      (nonzero : Q input ≠ 0) : input ∈ supportSet := by
    by_contra outside
    exact nonzero (Set.indicator_of_notMem outside (fun _ => (1 : ℝ)))
  have low := ActualFullOneAtomBound.fullRegularAssociated_bound_of_original_support
    hd schedule targetWf.linePathWellFormed full (canonicalFamily targetWf) one bottomShape
    he Q measurableQ 1 timeLower timeUpper (radius first) L L (center first)
    zero_le_one hL hL bounded supported
  have intervalWidth : volume (Set.Icc timeLower timeUpper) = ENNReal.ofReal (tau.1 : ℝ) := by
    rw [Real.volume_Icc]
    congr 1
    dsimp only [timeUpper, timeLower]
    ring
  have speedSum : L + L = 2 * L := by ring
  have originalBound :
      schedule.definition73FullRegularAssociatedLIntegral full targetWf.linePathWellFormed
          (canonicalFamily targetWf) epsilon (fun input => ENNReal.ofReal |Q input|) ≤
        ENNReal.ofReal ((epsilon ^ (d - 1))⁻¹) *
          (ENNReal.ofReal (2 * L) * ENNReal.ofReal (tau.1 : ℝ) *
            HardSphere.collisionSphereMeasure d Set.univ *
            volume (Metric.closedBall (center first) (radius first)) *
            volume (Metric.closedBall (0 : Velocity d) L) *
            volume (Metric.closedBall (0 : Velocity d) L)) := by
    simpa only [ENNReal.ofReal_one, one_mul, intervalWidth, speedSum] using low.1
  let allEdgeQ : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞ :=
    fun state => ENNReal.ofReal |Q (chart.symm state)|
  have measurableAllEdgeQ : Measurable allEdgeQ :=
    measurableQ.abs.ennreal_ofReal.comp chart.symm.measurable
  have sourcePairing :
      (∫⁻ state, allEdgeQ state ∂actualSource target targetWf d epsilon) =
        ∫⁻ input, ENNReal.ofReal |Q input|
          ∂schedule.definition73FullRegularAssociatedMeasure full targetWf.linePathWellFormed
            (canonicalFamily targetWf) epsilon := by
    change (∫⁻ state, allEdgeQ state
      ∂schedule.definition73ScheduledRegularJointMeasure (canonicalFamily targetWf) epsilon) = _
    rw [← schedule.definition73FullRegularAssociatedMeasure_map_allEdge full
      targetWf.linePathWellFormed (canonicalFamily targetWf) epsilon,
      lintegral_map measurableAllEdgeQ chart.measurable]
    apply lintegral_congr
    intro input
    change ENNReal.ofReal |Q (chart.symm (chart input))| = ENNReal.ofReal |Q input|
    rw [chart.symm_apply_apply]
  have majorized (state : Definition73AllEdgeRealAssociatedVariables d target.incidence) :
      whole.indicator (fun _ => (1 : ℝ≥0∞)) state ≤ allEdgeQ state := by
    by_cases member : state ∈ whole
    · have window :=
        (mem_definition73RealAssociatedTimeDomain_iff.mp member.2.2.1).1 atom
      have supportedState : chart.symm state ∈ supportSet := by
        change state.2 atom ∈ Set.Icc timeLower timeUpper ∧
          (state.1 first).1 ∈ Metric.closedBall (center first) (radius first) ∧
          (state.1 first).2 ∈ Metric.closedBall (0 : Velocity d) L ∧
          (state.1 second).2 ∈ Metric.closedBall (0 : Velocity d) L
        refine ⟨⟨window.1.le, window.2.le⟩, ?_, ?_, ?_⟩
        · simpa only [Metric.mem_closedBall, dist_eq_norm] using member.2.1 first
        · simpa only [Metric.mem_closedBall, dist_zero_right] using member.2.2.2.1 first
        · simpa only [Metric.mem_closedBall, dist_zero_right] using member.2.2.2.1 second
      simp only [Set.indicator_of_mem member, allEdgeQ, Q,
        Set.indicator_of_mem supportedState, abs_one, ENNReal.ofReal_one, le_refl]
    · rw [Set.indicator_of_notMem member]
      exact bot_le
  calc
    _ ≤ ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
        (∫⁻ state, allEdgeQ state ∂actualSource target targetWf d epsilon) :=
      mul_le_mul_right (lintegral_mono majorized) _
    _ = schedule.definition73FullRegularAssociatedLIntegral full targetWf.linePathWellFormed
        (canonicalFamily targetWf) epsilon (fun input => ENNReal.ofReal |Q input|) := by
      rw [sourcePairing]
      rfl
    _ ≤ _ := originalBound

end

end Boltzmann.Estimates.ActualFourLeafNativeBound
