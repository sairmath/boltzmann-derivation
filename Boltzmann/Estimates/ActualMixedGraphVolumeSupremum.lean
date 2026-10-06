module

public import Boltzmann.Estimates.ActualMixedGraphSupportRestriction
public import Boltzmann.Molecule.ActualMixedClockPartnerVolume

/-!
# Actual literal mixed graph: domain volume times the complete-word supremum

The SAME fixed-normal Y is chosen before the literal data, clocks and
partners. The actual literal trace is first restricted to T times V by
C2462. Bounding the two nested nonnegative integrals by one complete J
supremum and using C2463 gives the exact projected-clock volume times the
existing Y bound, with coefficient one.

No measurability of J, integrability, finite or positive domain volume is
assumed. All current native kernels, epsilon factors, literal Q, graph,
radius indicator, B and arbitrary compensation remain INSIDE complete J.
No supremum is moved through a native operator or an outer normal integral.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualMixedGraphVolumeSupremum

open Classical MeasureTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualGeneralFreeFullness
open ActualMixedSelectedSpine ActualMixedSelectedSource ActualMixedSelectedTerminalMap
open ActualMixedParameterReader ActualMixedParameterGraphMajorant
open ActualTerminalNamedAngularSource ActualMixedUnweightedTrace
open ActualMixedGraphClockDomain ActualProjectedClockDomain
open ActualMixedGraphSupportRestriction ActualMixedClockPartnerVolume
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open scoped ENNReal BigOperators

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}

/-- Actual original literal Q with compensation is bounded at fixed normals
by the SAME Y bound, actual projected-clock volume, and the supremum of the
SAME complete retained word over its actual T/V domain. The existing
original all-edge cutoff and unselected-terminal classification remain
explicit; no support, matching or measurable-continuation premise is added. -/
theorem exists_literal_graph_le_volume_sup
    (selection : Selection tree) (choices : Choices selection)
    (orientations : Orientations selection)
    (witness : IncomingWitness selection choices orientations) (full : data.IsFull)
    (d : ℕ) (omega : ↥(selectedTerminalComponents selection) → HardSphere.CollisionNormal d)
    (Cv L : ℝ) (large : 3 ≤ L) (threshold : (6 * Real.exp (2 * Real.pi)) ^ (9 * d) ≤ L)
    (shapes : ∀ terminal : TerminalComponent tree, terminal ∉ selectedTerminalComponents selection →
      (terminalData tree terminal).incidence.PieceIsElementary Finset.univ Finset.univ ∨
        (terminalData tree terminal).incidence.atomCount = 0)
    (X : ↥data.incidence.endEdges → ℝ) (radiusOne : ∀ edge, 1 ≤ X edge) :
    let selected := selectedTerminalComponents selection
    let outputName : Fin d × ↥selected ≃ Fin (d * selected.card) :=
      (Fintype.equivFin (Fin d × ↥selected)).trans
        (finCongr (by simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]))
    ∃ Y : Set (EuclideanSpace ℝ (Fin (d * selected.card))), MeasurableSet Y ∧
      volume Y ≤ ENNReal.ofReal
        (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^ data.incidence.atomCount *
          L ^ ((1 + 8 * (d : ℝ) * max 0 Cv) * ((Finset.univ \ selected).card : ℝ)) *
          ∏ edge : ↥data.incidence.endEdges, X edge ^ d) ∧
      ∀ (lowest : 1 ≤ data.layers.bounds.ellLo)
        (labels : NormalizedLineLabeling data.incidence) (tau : PositiveLayerWidth)
        (fA : ApproximateOneParticleDensity d) (epsilon : ℝ)
        (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels epsilon)
        (event : Set (Definition73RealAssociatedVariables d data.incidence))
        (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
        (B : ℝ)
        (weight : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞),
        let originalQ := event.indicator (fun input => ENNReal.ofReal
          (definition73RealTimeZeroExtension
            (definition73FullLiteralEquation78Input full lowest labels tau fA initialLinks) input))
        let allEdgeQ := fun raw : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
          originalQ ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full).symm raw)
        (∀ state, allEdgeQ state ≠ 0 → ∀ edge : data.incidence.Edge,
          ‖(state.1 edge).2‖ ≤ L ^ Cv) →
        let radius : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence) :=
          {state | ∀ edge : ↥data.incidence.endEdges, ‖(state.1 edge.val).2‖ ≤ X edge}
        let J := fun (time : ↥selected → ℝ) (velocity : ↥selected → Velocity d) =>
          let theta := (terminalCoordinates selection d).symm
            (fun terminal => (time terminal, (omega terminal, velocity terminal)))
          normalizedUnweightedTracePairing selection choices full d epsilon theta
            (fun obs => if (parameterProjection selection d theta, obs.2) ∈
              readbackGraph selection choices orientations full d epsilon presentations then
              ENNReal.ofReal B * radius.indicator
                (fun state => allEdgeQ state * weight state) obs.2 else 0)
        let T : Set (↥selected → ℝ) := {time | selectedClocks selection time ∈
          projectedDomain data.layers tau (Finset.univ \ selectedOriginalAtoms selection)}
        let V : Set (↥selected → Velocity d) := {velocity |
          WithLp.toLp 2 (fun i => velocity (outputName.symm i).2 (outputName.symm i).1) ∈ Y}
        (∫⁻ time, ∫⁻ velocity, J time velocity
          ∂Measure.pi (fun _ : ↥selected => (volume : Measure (Velocity d)))
          ∂Measure.pi (fun _ : ↥selected => (volume : Measure ℝ))) ≤
          ENNReal.ofReal
            (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^ data.incidence.atomCount *
              L ^ ((1 + 8 * (d : ℝ) * max 0 Cv) * ((Finset.univ \ selected).card : ℝ)) *
              ∏ edge : ↥data.incidence.endEdges, X edge ^ d) *
            volume (projectedDomain data.layers tau (Finset.univ \ selectedOriginalAtoms selection)) *
            (⨆ time ∈ T, ⨆ velocity ∈ V, J time velocity) := by
  intro selected outputName
  obtain ⟨Y, measurableY, volumeY, restriction⟩ :=
    exists_literal_graph_time_velocity_restrict selection choices orientations witness full
      d omega Cv L large threshold shapes X radiusOne
  refine ⟨Y, measurableY, volumeY, ?_⟩
  intro lowest labels tau fA epsilon initialLinks event presentations B weight
    originalQ allEdgeQ cutoff radius J T V
  let timeMeasure := Measure.pi (fun _ : ↥selected => (volume : Measure ℝ))
  let partnerMeasure := Measure.pi (fun _ : ↥selected => (volume : Measure (Velocity d)))
  let S : ℝ≥0∞ := ⨆ time ∈ T, ⨆ velocity ∈ V, J time velocity
  let bound : ℝ≥0∞ := ENNReal.ofReal
    (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^ data.incidence.atomCount *
      L ^ ((1 + 8 * (d : ℝ) * max 0 Cv) * ((Finset.univ \ selected).card : ℝ)) *
      ∏ edge : ↥data.incidence.endEdges, X edge ^ d)
  have restricted :
      (∫⁻ time, ∫⁻ velocity, J time velocity ∂partnerMeasure ∂timeMeasure) =
        ∫⁻ time in T, ∫⁻ velocity in V, J time velocity ∂partnerMeasure ∂timeMeasure :=
    restriction lowest labels tau fA epsilon initialLinks event presentations B weight cutoff
  have measurableT : MeasurableSet T :=
    (measurableSet_projectedDomain data.layers tau
      (Finset.univ \ selectedOriginalAtoms selection)).preimage
      (measurable_selectedClocks selection)
  have measurableVector : Measurable (fun velocity : ↥selected → Velocity d =>
      WithLp.toLp 2 (fun i : Fin (d * selected.card) =>
        velocity (outputName.symm i).2 (outputName.symm i).1)) := by
    apply (WithLp.measurable_toLp 2 _).comp
    apply measurable_pi_iff.mpr
    intro i
    exact (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) (outputName.symm i).1).measurable.comp
      (measurable_pi_apply (outputName.symm i).2)
  have measurableV : MeasurableSet V := measurableY.preimage measurableVector
  have each (time : ↥selected → ℝ) (ht : time ∈ T)
      (velocity : ↥selected → Velocity d) (hv : velocity ∈ V) :
      J time velocity ≤ S :=
    le_iSup_of_le time (le_iSup_of_le ht
      (le_iSup_of_le velocity (le_iSup_of_le hv le_rfl)))
  have atTime (time : ↥selected → ℝ) (ht : time ∈ T) :
      (∫⁻ velocity in V, J time velocity ∂partnerMeasure) ≤ S * partnerMeasure V := by
    calc
      _ ≤ ∫⁻ _velocity in V, S ∂partnerMeasure :=
        setLIntegral_mono' measurableV (fun velocity hv => each time ht velocity hv)
      _ = _ := setLIntegral_const V S
  have domainVolume : timeMeasure T * partnerMeasure V =
      volume (projectedDomain data.layers tau (Finset.univ \ selectedOriginalAtoms selection)) *
        volume Y := by
    calc
      _ = (timeMeasure.prod partnerMeasure) (T ×ˢ V) := (Measure.prod_prod T V).symm
      _ = _ := volume_clockPartnerDomain selection d tau Y measurableY
  change (∫⁻ time, ∫⁻ velocity, J time velocity ∂partnerMeasure ∂timeMeasure) ≤
    bound * volume (projectedDomain data.layers tau
      (Finset.univ \ selectedOriginalAtoms selection)) * S
  calc
    _ = ∫⁻ time in T, ∫⁻ velocity in V, J time velocity ∂partnerMeasure ∂timeMeasure := restricted
    _ ≤ (S * partnerMeasure V) * timeMeasure T := by
      calc
        _ ≤ ∫⁻ _time in T, S * partnerMeasure V ∂timeMeasure :=
          setLIntegral_mono' measurableT (fun time ht => atTime time ht)
        _ = _ := setLIntegral_const T _
    _ = (timeMeasure T * partnerMeasure V) * S := by ac_rfl
    _ = (volume (projectedDomain data.layers tau
        (Finset.univ \ selectedOriginalAtoms selection)) * volume Y) * S := by rw [domainVolume]
    _ ≤ (volume (projectedDomain data.layers tau
        (Finset.univ \ selectedOriginalAtoms selection)) * bound) * S :=
      mul_le_mul' (mul_le_mul' le_rfl volumeY) le_rfl
    _ = _ := by ac_rfl

end

end Boltzmann.Molecule.ActualMixedGraphVolumeSupremum
