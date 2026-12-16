module

public import Boltzmann.Estimates.ActualMixedGraphVelocityImage
public import Boltzmann.Molecule.ActualMixedGraphClockDomain
public import Boltzmann.Molecule.ActualMixedUnweightedTrace

/-!
# Actual fixed-normal literal trace restricted to T times Y

Choose the existing Y with the SAME normal family and original-end radii
before all times, partners and literal-input data. On the retained parameter
graph, nonzero original literal Q supplies the actual projected clock domain;
the radius indicator and explicit original all-edge cutoff supply Y.
Outside T or Y the complete observable is zero, even with an infinite
multiplicative compensation. The SAME normalized unweighted native word
therefore integrates only over T times the flattened velocity image.

No new support or matching premise, source-AE transfer, density division,
native-kernel reordering, supremum movement or domain-volume product.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualMixedGraphSupportRestriction

open Classical MeasureTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualGeneralFreeFullness
open ActualMixedSelectedSpine ActualMixedSelectedSource ActualMixedSelectedTerminalMap
open ActualMixedParameterReader ActualMixedParameterGraphMajorant
open ActualTerminalNamedAngularSource ActualMixedUnweightedTrace
open ActualMixedGraphVelocityImage ActualMixedGraphClockDomain ActualProjectedClockDomain
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open scoped ENNReal BigOperators

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}

private theorem trace_zero (selection : Selection tree) (d : ℕ) (epsilon : ℝ) :
    ∀ (full : data.IsFull) (choices : Choices selection) (theta : Angles selection d),
      normalizedUnweightedTracePairing selection choices full d epsilon theta (fun _ => 0) = 0 := by
  induction selection with
  | leaf data wf =>
      intro full choices theta
      simp only [normalizedUnweightedTracePairing, lintegral_zero, mul_zero]
  | normalKeep deletion shape free next ih =>
      intro full choices theta
      simpa only [normalizedUnweightedTracePairing, lintegral_zero, mul_zero] using
        ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) choices theta
  | normalSelect deletion shape free next ih =>
      intro full choices theta
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices.2 theta.2
  | sameSideTwo deletion shape sameSide free next ih =>
      intro full choices theta
      simpa only [normalizedUnweightedTracePairing, lintegral_zero, mul_zero] using
        ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) choices theta
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed free next ih =>
      intro full choices theta
      simpa only [normalizedUnweightedTracePairing, lintegral_zero, mul_zero] using
        ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) choices theta
  | collisionKeep path site kind shape free next ih =>
      intro full choices theta
      simpa only [normalizedUnweightedTracePairing, lintegral_zero, mul_zero] using
        ih (generalCutOutput_free_isFull _ path (Finset.univ.erase site) full) choices.2 theta
  | collisionSelect path site kind shape free next ih =>
      intro full choices theta
      exact ih (generalCutOutput_free_isFull _ path (Finset.univ.erase site) full)
        choices.2 theta.2

/-- The complete actual fixed-normal J integral equals its restriction to
the actual projected clocks and SAME flattened Y. Original literal Q/event,
all original-end radii, B, compensation and native normalizations remain.
No measurability of the arbitrary compensation or event is needed for this
pointwise support equality of nonnegative integrals. -/
theorem exists_literal_graph_time_velocity_restrict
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
          ∂Measure.pi (fun _ : ↥selected => (volume : Measure ℝ))) =
          ∫⁻ time in T, ∫⁻ velocity in V, J time velocity
            ∂Measure.pi (fun _ : ↥selected => (volume : Measure (Velocity d)))
            ∂Measure.pi (fun _ : ↥selected => (volume : Measure ℝ)) := by
  intro selected outputName
  obtain ⟨Y, measurableY, volumeY, includes⟩ :=
    exists_parameter_image_of_readbackGraph selection choices orientations witness full
      d omega Cv L large threshold shapes X radiusOne
  refine ⟨Y, measurableY, volumeY, ?_⟩
  intro lowest labels tau fA epsilon initialLinks event presentations B weight
    originalQ allEdgeQ cutoff radius J T V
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
  have outside (time : ↥selected → ℝ) (velocity : ↥selected → Velocity d)
      (notIn : ¬ (time ∈ T ∧ velocity ∈ V)) : J time velocity = 0 := by
    let theta := (terminalCoordinates selection d).symm
      (fun terminal => (time terminal, (omega terminal, velocity terminal)))
    calc
      J time velocity = normalizedUnweightedTracePairing selection choices full d epsilon theta
          (fun _ => 0) := by
        apply congrArg (normalizedUnweightedTracePairing selection choices full d epsilon theta)
        funext obs
        by_cases graph : (parameterProjection selection d theta, obs.2) ∈
            readbackGraph selection choices orientations full d epsilon presentations
        · rw [ite_eq_left graph]
          by_cases bounded : obs.2 ∈ radius
          · have zero : allEdgeQ obs.2 = 0 := by
              by_contra nonzero
              apply notIn
              exact ⟨selectedClocks_mem_projectedDomain_of_graph_literal_ne_zero
                selection choices orientations full d lowest labels tau fA epsilon initialLinks
                event presentations omega time velocity obs.2 graph nonzero,
                includes presentations epsilon time velocity obs.2 graph bounded
                  (cutoff obs.2 nonzero)⟩
            rw [Set.indicator_of_mem bounded, zero, zero_mul, mul_zero]
          · rw [Set.indicator_of_notMem bounded, mul_zero]
        · rw [ite_eq_right graph]
      _ = 0 := trace_zero selection d epsilon full choices theta
  have restrictVelocity (time : ↥selected → ℝ) :
      (∫⁻ velocity, J time velocity
        ∂Measure.pi (fun _ : ↥selected => (volume : Measure (Velocity d)))) =
        ∫⁻ velocity in V, J time velocity
          ∂Measure.pi (fun _ : ↥selected => (volume : Measure (Velocity d))) := by
    rw [← lintegral_indicator measurableV (J time)]
    apply lintegral_congr
    intro velocity
    by_cases member : velocity ∈ V
    · exact (Set.indicator_of_mem member (J time)).symm
    · rw [Set.indicator_of_notMem member,
        outside time velocity (fun both => member both.2)]
  calc
    (∫⁻ time, ∫⁻ velocity, J time velocity
      ∂Measure.pi (fun _ : ↥selected => (volume : Measure (Velocity d)))
      ∂Measure.pi (fun _ : ↥selected => (volume : Measure ℝ))) =
        ∫⁻ time, ∫⁻ velocity in V, J time velocity
          ∂Measure.pi (fun _ : ↥selected => (volume : Measure (Velocity d)))
          ∂Measure.pi (fun _ : ↥selected => (volume : Measure ℝ)) :=
      lintegral_congr restrictVelocity
    _ = ∫⁻ time in T, ∫⁻ velocity in V, J time velocity
        ∂Measure.pi (fun _ : ↥selected => (volume : Measure (Velocity d)))
        ∂Measure.pi (fun _ : ↥selected => (volume : Measure ℝ)) := by
      rw [← lintegral_indicator measurableT]
      apply lintegral_congr
      intro time
      by_cases member : time ∈ T
      · exact (Set.indicator_of_mem member (fun clock : ↥selected → ℝ =>
          ∫⁻ velocity in V, J clock velocity
            ∂Measure.pi (fun _ : ↥selected => (volume : Measure (Velocity d))))).symm
      · rw [Set.indicator_of_notMem member]
        calc
          (∫⁻ velocity in V, J time velocity
            ∂Measure.pi (fun _ : ↥selected => (volume : Measure (Velocity d)))) =
              ∫⁻ velocity in V, (0 : ℝ≥0∞)
                ∂Measure.pi (fun _ : ↥selected => (volume : Measure (Velocity d))) :=
            lintegral_congr (fun velocity => outside time velocity (fun both => member both.1))
          _ = 0 := lintegral_zero

end

end Boltzmann.Molecule.ActualMixedGraphSupportRestriction
