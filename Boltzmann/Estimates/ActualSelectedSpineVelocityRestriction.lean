module

public import Boltzmann.Estimates.ActualSelectedSpineParameterImage
public import Boltzmann.Molecule.ActualSelectedSpineClockRestriction

/-!
# Restrict the SAME fixed-dyadic literal native trace from T to T intersect V

Fix actual normal angles, logarithmic size constants and original dyadic n
before choosing the SAME measurable Y supplied by C2349. Every theta, the
literal density/event and its arbitrary multiplicative compensation follow Y.
The original all-edge logarithmic cutoff is explicit only on nonzero actualQ.

Outside V, each retained graph test is zero: either its original-end dyadic
indicator vanishes, or C2349 and the actualQ cutoff force actualQ to vanish.
The positive inverse Gaussian of C2345 remains inside the literal trace as
a permitted weight. No majorant replaces Q, no source-AE claim is transferred,
and no graph, clock restriction, source law or product-volume estimate is added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSelectedSpineVelocityRestriction

open Classical MeasureTheory
open ActualGeneralFreeFullness
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualNativeFreeSpine
open ActualSelectedFreeSpineAngular ActualSelectedSpineDensityMajorant
open ActualSelectedSpineParameterReader ActualSelectedSpineGraphMajorant
open ActualSelectedSpineTerminalMap ActualSelectedParameterCoordinates
open ActualSelectedSpineParameterImage ActualSelectedSpineClockDomain
open ActualProjectedClockDomain ActualSelectedSpineOriginalFlux
open scoped ENNReal BigOperators

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
  {spine : FreeSpine tree}

private theorem trace_zero (mask : Mask spine) (d : ℕ) (epsilon : ℝ) :
    ∀ (full : data.IsFull) (choices : Choices mask) (theta : Angles mask d),
      unweightedTracePairing mask choices full d epsilon theta (fun _ => 0) = 0 := by
  induction mask with
  | leaf data wf =>
      intro full choices theta
      exact lintegral_zero
  | normalKeep deletion shape free rest next ih =>
      intro full choices theta
      simpa only [unweightedTracePairing, lintegral_zero] using
        ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) choices theta
  | normalSelect deletion shape free rest next ih =>
      intro full choices theta
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices.2 theta.2
  | sameSideTwo deletion shape sameSide free rest next ih =>
      intro full choices theta
      simpa only [unweightedTracePairing, lintegral_zero] using
        ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) choices theta
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed
      free rest next ih =>
      intro full choices theta
      simpa only [unweightedTracePairing, lintegral_zero] using
        ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) choices theta

/-- For each ORIGINAL dyadic n, the SAME compensated literal trace already
restricted to the actual projected clock domain T equals its restriction to
T intersect the actual selected-parameter velocity image. The original event,
fA, all original end cutoffs, graph, B and multiplicative weight are unchanged.
Y precedes all theta and literal-input variables; no Y-support is assumed. -/
theorem exists_literal_dyadic_graph_projectedClock_velocity_restrict
    (mask : Mask spine) (choices : Choices mask) (orientations : Orientations mask)
    (witness : IncomingWitness mask choices orientations) (full : data.IsFull)
    (d : ℕ) (epsilon Cv : ℝ)
    (omega : ↥(selectedTerminalComponents mask) → Velocity d)
    (unit : ∀ t, ‖omega t‖ = 1)
    (large : 3 ≤ |Real.log epsilon|)
    (threshold : (6 * Real.exp (2 * Real.pi)) ^ (9 * d) ≤ |Real.log epsilon|)
    (shapes : ∀ terminal : TerminalComponent tree, terminal ∉ selectedTerminalComponents mask →
      (terminalData tree terminal).incidence.PieceIsElementary Finset.univ Finset.univ ∨
        (terminalData tree terminal).incidence.atomCount = 0)
    (n : ↥data.incidence.endEdges → ℕ) :
    let selected := selectedTerminalComponents mask
    let outputName : Fin d × ↥selected ≃ Fin (d * selected.card) :=
      (Fintype.equivFin (Fin d × ↥selected)).trans
        (finCongr (by simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]))
    ∃ Y : Set (EuclideanSpace ℝ (Fin (d * selected.card))), MeasurableSet Y ∧
      volume Y ≤ ENNReal.ofReal
        (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^ data.incidence.atomCount *
          |Real.log epsilon| ^
            ((1 + 8 * (d : ℝ) * max 0 Cv) * ((Finset.univ \ selected).card : ℝ)) *
          ∏ edge : ↥data.incidence.endEdges, ((2 : ℝ) ^ n edge) ^ d) ∧
      ∀ (lowest : 1 ≤ data.layers.bounds.ellLo)
        (labels : NormalizedLineLabeling data.incidence) (tau : PositiveLayerWidth)
        (fA : ApproximateOneParticleDensity d)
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
          ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) →
        let dyadic : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence) :=
          {state | ∀ edge : ↥data.incidence.endEdges, ‖(state.1 edge.val).2‖ ≤ (2 : ℝ) ^ n edge}
        let J := fun theta : Angles mask d =>
          unweightedTracePairing mask choices full d epsilon theta
            (fun obs => if (parameterProjection mask d theta, obs) ∈
              readbackGraph mask orientations d presentations epsilon then
              ENNReal.ofReal B * dyadic.indicator
                (fun state => allEdgeQ state * weight state) obs.2 else 0)
        let T : Set (Angles mask d) := {theta |
          selectedClocks mask d (parameterProjection mask d theta) ∈
            projectedDomain data.layers tau (Finset.univ \ selectedOriginalAtoms mask)}
        let V : Set (Angles mask d) := {theta |
          WithLp.toLp 2 (fun i =>
            (parameterCoordinates mask d (parameterProjection mask d theta)
              ((selectedAtomTerminalEquiv mask).symm (outputName.symm i).2)).2
                (outputName.symm i).1) ∈ Y}
        (∫⁻ theta in T, J theta ∂selectedAngleMeasure mask d) =
          ∫⁻ theta in T ∩ V, J theta ∂selectedAngleMeasure mask d := by
  intro selected outputName
  obtain ⟨Y, measurableY, volumeY, includes⟩ :=
    exists_parameter_image_of_readbackGraph mask choices orientations witness
      d omega unit Cv |Real.log epsilon| large threshold shapes
      (fun edge => (2 : ℝ) ^ n edge) (fun _ => one_le_pow₀ (by norm_num))
  refine ⟨Y, measurableY, volumeY, ?_⟩
  intro lowest labels tau fA initialLinks event presentations B weight
    originalQ allEdgeQ cutoff dyadic J T V
  have measurableVector : Measurable (fun theta : Angles mask d =>
      WithLp.toLp 2 (fun i : Fin (d * selected.card) =>
        (parameterCoordinates mask d (parameterProjection mask d theta)
          ((selectedAtomTerminalEquiv mask).symm (outputName.symm i).2)).2
            (outputName.symm i).1)) := by
    apply (WithLp.measurable_toLp 2 _).comp
    apply Measurable.of_eval
    intro i
    exact (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) _).measurable.comp
      (((measurable_pi_apply ((selectedAtomTerminalEquiv mask).symm (outputName.symm i).2)).comp
        ((measurable_parameterCoordinates mask d).comp
          (measurable_parameterProjection mask d))).snd)
  have measurableV : MeasurableSet V := measurableY.preimage measurableVector
  have outside (theta : Angles mask d) (notIn : theta ∉ V) : J theta = 0 := by
    calc
      J theta = unweightedTracePairing mask choices full d epsilon theta (fun _ => 0) := by
        apply unweightedTracePairing_congr mask choices full d epsilon theta
        intro obs
        by_cases graph : (parameterProjection mask d theta, obs) ∈
            readbackGraph mask orientations d presentations epsilon
        · rw [ite_eq_left graph]
          by_cases radius : obs.2 ∈ dyadic
          · have zero : allEdgeQ obs.2 = 0 := by
              by_contra nonzero
              exact notIn (includes presentations epsilon theta obs.1 obs.2 graph
                radius (cutoff obs.2 nonzero))
            rw [Set.indicator_of_mem radius, zero, zero_mul, mul_zero]
          · rw [Set.indicator_of_notMem radius, mul_zero]
        · rw [ite_eq_right graph]
      _ = 0 := trace_zero mask d epsilon full choices theta
  calc
    (∫⁻ theta in T, J theta ∂selectedAngleMeasure mask d) =
        ∫⁻ theta in T, V.indicator J theta ∂selectedAngleMeasure mask d := by
      apply lintegral_congr
      intro theta
      by_cases member : theta ∈ V
      · exact (Set.indicator_of_mem member J).symm
      · rw [Set.indicator_of_notMem member, outside theta member]
    _ = ∫⁻ theta in V ∩ T, J theta ∂selectedAngleMeasure mask d :=
      setLIntegral_indicator measurableV J
    _ = ∫⁻ theta in T ∩ V, J theta ∂selectedAngleMeasure mask d := by
      rw [Set.inter_comm]

end

end Boltzmann.Molecule.ActualSelectedSpineVelocityRestriction
