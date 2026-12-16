module

public import Boltzmann.Molecule.ActualSelectedSpineClockDomain

/-!
# The literal dyadic native trace integrates on the actual projected clocks

Consume the pointwise clock support of the SAME literal equation-(7.8)
input inside the retained graph. The original dyadic end cutoff, B and any
nonnegative multiplicative continuation remain unchanged. This permits the
actual Gaussian compensation without asserting support for an unrelated majorant.
The resulting equality restricts only the outer selected
angle measure; every native kernel and its current state stays in place.
No source-AE assertion is transferred to the unweighted trace. This is the
time-domain step of the actual T/Y application, not its velocity volume or
the remaining native estimates.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSelectedSpineClockRestriction

open Classical MeasureTheory
open ActualGeneralFreeFullness
open ActualProfileCutTree ActualNativeFreeSpine ActualSelectedFreeSpineAngular
open ActualSelectedSpineDensityMajorant ActualSelectedSpineParameterReader
open ActualSelectedSpineGraphMajorant ActualSelectedSpineClockDomain
open ActualProjectedClockDomain ActualSelectedSpineOriginalFlux
open scoped ENNReal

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

/-- The precise graph-retaining dyadic integral appearing after the
original-source Gaussian estimate equals its restriction to the literal
projected time domain. The full original input/event, all original end
radii, B and the supplied multiplicative weight are preserved, even when
B, the weight or a fiber integral vanishes or is infinite. -/
theorem lintegral_literal_dyadic_graph_eq_projectedClock_restrict
    (mask : Mask spine) (choices : Choices mask) (orientations : Orientations mask)
    (full : data.IsFull) (d : ℕ)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) (epsilon : ℝ)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels epsilon)
    (event : Set (Definition73RealAssociatedVariables d data.incidence))
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (B : ℝ) (n : ↥data.incidence.endEdges → ℕ)
    (weight : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞) :
    let originalQ := event.indicator (fun input => ENNReal.ofReal
      (definition73RealTimeZeroExtension
        (definition73FullLiteralEquation78Input full lowest labels tau fA initialLinks) input))
    let allEdgeQ := fun raw : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      originalQ ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full).symm raw)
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
    (∫⁻ theta, J theta ∂selectedAngleMeasure mask d) =
      ∫⁻ theta in T, J theta ∂selectedAngleMeasure mask d := by
  intro originalQ allEdgeQ dyadic J T
  have measurableT : MeasurableSet T :=
    (measurableSet_projectedDomain data.layers tau
      (Finset.univ \ selectedOriginalAtoms mask)).preimage
      ((measurable_selectedClocks mask d).comp (measurable_parameterProjection mask d))
  have outside (theta : Angles mask d) (notIn : theta ∉ T) : J theta = 0 := by
    calc
      J theta = unweightedTracePairing mask choices full d epsilon theta (fun _ => 0) := by
        apply unweightedTracePairing_congr mask choices full d epsilon theta
        intro obs
        by_cases graph : (parameterProjection mask d theta, obs) ∈
            readbackGraph mask orientations d presentations epsilon
        · have zero : allEdgeQ obs.2 = 0 := by
            by_contra nonzero
            exact notIn (selectedClocks_mem_projectedDomain_of_graph_literal_ne_zero
              mask orientations full d lowest labels tau fA epsilon initialLinks event
              presentations theta obs graph nonzero)
          rw [ite_eq_left graph]
          by_cases radius : obs.2 ∈ dyadic
          · rw [Set.indicator_of_mem radius, zero, zero_mul, mul_zero]
          · rw [Set.indicator_of_notMem radius, mul_zero]
        · rw [ite_eq_right graph]
      _ = 0 := trace_zero mask d epsilon full choices theta
  rw [← lintegral_indicator measurableT J]
  apply lintegral_congr
  intro theta
  by_cases member : theta ∈ T
  · exact (Set.indicator_of_mem member J).symm
  · rw [Set.indicator_of_notMem member, outside theta member]

end

end Boltzmann.Molecule.ActualSelectedSpineClockRestriction
