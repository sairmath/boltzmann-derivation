module

public import Boltzmann.Estimates.ActualSelectedSpineGraphSupremum
public import Boltzmann.Molecule.ActualSelectedSpineClockRestriction

/-!
# The actual literal associated input with selected clocks restricted

Apply the existing graph-retaining dyadic supremum bound to the SAME
literal equation-(7.8) input multiplied by the positive inverse Gaussian.
The source Gaussian cancels exactly, so the left side is the original
regular full-associated lower integral, including its original event and
epsilon prefactor. The compensating exponential is NOT removed from the
right side: it remains in each complete original-end dyadic native trace.

The literal input factor supplies pointwise clock support even after this
multiplication. C2342 therefore restricts each outer selected-angle measure
to the actual projected clock domain before any further enlargement.
Geometry, incoming witness, B and all omitted-clock bounds precede the
literal density, initial-link and event inputs. The original all-edge
velocity cutoff is explicit; no producer or narrower event is invented.
This is not a T/Y volume bound, native-gain estimate or general C result.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualLiteralSelectedClockConsumer

open Classical MeasureTheory Section10
open ActualProfileCutTree ActualNativeFreeSpine ActualSelectedFreeSpineAngular
open ActualSelectedSpineDensityMajorant ActualSelectedSpineParameterReader
open ActualSelectedSpineGraphMajorant ActualSelectedSpineClockDomain
open ActualProjectedClockDomain ActualSelectedSpineOriginalFlux
open ActualSelectedSpineGraphSupremum ActualSelectedSpineClockRestriction
open ActualEndDyadicSupremum
open scoped ENNReal BigOperators

noncomputable section

/-- The original literal regular-associated input is bounded by the SAME
dyadic supremum of complete native traces, with actual projected clocks.
Positive Gaussian compensation is retained explicitly inside every trace;
no compensation bound, product-volume identity or native gain is asserted. -/
theorem original_real_scale_literal_dyadic_supremum_projected_clock_bound
    (d layers Gamma : ℕ) (dimension : 2 ≤ d)
    (tau : PositiveLayerWidth) (Cv : ℝ) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let A := c * (1 + 8 * (Gamma : ℝ))
    let C := Real.exp (64 * A ^ 3) * c
    let K : ℝ := ((2 * (((10 * d) ^ 2) ^ layers * (10 * d) + 1) + 1 : ℕ) : ℝ)
    let Cstar := max (max 0 Cv + 2) (K + 1)
    let epsilon0 := min (Real.exp (-((Gamma : ℝ) + 2)))
      (Real.exp (-max 3 (max (Real.exp ((2 * A) ^ 3 * (2 * (layers : ℝ)) ^ 2))
        (tau.1 : ℝ)⁻¹)))
    1 ≤ C ∧ 0 ≤ Cstar ∧ 0 < epsilon0 ∧
      ∀ (scales : RealScaleSequence), scales.dimension = d → scales.layers = layers →
        0 < scales.epsilon → scales.epsilon ≤ epsilon0 →
        ∀ (ell : PositiveCumulantLayerIndex scales.layers) (M : LabeledMolecule),
          M.data.layers.bounds.ellLo = 1 → M.data.layers.bounds.ellHi = ell.1 →
          (∀ layer : AtomLayer M.data.layers.bounds,
            ((M.data.layers.linesCrossingAt layer).card : ℝ) ≤ scales.A layer.1) →
          (∀ (layer : AtomLayer M.data.layers.bounds)
            (component : M.data.ExactLayerComponent layer),
            (M.data.exactLayerComponentClusterNumber layer component : ℝ) <
              scales.Lambda layer.1) →
          (∀ (layer : AtomLayer M.data.layers.bounds)
            (cluster : M.data.ExactLayerCluster layer),
            (M.data.exactLayerClusterParticleNumber layer cluster : ℝ) ≤
              scales.Lambda layer.1) →
          (∀ (layer : AtomLayer M.data.layers.bounds)
            (cluster : M.data.ExactLayerCluster layer),
            M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster ≤
              (Gamma : ℤ)) →
          M.data.ExactDefinition320ClauseC M.wellFormed →
          ∀ (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
            (gamma : ℝ), |Real.log scales.epsilon|⁻¹ ≤ gamma → gamma ≤ 1 →
            ∀ (tree : CutTree M.data M.wellFormed) (spine : FreeSpine tree)
              (mask : Mask spine) (full : M.data.IsFull)
              (schedule : M.data.incidence.Definition73AtomLinearization),
              ∃ (choices : Choices mask) (orientations : Orientations mask) (B : ℝ),
                IncomingWitness mask choices orientations ∧ 1 ≤ B ∧
                (∀ omitted : Finset M.data.incidence.Atom,
                  ENNReal.ofReal B * volume (ActualProjectedClockDomain.projectedDomain
                    M.data.layers tau omitted) ≤
                    ENNReal.ofReal (((Real.sqrt gamma)⁻¹ * C * (tau.1 : ℝ)) ^
                      M.data.incidence.atomCount * |Real.log scales.epsilon| ^
                        (Cstar * ((M.definition71Rho : ℝ) + (omitted.card : ℝ))))) ∧
                dyadicGaussianConstant gamma ^ M.data.incidence.endEdges.card ≠ ⊤ ∧
                ∀ (lowestPositive : 1 ≤ M.data.layers.bounds.ellLo)
                  (labels : NormalizedLineLabeling M.data.incidence)
                  (fA : ApproximateOneParticleDensity d)
                  (initialLinks : AdmissibleInitialLinkFactor
                    (d := d) M.wellFormed labels scales.epsilon)
                  (event : Set (Definition73RealAssociatedVariables d M.data.incidence)),
                  MeasurableSet event →
                  let originalQ := event.indicator (fun input => ENNReal.ofReal
                    (definition73RealTimeZeroExtension
                      (definition73FullLiteralEquation78Input full lowestPositive
                        labels tau fA initialLinks) input))
                  let allEdgeQ := fun raw :
                      Definition73AllEdgeRealAssociatedVariables d M.data.incidence =>
                    originalQ
                      ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full).symm raw)
                  (∀ state, allEdgeQ state ≠ 0 → ∀ edge : M.data.incidence.Edge,
                    ‖(state.1 edge).2‖ ≤ |Real.log scales.epsilon| ^ Cv) →
                  let T : Set (Angles mask d) := {theta |
                    selectedClocks mask d (parameterProjection mask d theta) ∈
                      projectedDomain M.data.layers tau
                        (Finset.univ \ selectedOriginalAtoms mask)}
                  schedule.definition73FullRegularAssociatedLIntegral full
                    M.wellFormed.linePathWellFormed presentations scales.epsilon originalQ ≤
                  (ENNReal.ofReal (definition73AssociatedEpsilonFactor
                      d M.data.incidence scales.epsilon) *
                    ENNReal.ofReal (scales.epsilon ^ (d - 1)) ^ selectedCount mask) *
                    (dyadicGaussianConstant gamma ^ M.data.incidence.endEdges.card *
                      ⨆ n : ↥M.data.incidence.endEdges → ℕ,
                        (∏ edge : ↥M.data.incidence.endEdges,
                          ENNReal.ofReal (Real.exp
                            (-(gamma / 16) * ((2 : ℝ) ^ n edge) ^ 2))) *
                          (∫⁻ theta in T,
                            unweightedTracePairing mask choices full d scales.epsilon theta
                              (fun obs => if (parameterProjection mask d theta, obs) ∈
                                readbackGraph mask orientations d presentations scales.epsilon then
                                ENNReal.ofReal B *
                                  ({state : Definition73AllEdgeRealAssociatedVariables d
                                    M.data.incidence | ∀ edge : ↥M.data.incidence.endEdges,
                                      ‖(state.1 edge.val).2‖ ≤ (2 : ℝ) ^ n edge}).indicator
                                    (fun state => allEdgeQ state * ENNReal.ofReal
                                      (Real.exp (2 * gamma *
                                        ∑ edge ∈ M.data.incidence.bottomEndEdges,
                                          ‖(state.1 edge).2‖ ^ 2))) obs.2 else 0)
                            ∂selectedAngleMeasure mask d)) := by
  intro c A C K Cstar epsilon0
  have original := original_real_scale_dyadic_supremum_selected_spine_graph_bound
    d layers Gamma dimension tau Cv
  dsimp only at original
  obtain ⟨constantOne, exponentNonnegative, epsilonPositive, original⟩ := original
  refine ⟨constantOne, exponentNonnegative, epsilonPositive, ?_⟩
  intro scales dimensionEq layersEq positive small ell M lowest highest crossings
    componentClusters clusterParticles clusterRecollisions clauseC presentations gamma
    gammaLower gammaUpper tree spine mask full schedule
  obtain ⟨choices, orientations, B, incoming, bOne, clockBound, finiteGaussian, bound⟩ :=
    original scales dimensionEq layersEq positive small ell M lowest highest crossings
      componentClusters clusterParticles clusterRecollisions clauseC presentations gamma
      gammaLower gammaUpper tree spine mask full schedule
  refine ⟨choices, orientations, B, incoming, bOne, clockBound, finiteGaussian, ?_⟩
  intro lowestPositive labels fA initialLinks event hevent originalQ allEdgeQ cutoff T
  let sourceChart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
    (d := d) full
  have originalMeasurable : Measurable originalQ :=
    (ENNReal.measurable_ofReal.comp
      (measurable_definition73RealTimeZeroExtension
        (measurable_definition73FullLiteralEquation78Input
          full lowestPositive labels tau fA initialLinks))).indicator hevent
  have allEdgeMeasurable : Measurable allEdgeQ :=
    originalMeasurable.comp sourceChart.symm.measurable
  let energy : Definition73AllEdgeRealAssociatedVariables d M.data.incidence → ℝ :=
    fun state => ∑ edge ∈ M.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2
  let weight : Definition73AllEdgeRealAssociatedVariables d M.data.incidence → ℝ≥0∞ :=
    fun state => ENNReal.ofReal (Real.exp (2 * gamma * energy state))
  let compensated : Definition73AllEdgeRealAssociatedVariables d M.data.incidence → ℝ≥0∞ :=
    fun state => allEdgeQ state * weight state
  have measurableEnergy : Measurable energy := by
    apply Finset.measurable_sum
    intro edge _member
    fun_prop
  have measurableWeight : Measurable weight :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul measurableEnergy))
  have measurableCompensated : Measurable compensated :=
    allEdgeMeasurable.mul measurableWeight
  have support (state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence)
      (nonzero : compensated state ≠ 0) : allEdgeQ state ≠ 0 := by
    intro zero
    exact nonzero (by simp only [compensated, zero, zero_mul])
  have cancel (state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence) :
      compensated state * ENNReal.ofReal (Real.exp (-2 * gamma * energy state)) =
        allEdgeQ state := by
    have exponent : 2 * gamma * energy state + -2 * gamma * energy state = 0 := by ring
    dsimp only [compensated, weight]
    rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
      exponent, Real.exp_zero, ENNReal.ofReal_one, mul_one]
  let J : (↥M.data.incidence.endEdges → ℕ) → ℝ≥0∞ := fun n =>
    ∫⁻ theta, unweightedTracePairing mask choices full d scales.epsilon theta
      (fun obs => if (parameterProjection mask d theta, obs) ∈
        readbackGraph mask orientations d presentations scales.epsilon then
        ENNReal.ofReal B *
          ({state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence |
            ∀ edge : ↥M.data.incidence.endEdges,
              ‖(state.1 edge.val).2‖ ≤ (2 : ℝ) ^ n edge}).indicator compensated obs.2 else 0)
      ∂selectedAngleMeasure mask d
  let restrictedJ : (↥M.data.incidence.endEdges → ℕ) → ℝ≥0∞ := fun n =>
    ∫⁻ theta in T, unweightedTracePairing mask choices full d scales.epsilon theta
      (fun obs => if (parameterProjection mask d theta, obs) ∈
        readbackGraph mask orientations d presentations scales.epsilon then
        ENNReal.ofReal B *
          ({state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence |
            ∀ edge : ↥M.data.incidence.endEdges,
              ‖(state.1 edge.val).2‖ ≤ (2 : ℝ) ^ n edge}).indicator compensated obs.2 else 0)
      ∂selectedAngleMeasure mask d
  have clocks (n : ↥M.data.incidence.endEdges → ℕ) : J n = restrictedJ n :=
    lintegral_literal_dyadic_graph_eq_projectedClock_restrict mask choices orientations
      full d lowestPositive labels tau fA scales.epsilon initialLinks event
      presentations B n weight
  have compensatedBound := bound compensated measurableCompensated
    (fun state nonzero => cutoff state (support state nonzero))
  have sourceEqual :
      (∫⁻ state, compensated state * ENNReal.ofReal (Real.exp (-2 * gamma * energy state))
        ∂schedule.definition73ScheduledRegularJointMeasure presentations scales.epsilon) =
      ∫⁻ state, allEdgeQ state
        ∂schedule.definition73ScheduledRegularJointMeasure presentations scales.epsilon :=
    lintegral_congr cancel
  have actualBound := sourceEqual.symm.le.trans compensatedBound
  change (∫⁻ state, allEdgeQ state
      ∂schedule.definition73ScheduledRegularJointMeasure presentations scales.epsilon) ≤
    ENNReal.ofReal (scales.epsilon ^ (d - 1)) ^ selectedCount mask *
      (dyadicGaussianConstant gamma ^ M.data.incidence.endEdges.card *
        ⨆ n : ↥M.data.incidence.endEdges → ℕ,
          (∏ edge : ↥M.data.incidence.endEdges,
            ENNReal.ofReal (Real.exp (-(gamma / 16) * ((2 : ℝ) ^ n edge) ^ 2))) * J n)
    at actualBound
  simp_rw [clocks] at actualBound
  have sourcePairing :
      (∫⁻ input, originalQ input
        ∂schedule.definition73FullRegularAssociatedMeasure full
          M.wellFormed.linePathWellFormed presentations scales.epsilon) =
      ∫⁻ state, allEdgeQ state
        ∂schedule.definition73ScheduledRegularJointMeasure presentations scales.epsilon := by
    rw [← schedule.definition73FullRegularAssociatedMeasure_map_allEdge full
      M.wellFormed.linePathWellFormed presentations scales.epsilon,
      lintegral_map allEdgeMeasurable sourceChart.measurable]
    apply lintegral_congr
    intro input
    exact congrArg originalQ (sourceChart.symm_apply_apply input).symm
  change ENNReal.ofReal (definition73AssociatedEpsilonFactor
      d M.data.incidence scales.epsilon) *
    (∫⁻ input, originalQ input
      ∂schedule.definition73FullRegularAssociatedMeasure full
        M.wellFormed.linePathWellFormed presentations scales.epsilon) ≤ _
  rw [sourcePairing]
  have scaled := mul_le_mul'
    (le_refl (ENNReal.ofReal (definition73AssociatedEpsilonFactor
      d M.data.incidence scales.epsilon))) actualBound
  simpa only [restrictedJ, compensated, weight, energy, mul_assoc] using scaled

end

end Boltzmann.Molecule.ActualLiteralSelectedClockConsumer
