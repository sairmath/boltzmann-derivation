module

public import Boltzmann.Molecule.ActualSelectedSpineOriginalFlux
public import Boltzmann.Molecule.ActualSelectedSpineGraphMajorant
public import Boltzmann.Estimates.ActualSourceSelectedFluxGaussian

/-!
# The actual finite selected Gaussian with its joint readback graph

Paper (9.65)--(9.68), on the existing full O FreeSpine Mask. The original
selected atoms and their literal flux product are derived from the cut;
the existing real-scale P9.8 bound supplies the SAME B and every omitted
clock estimate. The finite observed-product good-set argument removes
precisely the selected density factors, without inserting an extra flux
in the original source integral. The concrete original regular-contact,
clock/partner and flux graph is inserted BEFORE density removal and stays
inside the unweighted continuation. All kept operators retain their current
state and order, and the complete Q remains inside the continuation.

No source law, selected-product matching, Gaussian bound or measure
normalization is assumed. This is not arbitrary C/fixed-subtree coverage,
the later dyadic all-end step, full P8.18/P6.2 or Theorem 1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSelectedSpineGraphGaussian

open Classical MeasureTheory Section10
open ActualProfileCutTree ActualNativeFreeSpine ActualSelectedFreeSpineAngular
open ActualSelectedSpineFluxWeight ActualSelectedSpineOriginalFlux
open ActualSelectedSpineDensityMajorant ActualSourceSelectedFluxGaussian
open ActualSelectedSpineParameterReader ActualSelectedSpineGraphMajorant
open scoped ENNReal BigOperators

noncomputable section

private theorem measurable_bottom_gaussian
    {M : RawIncidence} {d : ℕ} (rate : ℝ) :
    Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
      ENNReal.ofReal (Real.exp (rate *
        ∑ edge ∈ M.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2))) := by
  have energy : Measurable
      (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
        ∑ edge ∈ M.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) := by
    apply Finset.measurable_sum
    intro edge _member
    fun_prop
  exact ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.measurable.comp (measurable_const.mul energy))

/-- The complete original Gaussian integral is dominated by the same
finite selected-angle integral with ONLY its selected density factors
removed. All real-scale constants, the SAME B, complete Q, actual kept
kernels and every original projected-clock bound survive. -/
theorem original_real_scale_gaussian_selected_spine_graph_bound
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
                ∀ Q : Definition73AllEdgeRealAssociatedVariables d M.data.incidence → ℝ≥0∞,
                  Measurable Q →
                  (∀ state, Q state ≠ 0 → ∀ edge : M.data.incidence.Edge,
                    ‖(state.1 edge).2‖ ≤ |Real.log scales.epsilon| ^ Cv) →
                  (∫⁻ state, Q state * ENNReal.ofReal (Real.exp (-2 * gamma *
                      ∑ edge ∈ M.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2))
                    ∂schedule.definition73ScheduledRegularJointMeasure presentations scales.epsilon) ≤
                  ENNReal.ofReal (scales.epsilon ^ (d - 1)) ^ selectedCount mask *
                    ∫⁻ theta, unweightedTracePairing mask choices full d scales.epsilon theta
                      (fun obs => if (parameterProjection mask d theta, obs) ∈
                        readbackGraph mask orientations d presentations scales.epsilon then
                        ENNReal.ofReal B * Q obs.2 *
                          ENNReal.ofReal (Real.exp (-gamma *
                            ∑ edge ∈ M.data.incidence.bottomEndEdges,
                              ‖(obs.2.1 edge).2‖ ^ 2)) else 0)
                      ∂selectedAngleMeasure mask d := by
  have prefactors := original_real_scale_selected_flux_gaussian
    d layers Gamma dimension tau Cv
  dsimp only at prefactors ⊢
  obtain ⟨constantOne, exponentNonnegative, epsilonPositive, prefactors⟩ := prefactors
  refine ⟨constantOne, exponentNonnegative, epsilonPositive, ?_⟩
  intro scales dimensionEq layersEq positive small ell M lowest highest crossings
    componentClusters clusterParticles clusterRecollisions clauseC presentations gamma
    gammaLower gammaUpper tree spine mask full schedule
  have hd : 0 < d := by omega
  obtain ⟨choices, orientations, incoming, angular⟩ :=
    exists_graph_majorant_of_source_flux_bound mask full schedule presentations
  obtain ⟨B, bOne, fluxBound, clockBound⟩ :=
    prefactors scales dimensionEq layersEq positive small ell M lowest highest
      crossings componentClusters clusterParticles clusterRecollisions clauseC
      presentations gamma gammaLower gammaUpper
  refine ⟨choices, orientations, B, incoming, bOne, clockBound, ?_⟩
  intro Q hQ cutoff
  let energy : Definition73AllEdgeRealAssociatedVariables d M.data.incidence → ℝ :=
    fun state => ∑ edge ∈ M.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2
  let weighted : Definition73AllEdgeRealAssociatedVariables d M.data.incidence → ℝ≥0∞ :=
    fun state => Q state * ENNReal.ofReal (Real.exp (-2 * gamma * energy state))
  let upper : Definition73AllEdgeRealAssociatedVariables d M.data.incidence → ℝ≥0∞ :=
    fun state => ENNReal.ofReal B * Q state *
      ENNReal.ofReal (Real.exp (-gamma * energy state))
  have hweighted : Measurable weighted := hQ.mul (measurable_bottom_gaussian (-2 * gamma))
  have hupper : Measurable upper :=
    (measurable_const.mul hQ).mul (measurable_bottom_gaussian (-gamma))
  apply angular d hd scales.epsilon positive weighted upper hweighted hupper
  filter_upwards [fluxBound schedule,
    ae_scheduledRegularJointMeasure_selectedFlux_eq_original_product
      mask d scales.epsilon schedule presentations] with state bound product
  by_cases nonzero : Q state = 0
  · simp only [weighted, upper, nonzero, zero_mul, mul_zero, le_refl]
  · have selected := bound (cutoff state nonzero) (selectedOriginalAtoms mask)
    rw [← product] at selected
    have scaled := mul_le_mul_right selected (Q state)
    dsimp only [weighted, upper]
    rw [mul_left_comm (Q state), ← mul_assoc (Q state) (ENNReal.ofReal B),
      mul_comm (Q state) (ENNReal.ofReal B)] at scaled
    exact scaled

end

end Boltzmann.Molecule.ActualSelectedSpineGraphGaussian
