module

public import Boltzmann.Estimates.ActualSelectedSpineGraphGaussian
public import Boltzmann.Estimates.ActualWholeEndEnergyBalance
public import Boltzmann.Molecule.ActualRegularLocalEnergy

/-!
# All-original-end Gaussian with the same actual readback graph

Apply the graph-retaining C2333 Gaussian source bound to the compensated
complete test. Original local energy and the whole-end telescope supply
allEndEnergy ≤ 2 * bottomEnergy on the OWN source, with the isolated
empty-end correction retained. The gamma/2 compensation cancels pointwise
inside each branch of the SAME concrete readback graph indicator.

The graph was inserted before density removal. It is not imposed on the
older enlarged C2321/C2323 trace afterward. Choices, incoming witness, B,
every original omitted-clock bound, complete Q, ordered kept native
kernels and the exact selected surface scalar all remain unchanged.
No source/energy/support premise, angular AE transfer, normal recovery,
mixed-C coverage or T/Y volume/gain completion is added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSelectedSpineGraphAllEnd

open Classical MeasureTheory Section10
open ActualProfileCutTree ActualNativeFreeSpine ActualSelectedFreeSpineAngular
open ActualSelectedSpineDensityMajorant ActualSelectedSpineGraphGaussian
open ActualWholeEndEnergyBalance ActualRegularLocalEnergy
open ActualSelectedSpineParameterReader ActualSelectedSpineGraphMajorant
open scoped ENNReal BigOperators

noncomputable section

private theorem ae_original_allEnd_energy_le_twice_bottom
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    ∀ᵐ source ∂schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon,
      (∑ edge ∈ M.endEdges, ‖(source.1 edge).2‖ ^ 2) ≤
        2 * ∑ edge ∈ M.bottomEndEdges, ‖(source.1 edge).2‖ ^ 2 := by
  filter_upwards [ae_scheduledRegularJointMeasure_local_energy
    schedule hpath presentations epsilon] with source localEnergy
  have top := sum_topEnd_energy_eq_sum_bottomEnd_energy
    M hpath presentations (fun edge => (source.1 edge).2) localEnergy
  have ends := Finset.sum_union_inter (s₁ := M.bottomEndEdges) (s₂ := M.topEndEdges)
    (f := fun edge => ‖(source.1 edge).2‖ ^ 2)
  rw [M.bottomEndEdges_union_topEndEdges hpath,
    M.bottomEndEdges_inter_topEndEdges hpath, top] at ends
  have emptyNonnegative : 0 ≤ ∑ edge ∈ M.emptyEndEdges, ‖(source.1 edge).2‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  linarith

private theorem measurable_compensation
    {M : RawIncidence} {d : ℕ} (gamma : ℝ) :
    Measurable (fun source : Definition73AllEdgeRealAssociatedVariables d M =>
      ENNReal.ofReal (Real.exp
        (gamma * (∑ edge ∈ M.bottomEndEdges, ‖(source.1 edge).2‖ ^ 2) -
          (gamma / 2) * ∑ edge ∈ M.endEdges, ‖(source.1 edge).2‖ ^ 2))) := by
  have energy (edges : Finset M.Edge) : Measurable
      (fun source : Definition73AllEdgeRealAssociatedVariables d M =>
        ∑ edge ∈ edges, ‖(source.1 edge).2‖ ^ 2) := by
    apply Finset.measurable_sum
    intro edge _member
    fun_prop
  exact ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
    ((measurable_const.mul (energy M.bottomEndEdges)).sub
      (measurable_const.mul (energy M.endEdges))))

private theorem compensation_mul_bottom_gaussian
    (coefficient value : ℝ≥0∞) (gamma bottomEnergy endEnergy : ℝ) :
    coefficient * (value * ENNReal.ofReal
        (Real.exp (gamma * bottomEnergy - (gamma / 2) * endEnergy))) *
        ENNReal.ofReal (Real.exp (-gamma * bottomEnergy)) =
      coefficient * value * ENNReal.ofReal (Real.exp (-(gamma / 2) * endEnergy)) := by
  have exponent : gamma * bottomEnergy - (gamma / 2) * endEnergy +
      (-gamma * bottomEnergy) = -(gamma / 2) * endEnergy := by ring
  rw [← mul_assoc coefficient value,
    mul_assoc (coefficient * value),
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, exponent]

/-- The original finite selected Gaussian consumer with the SAME choices,
B, clock estimates and ordered native continuation, now carrying the exact
all-original-end coefficient gamma/2. Its energy input is derived on the
actual original source; compensation cancels pointwise in the trace. -/
theorem original_real_scale_allEnd_gaussian_selected_spine_graph_bound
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
                          ENNReal.ofReal (Real.exp (-(gamma / 2) *
                            ∑ edge ∈ M.data.incidence.endEdges,
                              ‖(obs.2.1 edge).2‖ ^ 2)) else 0)
                      ∂selectedAngleMeasure mask d := by
  have original := original_real_scale_gaussian_selected_spine_graph_bound
    d layers Gamma dimension tau Cv
  dsimp only at original ⊢
  obtain ⟨constantOne, exponentNonnegative, epsilonPositive, original⟩ := original
  refine ⟨constantOne, exponentNonnegative, epsilonPositive, ?_⟩
  intro scales dimensionEq layersEq positive small ell M lowest highest crossings
    componentClusters clusterParticles clusterRecollisions clauseC presentations gamma
    gammaLower gammaUpper tree spine mask full schedule
  obtain ⟨choices, orientations, B, incoming, bOne, clockBound, angular⟩ :=
    original scales dimensionEq layersEq positive small ell M lowest highest crossings
      componentClusters clusterParticles clusterRecollisions clauseC presentations gamma
      gammaLower gammaUpper tree spine mask full schedule
  refine ⟨choices, orientations, B, incoming, bOne, clockBound, ?_⟩
  intro Q hQ cutoff
  let bottomEnergy : Definition73AllEdgeRealAssociatedVariables d M.data.incidence → ℝ :=
    fun state => ∑ edge ∈ M.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2
  let endEnergy : Definition73AllEdgeRealAssociatedVariables d M.data.incidence → ℝ :=
    fun state => ∑ edge ∈ M.data.incidence.endEdges, ‖(state.1 edge).2‖ ^ 2
  let compensated : Definition73AllEdgeRealAssociatedVariables d M.data.incidence → ℝ≥0∞ :=
    fun state => Q state * ENNReal.ofReal
      (Real.exp (gamma * bottomEnergy state - (gamma / 2) * endEnergy state))
  have measurableCompensated : Measurable compensated :=
    hQ.mul (measurable_compensation gamma)
  have support (state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence)
      (nonzero : compensated state ≠ 0) : Q state ≠ 0 := by
    intro zero
    exact nonzero (by simp only [compensated, zero, zero_mul])
  have gammaNonnegative : 0 ≤ gamma :=
    (inv_nonneg.mpr (abs_nonneg (Real.log scales.epsilon))).trans gammaLower
  have sourceBound :
      (∫⁻ state, Q state * ENNReal.ofReal (Real.exp (-2 * gamma * bottomEnergy state))
        ∂schedule.definition73ScheduledRegularJointMeasure presentations scales.epsilon) ≤
      ∫⁻ state, compensated state *
        ENNReal.ofReal (Real.exp (-2 * gamma * bottomEnergy state))
        ∂schedule.definition73ScheduledRegularJointMeasure presentations scales.epsilon := by
    apply lintegral_mono_ae
    filter_upwards [ae_original_allEnd_energy_le_twice_bottom
      schedule M.wellFormed.linePathWellFormed presentations scales.epsilon]
      with state energyBound
    have exponentNonnegative : 0 ≤
        gamma * bottomEnergy state - (gamma / 2) * endEnergy state := by
      have scaled := mul_le_mul_of_nonneg_left energyBound
        (div_nonneg gammaNonnegative (by norm_num : (0 : ℝ) ≤ 2))
      dsimp only [bottomEnergy, endEnergy]
      nlinarith
    have factorOne : (1 : ℝ≥0∞) ≤ ENNReal.ofReal
        (Real.exp (gamma * bottomEnergy state - (gamma / 2) * endEnergy state)) := by
      simpa only [ENNReal.ofReal_one] using
        ENNReal.ofReal_le_ofReal (Real.one_le_exp exponentNonnegative)
    have testBound : Q state ≤ compensated state := by
      simpa only [compensated, mul_one] using mul_le_mul_right factorOne (Q state)
    exact mul_le_mul_left testBound _
  have bound := angular compensated measurableCompensated
    (fun state nonzero => cutoff state (support state nonzero))
  refine sourceBound.trans (bound.trans_eq ?_)
  apply congrArg (fun value : ℝ≥0∞ =>
    ENNReal.ofReal (scales.epsilon ^ (d - 1)) ^ selectedCount mask * value)
  apply lintegral_congr
  intro theta
  apply unweightedTracePairing_congr mask choices full d scales.epsilon theta
  intro obs
  dsimp only [compensated, bottomEnergy, endEnergy]
  split_ifs
  · exact compensation_mul_bottom_gaussian _ _ _ _ _
  · rfl

end

end Boltzmann.Molecule.ActualSelectedSpineGraphAllEnd
