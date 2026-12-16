module

public import Boltzmann.Estimates.ActualSelectedSpineGraphAllEnd
public import Boltzmann.Estimates.ActualEndDyadicGaussian

/-!
# Original-source dyadic localization retaining the actual readback graph

Apply the graph-retaining all-end bound to each localized ORIGINAL test.
The SAME geometry, orientations, B and every omitted-clock bound precede
all Q and every dyadic index. Compensation cancels pointwise INSIDE G;
outside G both integrands remain zero. No posthoc restriction of the older
enlarged unweighted trace and no original-source AE angular transfer occur.

The full dyadic family labels every original end, including fixed and
isolated empty ends. The coefficients gamma/2 and gamma/8, original source,
complete Q, selected surface power, leaf source and ordered current-state
native kernels are unchanged. The full countable sum is an upper-bound
enlargement, not equality with a finite logarithmic cap. No new trace
linearity package, normal reader, T/Y domain bound or mixed-C scope is added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSelectedSpineGraphDyadic

open Classical MeasureTheory Set Section10
open ActualProfileCutTree ActualNativeFreeSpine ActualSelectedFreeSpineAngular
open ActualSelectedSpineDensityMajorant ActualSelectedSpineGraphAllEnd
open ActualEndDyadicGaussian
open ActualSelectedSpineParameterReader ActualSelectedSpineGraphMajorant
open scoped ENNReal BigOperators

noncomputable section

private def dyadicDomain {d : ℕ} (M : RawIncidence) (n : ↥M.endEdges → ℕ) :
    Set (Definition73AllEdgeRealAssociatedVariables d M) :=
  {source | ∀ edge : ↥M.endEdges, ‖(source.1 edge.val).2‖ ≤ (2 : ℝ) ^ n edge}

private def dyadicWeight (M : RawIncidence) (gamma : ℝ) (n : ↥M.endEdges → ℕ) :
    ℝ≥0∞ :=
  ∏ edge : ↥M.endEdges,
    ENNReal.ofReal (Real.exp (-(gamma / 8) * ((2 : ℝ) ^ n edge) ^ 2))

private def localized {d : ℕ} (M : RawIncidence) (gamma : ℝ)
    (n : ↥M.endEdges → ℕ) (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞)
    (source : Definition73AllEdgeRealAssociatedVariables d M) : ℝ≥0∞ :=
  (dyadicDomain M n).indicator Q source *
    ENNReal.ofReal (Real.exp ((gamma / 2) *
      ∑ edge ∈ M.endEdges, ‖(source.1 edge).2‖ ^ 2))

private theorem measurable_dyadicDomain {d : ℕ} (M : RawIncidence)
    (n : ↥M.endEdges → ℕ) : MeasurableSet (dyadicDomain (d := d) M n) := by
  simp only [dyadicDomain, ofPred_forall]
  apply MeasurableSet.iInter
  intro edge
  exact measurableSet_le
    ((measurable_snd.comp ((measurable_pi_apply edge.val).comp measurable_fst)).norm)
    measurable_const

private theorem measurable_energy {d : ℕ} (M : RawIncidence) (edges : Finset M.Edge) :
    Measurable (fun source : Definition73AllEdgeRealAssociatedVariables d M =>
      ∑ edge ∈ edges, ‖(source.1 edge).2‖ ^ 2) := by
  apply Finset.measurable_sum
  intro edge _member
  fun_prop

private theorem measurable_localized {d : ℕ} (M : RawIncidence) (gamma : ℝ)
    (n : ↥M.endEdges → ℕ) (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞)
    (hQ : Measurable Q) : Measurable (localized M gamma n Q) :=
  (hQ.indicator (measurable_dyadicDomain M n)).mul
    (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_energy M M.endEdges))))

private theorem localized_mul_gaussian {d : ℕ} (M : RawIncidence) (gamma : ℝ)
    (n : ↥M.endEdges → ℕ) (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞)
    (coefficient : ℝ≥0∞) (source : Definition73AllEdgeRealAssociatedVariables d M) :
    coefficient * localized M gamma n Q source *
      ENNReal.ofReal (Real.exp (-(gamma / 2) *
        ∑ edge ∈ M.endEdges, ‖(source.1 edge).2‖ ^ 2)) =
      coefficient * (dyadicDomain M n).indicator Q source := by
  let energy := ∑ edge ∈ M.endEdges, ‖(source.1 edge).2‖ ^ 2
  have cancel : ENNReal.ofReal (Real.exp ((gamma / 2) * energy)) *
      ENNReal.ofReal (Real.exp (-(gamma / 2) * energy)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    have exponent : (gamma / 2) * energy + -(gamma / 2) * energy = 0 := by ring
    rw [exponent, Real.exp_zero, ENNReal.ofReal_one]
  change coefficient * ((dyadicDomain M n).indicator Q source *
    ENNReal.ofReal (Real.exp ((gamma / 2) * energy))) *
      ENNReal.ofReal (Real.exp (-(gamma / 2) * energy)) = _
  rw [← mul_assoc coefficient, mul_assoc (coefficient * _), cancel, mul_one]

private theorem source_le_dyadic_localized {d : ℕ} (M : RawIncidence)
    (gamma : ℝ) (positive : 0 < gamma) (small : gamma ≤ 1)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞)
    (source : Definition73AllEdgeRealAssociatedVariables d M) :
    Q source ≤ ∑' n : ↥M.endEdges → ℕ, dyadicWeight M gamma n *
      localized M gamma n Q source := by
  have major := allEndGaussian_le_tsum_dyadicFamily M
    (fun edge => (source.1 edge).2) positive small
  have factors (n : ↥M.endEdges → ℕ) :
      (∏ edge : ↥M.endEdges,
        {x : ℝ | x ≤ (2 : ℝ) ^ n edge}.indicator
          (fun _ => ENNReal.ofReal (Real.exp (-(gamma / 8) *
            ((2 : ℝ) ^ n edge) ^ 2))) ‖(source.1 edge.val).2‖) =
      (dyadicDomain M n).indicator (fun _ => dyadicWeight M gamma n) source := by
    by_cases inside : source ∈ dyadicDomain M n
    · rw [Set.indicator_of_mem inside]
      apply Finset.prod_congr rfl
      intro edge _member
      exact Set.indicator_of_mem (s := {x : ℝ | x ≤ (2 : ℝ) ^ n edge})
        (inside edge) _
    · rw [Set.indicator_of_notMem inside]
      change ¬ ∀ edge : ↥M.endEdges,
        ‖(source.1 edge.val).2‖ ≤ (2 : ℝ) ^ n edge at inside
      obtain ⟨edge, outside⟩ := not_forall.mp inside
      exact Finset.prod_eq_zero (Finset.mem_univ edge)
        (Set.indicator_of_notMem (s := {x : ℝ | x ≤ (2 : ℝ) ^ n edge}) outside _)
  simp_rw [factors] at major
  let energy := ∑ edge ∈ M.endEdges, ‖(source.1 edge).2‖ ^ 2
  let compensate := ENNReal.ofReal (Real.exp ((gamma / 2) * energy))
  have cancel : compensate * ENNReal.ofReal (Real.exp (-(gamma / 2) * energy)) = 1 := by
    dsimp only [compensate]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    have exponent : (gamma / 2) * energy + -(gamma / 2) * energy = 0 := by ring
    rw [exponent, Real.exp_zero, ENNReal.ofReal_one]
  calc
    Q source = (Q source * compensate) *
        ENNReal.ofReal (Real.exp (-(gamma / 2) * energy)) := by
      rw [mul_assoc, cancel, mul_one]
    _ ≤ (Q source * compensate) * ∑' n : ↥M.endEdges → ℕ,
        (dyadicDomain M n).indicator (fun _ => dyadicWeight M gamma n) source :=
      mul_le_mul_right major (Q source * compensate)
    _ = ∑' n : ↥M.endEdges → ℕ,
        dyadicWeight M gamma n * localized M gamma n Q source := by
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro n
      by_cases inside : source ∈ dyadicDomain M n
      · simp only [localized, Set.indicator_of_mem inside]
        change (Q source * compensate) * dyadicWeight M gamma n =
          dyadicWeight M gamma n * (Q source * compensate)
        exact mul_comm _ _
      · simp only [localized, Set.indicator_of_notMem inside, mul_zero, zero_mul]

/-- The original finite selected source is bounded by the literal end-labelled
dyadic sum of its SAME complete angular/native continuation. All geometric
witnesses and B precede every Q and every dyadic family member. -/
theorem original_real_scale_dyadic_selected_spine_graph_bound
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
                    ∑' n : ↥M.data.incidence.endEdges → ℕ,
                      (∏ edge : ↥M.data.incidence.endEdges,
                        ENNReal.ofReal (Real.exp
                          (-(gamma / 8) * ((2 : ℝ) ^ n edge) ^ 2))) *
                        (∫⁻ theta, unweightedTracePairing mask choices full d scales.epsilon theta
                          (fun obs => if (parameterProjection mask d theta, obs) ∈
                            readbackGraph mask orientations d presentations scales.epsilon then
                            ENNReal.ofReal B *
                              ({source : Definition73AllEdgeRealAssociatedVariables d M.data.incidence |
                                ∀ edge : ↥M.data.incidence.endEdges,
                                  ‖(source.1 edge.val).2‖ ≤ (2 : ℝ) ^ n edge}).indicator Q obs.2
                            else 0)
                          ∂selectedAngleMeasure mask d) := by
  have original := original_real_scale_allEnd_gaussian_selected_spine_graph_bound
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
  change _ ≤ ENNReal.ofReal (scales.epsilon ^ (d - 1)) ^ selectedCount mask *
    ∑' n : ↥M.data.incidence.endEdges → ℕ,
      dyadicWeight M.data.incidence gamma n *
        (∫⁻ theta, unweightedTracePairing mask choices full d scales.epsilon theta
          (fun obs => if (parameterProjection mask d theta, obs) ∈
            readbackGraph mask orientations d presentations scales.epsilon then
            ENNReal.ofReal B * (dyadicDomain M.data.incidence n).indicator Q obs.2 else 0)
          ∂selectedAngleMeasure mask d)
  have epsilonSmall : scales.epsilon < 1 := by
    apply lt_of_le_of_lt (small.trans (min_le_left _ _))
    apply Real.exp_lt_one_iff.mpr
    have gammaNat : (0 : ℝ) ≤ (Gamma : ℝ) := Nat.cast_nonneg Gamma
    linarith
  have gammaPositive : 0 < gamma :=
    (inv_pos.mpr (abs_pos.mpr
      (Real.log_ne_zero_of_pos_of_ne_one positive (ne_of_lt epsilonSmall)))).trans_le gammaLower
  let bottomGaussian : Definition73AllEdgeRealAssociatedVariables d M.data.incidence → ℝ≥0∞ :=
    fun source => ENNReal.ofReal (Real.exp (-2 * gamma *
      ∑ edge ∈ M.data.incidence.bottomEndEdges, ‖(source.1 edge).2‖ ^ 2))
  have measurableBottom : Measurable bottomGaussian :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_energy M.data.incidence M.data.incidence.bottomEndEdges)))
  have measurableLocal (n : ↥M.data.incidence.endEdges → ℕ) :
      Measurable (localized M.data.incidence gamma n Q) :=
    measurable_localized M.data.incidence gamma n Q hQ
  have support (n : ↥M.data.incidence.endEdges → ℕ)
      (source : Definition73AllEdgeRealAssociatedVariables d M.data.incidence)
      (nonzero : localized M.data.incidence gamma n Q source ≠ 0) :
      Q source ≠ 0 := by
    intro zero
    apply nonzero
    simp only [localized, Set.indicator_apply, zero, ite_self, zero_mul]
  have each (n : ↥M.data.incidence.endEdges → ℕ) :
      (∫⁻ source, localized M.data.incidence gamma n Q source * bottomGaussian source
        ∂schedule.definition73ScheduledRegularJointMeasure presentations scales.epsilon) ≤
      ENNReal.ofReal (scales.epsilon ^ (d - 1)) ^ selectedCount mask *
        (∫⁻ theta, unweightedTracePairing mask choices full d scales.epsilon theta
          (fun obs => if (parameterProjection mask d theta, obs) ∈
            readbackGraph mask orientations d presentations scales.epsilon then
            ENNReal.ofReal B * (dyadicDomain M.data.incidence n).indicator Q obs.2 else 0)
          ∂selectedAngleMeasure mask d) := by
    have bound := angular (localized M.data.incidence gamma n Q) (measurableLocal n)
      (fun source nonzero => cutoff source (support n source nonzero))
    refine bound.trans_eq ?_
    apply congrArg (fun value : ℝ≥0∞ =>
      ENNReal.ofReal (scales.epsilon ^ (d - 1)) ^ selectedCount mask * value)
    apply lintegral_congr
    intro theta
    apply unweightedTracePairing_congr mask choices full d scales.epsilon theta
    intro obs
    split_ifs
    · exact localized_mul_gaussian M.data.incidence gamma n Q _ _
    · rfl
  have pointwise (source : Definition73AllEdgeRealAssociatedVariables d M.data.incidence) :=
    source_le_dyadic_localized M.data.incidence gamma gammaPositive gammaUpper Q source
  have distribute (source : Definition73AllEdgeRealAssociatedVariables d M.data.incidence) :
      (∑' n : ↥M.data.incidence.endEdges → ℕ,
        dyadicWeight M.data.incidence gamma n * localized M.data.incidence gamma n Q source) *
        bottomGaussian source =
      ∑' n : ↥M.data.incidence.endEdges → ℕ, dyadicWeight M.data.incidence gamma n *
        (localized M.data.incidence gamma n Q source * bottomGaussian source) := by
    rw [← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro n
    exact mul_assoc _ _ _
  calc
    _ ≤ ∫⁻ source, (∑' n : ↥M.data.incidence.endEdges → ℕ,
        dyadicWeight M.data.incidence gamma n * localized M.data.incidence gamma n Q source) *
          bottomGaussian source
        ∂schedule.definition73ScheduledRegularJointMeasure presentations scales.epsilon :=
      lintegral_mono (fun source => mul_le_mul_left (pointwise source) (bottomGaussian source))
    _ = ∑' n : ↥M.data.incidence.endEdges → ℕ, dyadicWeight M.data.incidence gamma n *
        ∫⁻ source, localized M.data.incidence gamma n Q source * bottomGaussian source
          ∂schedule.definition73ScheduledRegularJointMeasure presentations scales.epsilon := by
      simp_rw [distribute]
      rw [lintegral_tsum (f := fun n source =>
        dyadicWeight M.data.incidence gamma n *
          (localized M.data.incidence gamma n Q source * bottomGaussian source)) (fun n =>
        (((measurableLocal n).mul measurableBottom).const_mul
          (dyadicWeight M.data.incidence gamma n)).aemeasurable)]
      apply tsum_congr
      intro n
      exact lintegral_const_mul _ ((measurableLocal n).mul measurableBottom)
    _ ≤ ∑' n : ↥M.data.incidence.endEdges → ℕ, dyadicWeight M.data.incidence gamma n *
        (ENNReal.ofReal (scales.epsilon ^ (d - 1)) ^ selectedCount mask *
          (∫⁻ theta, unweightedTracePairing mask choices full d scales.epsilon theta
            (fun obs => if (parameterProjection mask d theta, obs) ∈
              readbackGraph mask orientations d presentations scales.epsilon then
              ENNReal.ofReal B * (dyadicDomain M.data.incidence n).indicator Q obs.2 else 0)
            ∂selectedAngleMeasure mask d)) :=
      ENNReal.tsum_le_tsum (fun n => mul_le_mul_right (each n) _)
    _ = _ := by
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro n
      exact mul_left_comm _ _ _

end

end Boltzmann.Molecule.ActualSelectedSpineGraphDyadic
