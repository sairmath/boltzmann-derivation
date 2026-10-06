module

public import Boltzmann.Estimates.ActualSelectedSpineDyadicConsumer
public import Boltzmann.Estimates.ActualEndDyadicSupremum

/-!
# Actual finite selected-spine dyadic supremum consumer

Reuse the original-end scalar sum-to-supremum theorem after the actual
dyadic source application. The SAME geometry, incoming witness, B, all
omitted-clock bounds and complete ordered native continuation are retained.
The gamma-dependent coefficient is finite from the original epsilon range;
its literal original-end cardinality includes fixed and isolated empty ends.
No new scalar estimate, source identity or operator-norm premise is assumed.
This is the (9.69)--(9.71) finite O-spine consumer, not volume/gain completion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSelectedSpineDyadicSupremum

open Classical MeasureTheory Section10
open ActualProfileCutTree ActualNativeFreeSpine ActualSelectedFreeSpineAngular
open ActualSelectedSpineDensityMajorant ActualSelectedSpineDyadicConsumer
open ActualEndDyadicSupremum
open scoped ENNReal BigOperators

noncomputable section

/-- Consume the actual finite dyadic source bound with the existing literal
all-end sum-to-supremum estimate. All original inputs and witnesses survive. -/
theorem original_real_scale_dyadic_supremum_selected_spine_bound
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
                ∀ Q : Definition73AllEdgeRealAssociatedVariables d M.data.incidence → ℝ≥0∞,
                  Measurable Q →
                  (∀ state, Q state ≠ 0 → ∀ edge : M.data.incidence.Edge,
                    ‖(state.1 edge).2‖ ≤ |Real.log scales.epsilon| ^ Cv) →
                  (∫⁻ state, Q state * ENNReal.ofReal (Real.exp (-2 * gamma *
                      ∑ edge ∈ M.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2))
                    ∂schedule.definition73ScheduledRegularJointMeasure presentations scales.epsilon) ≤
                  ENNReal.ofReal (scales.epsilon ^ (d - 1)) ^ selectedCount mask *
                    (dyadicGaussianConstant gamma ^ M.data.incidence.endEdges.card *
                      ⨆ n : ↥M.data.incidence.endEdges → ℕ,
                        (∏ edge : ↥M.data.incidence.endEdges,
                          ENNReal.ofReal (Real.exp
                            (-(gamma / 16) * ((2 : ℝ) ^ n edge) ^ 2))) *
                          angularUnweightedTracePairing mask choices full d scales.epsilon
                            (fun obs => ENNReal.ofReal B *
                              ({state : Definition73AllEdgeRealAssociatedVariables d
                                M.data.incidence | ∀ edge : ↥M.data.incidence.endEdges,
                                  ‖(state.1 edge.val).2‖ ≤ (2 : ℝ) ^ n edge}).indicator
                                Q obs.2)) := by
  have original := original_real_scale_dyadic_selected_spine_bound
    d layers Gamma dimension tau Cv
  dsimp only at original ⊢
  obtain ⟨constantOne, exponentNonnegative, epsilonPositive, original⟩ := original
  refine ⟨constantOne, exponentNonnegative, epsilonPositive, ?_⟩
  intro scales dimensionEq layersEq positive small ell M lowest highest crossings
    componentClusters clusterParticles clusterRecollisions clauseC presentations gamma
    gammaLower gammaUpper tree spine mask full schedule
  obtain ⟨choices, orientations, B, incoming, bOne, clockBound, bound⟩ :=
    original scales dimensionEq layersEq positive small ell M lowest highest crossings
      componentClusters clusterParticles clusterRecollisions clauseC presentations gamma
      gammaLower gammaUpper tree spine mask full schedule
  have epsilonSmall : scales.epsilon < 1 := by
    apply lt_of_le_of_lt (small.trans (min_le_left _ _))
    apply Real.exp_lt_one_iff.mpr
    have gammaNat : (0 : ℝ) ≤ (Gamma : ℝ) := Nat.cast_nonneg Gamma
    linarith
  have gammaPositive : 0 < gamma :=
    (inv_pos.mpr (abs_pos.mpr
      (Real.log_ne_zero_of_pos_of_ne_one positive (ne_of_lt epsilonSmall)))).trans_le gammaLower
  refine ⟨choices, orientations, B, incoming, bOne, clockBound,
    ENNReal.pow_ne_top (dyadicGaussianConstant_ne_top gammaPositive), ?_⟩
  intro Q hQ cutoff
  let J : (↥M.data.incidence.endEdges → ℕ) → ℝ≥0∞ := fun n =>
    angularUnweightedTracePairing mask choices full d scales.epsilon
      (fun obs => ENNReal.ofReal B *
        ({state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence |
          ∀ edge : ↥M.data.incidence.endEdges,
            ‖(state.1 edge.val).2‖ ≤ (2 : ℝ) ^ n edge}).indicator Q obs.2)
  have sourceBound :
      (∫⁻ state, Q state * ENNReal.ofReal (Real.exp (-2 * gamma *
          ∑ edge ∈ M.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2))
        ∂schedule.definition73ScheduledRegularJointMeasure presentations scales.epsilon) ≤
      ENNReal.ofReal (scales.epsilon ^ (d - 1)) ^ selectedCount mask *
        ∑' n : ↥M.data.incidence.endEdges → ℕ,
          (∏ edge : ↥M.data.incidence.endEdges,
            ENNReal.ofReal (Real.exp
              (-(gamma / 8) * ((2 : ℝ) ^ n edge) ^ 2))) * J n :=
    bound Q hQ cutoff
  exact sourceBound.trans (mul_le_mul' le_rfl
    (allEnd_tsum_product_gaussian_mul_le_pow_mul_iSup M.data.incidence gamma J))

end

end Boltzmann.Molecule.ActualSelectedSpineDyadicSupremum
