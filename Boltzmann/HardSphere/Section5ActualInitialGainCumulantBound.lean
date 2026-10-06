module

public import Boltzmann.HardSphere.Section5ActualInitialCumulantLocalGraph
public import Boltzmann.HardSphere.Section5InitialGainForestWeight
public import Boltzmann.Main.Proposition518Equation582CorrectedCandidateSpatialDensityAllSubsets
public import Boltzmann.Estimates.Proposition518Equation579H0RestrictedCoverageCandidateBridge

/-!
# The genuine initial cumulant and the corrected initial forest weight

The signed local graph identity is used before taking absolute values. For
each fixed tail the coefficient-one forest injection supplies close edges
and pairwise separated hit isolated vertices. Only those isolated vertices
consume the existing equation-(5.82) coverage estimate. The original
partition normalization and all inverse factorials are retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological

open Classical MeasureTheory Boltzmann.Main Boltzmann.Molecule Boltzmann.Estimates
  Boltzmann.Statistical Section5InitialGainForestWeight
  Section5InitialGainLocalGraphBound Section5InitialGainLocalPenroseBound
open scoped BigOperators ENNReal
noncomputable section

namespace ActualInitialGainBound

private noncomputable instance forestFintype (Q : Finset ℕ) :
    Fintype (Equation571InitialGainForest Q) := Fintype.ofFinite _

private theorem gain_subset {Q : Finset ℕ} (forest : Equation571InitialGainForest Q) :
    forest.gainSet ⊆ Q := by
  intro label member
  exact ((forest.mem_gainSet_iff label).mp member).1

private def gainLabels {s : ℕ} (Q : PaperLabelSubset s)
    (forest : Equation571InitialGainForest Q.1) : PaperLabelSubset s :=
  ⟨forest.gainSet, Finset.mem_powerset.mpr
    ((gain_subset forest).trans (Finset.mem_powerset.mp Q.2))⟩

private def gainRoot {d s : ℕ} (Q : PaperLabelSubset s)
    (forest : Equation571InitialGainForest Q.1) (root : LabelConfiguration d Q.1) :
    LabelConfiguration d forest.gainSet :=
  fun label => root ⟨label.1, gain_subset forest label.2⟩

private def admissible {d s : ℕ} (epsilon : ℝ) (Q : PaperLabelSubset s)
    (forest : Equation571InitialGainForest Q.1) (root : LabelConfiguration d Q.1) : Prop :=
  forest.pairs ⊆ actualInitialHeadCloseEdges epsilon Q.1 root ∧
    ∀ first second : Equation571InitialVertex Q.1,
      first.1 ∈ forest.gainSet → second.1 ∈ forest.gainSet →
        s(first, second) ∉ actualInitialHeadCloseEdges epsilon Q.1 root

private def coverage {d s n : ℕ} (epsilon : ℝ) (Q : PaperLabelSubset s)
    (forest : Equation571InitialGainForest Q.1) (root : LabelConfiguration d Q.1)
    (tail : Configuration d n) : ℝ≥0∞ :=
  if admissible epsilon Q forest root then
    retainedTailCoverageIndicator
      (fun label : Equation580RetainedLabel (gainLabels Q forest) =>
        position (gainRoot Q forest root label))
      (fun label : Equation580TailLabel s n =>
        position (tail (equation580TailLabelEquivFin s n label))) epsilon
  else 0

private theorem coverage_measurable {d s n : ℕ} (epsilon : ℝ) (Q : PaperLabelSubset s)
    (forest : Equation571InitialGainForest Q.1) (root : LabelConfiguration d Q.1) :
    Measurable (coverage (n := n) epsilon Q forest root) := by
  change Measurable (fun tail : Configuration d n => coverage epsilon Q forest root tail)
  by_cases good : admissible epsilon Q forest root
  · simp only [coverage, ite_eq_left good]
    unfold retainedTailCoverageIndicator
    apply Finset.measurable_prod
    intro label _
    apply Measurable.ite
    · change MeasurableSet {tail : Configuration d n |
        ∃ index : Equation580TailLabel s n,
          dist (position (root ⟨label.1, gain_subset forest label.2⟩))
            (position (tail (equation580TailLabelEquivFin s n index))) ≤ epsilon}
      rw [Set.ofPred_exists]
      apply MeasurableSet.iUnion
      intro index
      apply measurableSet_le _ measurable_const
      exact measurable_const.dist ((measurable_pi_apply
        (equation580TailLabelEquivFin s n index)).fst)
    · exact measurable_const
    · exact measurable_const
  · simp only [coverage, ite_eq_right good]
    exact measurable_const

private theorem gain_pairwise {d s : ℕ} (epsilon : ℝ) (Q : PaperLabelSubset s)
    (forest : Equation571InitialGainForest Q.1) (root : LabelConfiguration d Q.1)
    (good : admissible epsilon Q forest root) :
    ∀ first second : Equation580RetainedLabel (gainLabels Q forest), first ≠ second →
      epsilon ≤ dist (position (gainRoot Q forest root first))
        (position (gainRoot Q forest root second)) := by
  intro first second different
  apply le_of_not_gt
  intro close
  let a : Equation571InitialVertex Q.1 := ⟨first.1, gain_subset forest first.2⟩
  let b : Equation571InitialVertex Q.1 := ⟨second.1, gain_subset forest second.2⟩
  apply good.2 a b first.2 second.2
  simp only [actualInitialHeadCloseEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  change ¬ s(a, b).IsDiag ∧
    dist (position (root a)) (position (root b)) < epsilon
  refine ⟨?_, close⟩
  rw [Sym2.mk_isDiag_iff]
  intro same
  exact different (Subtype.ext (congrArg
    (fun vertex : Equation571InitialVertex Q.1 => vertex.1) same))

private theorem external_eq_one {d s : ℕ} (epsilon : ℝ) (Q : PaperLabelSubset s)
    (forest : Equation571InitialGainForest Q.1) (root : LabelConfiguration d Q.1)
    (good : admissible epsilon Q forest root) :
    equation579H0RestrictedExternalIndicator (gainLabels Q forest) (gainLabels Q forest)
      Finset.Subset.rfl (gainRoot Q forest root) epsilon = 1 := by
  have separated := gain_pairwise epsilon Q forest root good
  unfold equation579H0RestrictedExternalIndicator retainedPairwiseNonoverlapIndicator
  rw [ite_eq_left separated, one_mul]
  apply ite_eq_left
  intro _ second
  exact False.elim (second.2.2 second.2.1)

private theorem coverage_eq_one_of_supported {d s n : ℕ} (epsilon : ℝ)
    (Q : PaperLabelSubset s) (root : LabelConfiguration d Q.1) (tail : Configuration d n)
    (forest : SupportedGainForest (actualInitialHeadCloseEdges epsilon Q.1 root)
      (actualInitialTailHitLabels epsilon Q.1 root tail)) :
    coverage epsilon Q forest.1 root tail = 1 := by
  have good : admissible epsilon Q forest.1 root := ⟨forest.2.1, forest.2.2.2⟩
  rw [coverage, ite_eq_left good]
  unfold retainedTailCoverageIndicator
  apply Finset.prod_eq_one
  intro label _
  apply ite_eq_left
  have hit := forest.2.2.1 label.2
  obtain ⟨member, index, close⟩ := (Finset.mem_filter.mp hit).2
  refine ⟨(equation580TailLabelEquivFin s n).symm index, ?_⟩
  change dist (position (root ⟨label.1, gain_subset forest.1 label.2⟩))
    (position (tail ((equation580TailLabelEquivFin s n)
      ((equation580TailLabelEquivFin s n).symm index)))) ≤ epsilon
  rw [Equiv.apply_symm_apply]
  exact close.le

private theorem supported_count_le_coverage {d s n : ℕ} (epsilon : ℝ)
    (Q : PaperLabelSubset s) (root : LabelConfiguration d Q.1) (tail : Configuration d n) :
    (Nat.card (SupportedGainForest (actualInitialHeadCloseEdges epsilon Q.1 root)
      (actualInitialTailHitLabels epsilon Q.1 root tail)) : ℝ≥0∞) ≤
      ∑ forest : Equation571InitialGainForest Q.1, coverage epsilon Q forest root tail := by
  let condition (forest : Equation571InitialGainForest Q.1) : Prop :=
    forest.pairs ⊆ actualInitialHeadCloseEdges epsilon Q.1 root ∧
      forest.gainSet ⊆ actualInitialTailHitLabels epsilon Q.1 root tail ∧
      ∀ first second : Equation571InitialVertex Q.1,
        first.1 ∈ forest.gainSet → second.1 ∈ forest.gainSet →
          s(first, second) ∉ actualInitialHeadCloseEdges epsilon Q.1 root
  change (Nat.card {forest : Equation571InitialGainForest Q.1 // condition forest} : ℝ≥0∞) ≤ _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro forest _
  by_cases supported : condition forest
  · rw [ite_eq_left supported, coverage_eq_one_of_supported epsilon Q root tail ⟨forest, supported⟩]
    norm_num
  · rw [ite_eq_right supported]
    simp only [Nat.cast_zero, zero_le]

private def weightedCoverage {d s : ℕ} (epsilon : ℝ)
    (f0 : OneParticleProbabilityDensity d) (Q : PaperLabelSubset s)
    (forest : Equation571InitialGainForest Q.1) (root : LabelConfiguration d Q.1) : ℝ≥0∞ :=
  (grandCanonicalPartitionFunction d epsilon f0)⁻¹ *
    ∑' n : ℕ, inverseFactorial n * (boltzmannGradActivity d epsilon ^ n *
      ∫⁻ tail : Configuration d n in nonoverlapSet d n epsilon,
        coverage epsilon Q forest root tail * productDensity f0 tail)

private theorem weight_nonnegative {d : ℕ} {Q : Finset ℕ} {epsilon : ℝ}
    (positive : 0 < epsilon) (forest : Equation571InitialGainForest Q)
    (boundary : forest.Edge → InitialLinkBoundaryConvention) (root : LabelConfiguration d Q) :
    0 ≤ initialGainForestWeight forest epsilon boundary root := by
  have far : 0 ≤ initialLinkFarFactor d epsilon := Real.rpow_nonneg positive.le _
  apply mul_nonneg (pow_nonneg far _)
  apply Finset.prod_nonneg
  intro edge _
  rcases initialLinkDistanceFactor_satisfies_printed_relation (boundary edge) d epsilon
      (Section5Equation588.literalInitialForestDistance root edge.1) with near | distant
  · rw [near.2]
    exact zero_le_one
  · rw [distant.2]
    exact far

private theorem weight_of_admissible {d s : ℕ} {epsilon : ℝ}
    (positive : 0 < epsilon) (Q : PaperLabelSubset s)
    (forest : Equation571InitialGainForest Q.1) (root : LabelConfiguration d Q.1)
    (boundary : forest.Edge → InitialLinkBoundaryConvention)
    (good : admissible epsilon Q forest root) :
    initialGainForestWeight forest epsilon boundary root =
      Real.rpow epsilon (initialLinkUpsilon d * (forest.gainSet.card : ℝ)) := by
  rw [initialGainForestWeight_eq_rpow forest epsilon positive.le boundary root]
  have edges : (∏ edge : forest.Edge, initialLinkDistanceFactor (boundary edge) d epsilon
      (Section5Equation588.literalInitialForestDistance root edge.1)) = 1 := by
    apply Finset.prod_eq_one
    intro edge _
    have close := (Finset.mem_filter.mp (good.1 edge.2)).2.2
    change Section5Equation588.literalInitialForestDistance root edge.1 < epsilon at close
    exact initialLinkDistanceFactor_of_lt (boundary edge) close
  rw [edges, mul_one]

private theorem weightedCoverage_le_weight {d s : ℕ}
    (parameters : Proposition325Parameters) (hd : 2 ≤ d)
    (f0 : OneParticleProbabilityDensity d) (Q : PaperLabelSubset s)
    (bounded : Q.1.card ≤ parameters.A 0)
    (candidate : ∀ (H1 : PaperLabelSubset s), H1.1.card ≤ parameters.A 0 →
      ∀ z : PaperConfiguration d s,
        (grandCanonicalPartitionFunction d parameters.epsilon f0)⁻¹ *
          (∑' n : ℕ, inverseFactorial n * (boltzmannGradActivity d parameters.epsilon ^ n *
            equation580PaperCandidateIntegral (n := n) H1 z parameters.epsilon f0)) ≤
          ENNReal.ofReal (parameters.epsilon ^ (initialLinkUpsilon d * (H1.1.card : ℝ))))
    (forest : Equation571InitialGainForest Q.1) (root : LabelConfiguration d Q.1)
    (boundary : forest.Edge → InitialLinkBoundaryConvention) :
    weightedCoverage parameters.epsilon f0 Q forest root ≤
      ENNReal.ofReal (initialGainForestWeight forest parameters.epsilon boundary root) := by
  by_cases good : admissible parameters.epsilon Q forest root
  · have restricted :=
      grandCanonicalWeightedEquation579H0RestrictedCoverageSeries_le_equation580PaperCandidateSeries
        (by omega : 0 < d) (gainLabels Q forest) (gainLabels Q forest)
        Finset.Subset.rfl (gainRoot Q forest root) parameters.epsilon_positive f0
    have retainedBound : (gainLabels Q forest).1.card ≤ parameters.A 0 :=
      (Finset.card_le_card (gain_subset forest)).trans bounded
    have power := candidate (gainLabels Q forest) retainedBound
      (equation579H0PaperConfigurationExtension (gainLabels Q forest) (gainRoot Q forest root))
    have both := restricted.trans power
    rw [grandCanonicalWeightedEquation579H0RestrictedCoverageSeries,
      external_eq_one parameters.epsilon Q forest root good, one_mul] at both
    rw [weight_of_admissible parameters.epsilon_positive Q forest root boundary good]
    simpa only [weightedCoverage, coverage, ite_eq_left good, gainLabels, gainRoot,
      Real.rpow_eq_pow] using both
  · simp only [weightedCoverage, coverage, ite_eq_right good, zero_mul,
      lintegral_zero, mul_zero, tsum_zero]
    exact bot_le

private theorem polynomial_bound {d s n : ℕ} (epsilon : ℝ)
    (Q : PaperLabelSubset s) (root : LabelConfiguration d Q.1) (tail : Configuration d n) :
    ENNReal.ofReal |actualInitialCumulantLocalPolynomial epsilon Q.1 root n tail| ≤
      nonoverlapIndicator d n epsilon tail *
        ∑ forest : Equation571InitialGainForest Q.1, coverage epsilon Q forest root tail := by
  rw [actualInitialCumulantLocalPolynomial_eq_signedGraph]
  by_cases allowed : Nonoverlap epsilon tail
  · rw [nonoverlapIndicator_of_nonoverlap allowed, ENNReal.toReal_one, one_mul, one_mul]
    simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have count := ENNReal.ofReal_le_ofReal
      (localFullSupportSignedSum_abs_le_supportedCount
        (actualInitialHeadCloseEdges epsilon Q.1 root)
        (actualInitialTailHitLabels epsilon Q.1 root tail)
        (actualInitialPhysicalGraph_support epsilon Q.1 root tail).1)
    simp only [ENNReal.ofReal_natCast] at count
    exact count.trans (supported_count_le_coverage epsilon Q root tail)
  · simp only [nonoverlapIndicator_of_not_nonoverlap allowed, ENNReal.toReal_zero,
      zero_mul, abs_zero, ENNReal.ofReal_zero, le_refl]

private def tensor {d : ℕ} (f0 : OneParticleProbabilityDensity d)
    (Q : Finset ℕ) (root : LabelConfiguration d Q) : ℝ≥0∞ :=
  ∏ label : Equation571InitialVertex Q, f0 (root label)

private theorem prefactor_finite {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (Q : Finset ℕ) (root : LabelConfiguration d Q) (n : ℕ) :
    tensor f0 Q root * (grandCanonicalPartitionFunction d epsilon f0)⁻¹ *
      boltzmannGradActivity d epsilon ^ n ≠ ⊤ := by
  apply ENNReal.mul_ne_top
  · apply ENNReal.mul_ne_top
    · exact ENNReal.prod_ne_top (fun label _ => finite (root label))
    · rw [ENNReal.inv_ne_top]
      exact grandCanonicalPartitionFunction_ne_zero d epsilon f0
  · exact ENNReal.pow_ne_top (boltzmannGradActivity_ne_top d positive)

private theorem kernel_bound {d s n : ℕ} {epsilon : ℝ} (positive : 0 < epsilon)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (Q : PaperLabelSubset s) (root : LabelConfiguration d Q.1) (tail : Configuration d n) :
    ‖actualInitialCumulantLocalKernel epsilon f0 Q.1 root n tail‖ₑ ≤
      (tensor f0 Q.1 root * (grandCanonicalPartitionFunction d epsilon f0)⁻¹ *
        boltzmannGradActivity d epsilon ^ n) *
      (nonoverlapSet d n epsilon).indicator
        (fun tail => ∑ forest : Equation571InitialGainForest Q.1,
          coverage epsilon Q forest root tail * productDensity f0 tail) tail := by
  let scalar : ℝ≥0∞ := tensor f0 Q.1 root *
    (grandCanonicalPartitionFunction d epsilon f0)⁻¹ *
    boltzmannGradActivity d epsilon ^ n * productDensity f0 tail
  have scalarFinite : scalar ≠ ⊤ := ENNReal.mul_ne_top
    (prefactor_finite positive f0 finite Q.1 root n)
    (ENNReal.prod_ne_top (fun index _ => finite (tail index)))
  have read : actualInitialCumulantLocalKernel epsilon f0 Q.1 root n tail =
      scalar.toReal * actualInitialCumulantLocalPolynomial epsilon Q.1 root n tail := by
    have law := actualInitialCumulantLocalKernel_eq_polynomial positive f0 Q.1 root n tail
    simpa only [scalar, tensor, productDensity, ENNReal.toReal_mul,
      ENNReal.toReal_prod, ENNReal.toReal_inv, ENNReal.toReal_pow,
      mul_assoc, mul_left_comm, mul_comm] using law
  rw [read, enorm_mul, Real.enorm_eq_ofReal ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal scalarFinite, Real.enorm_eq_ofReal_abs]
  apply (mul_le_mul_right (polynomial_bound epsilon Q root tail) scalar).trans
  by_cases allowed : tail ∈ nonoverlapSet d n epsilon
  · rw [Set.indicator_of_mem allowed,
      nonoverlapIndicator_of_nonoverlap allowed, one_mul]
    rw [← Finset.sum_mul]
    exact le_of_eq (by dsimp only [scalar]; ac_rfl)
  · rw [Set.indicator_of_notMem allowed,
      nonoverlapIndicator_of_not_nonoverlap allowed, zero_mul, mul_zero, mul_zero]

private theorem row_bound {d s n : ℕ} {epsilon : ℝ} (positive : 0 < epsilon)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (Q : PaperLabelSubset s) (root : LabelConfiguration d Q.1) :
    ‖∫ tail : Configuration d n, actualInitialCumulantLocalKernel epsilon f0 Q.1 root n tail‖ₑ ≤
      (tensor f0 Q.1 root * (grandCanonicalPartitionFunction d epsilon f0)⁻¹ *
        boltzmannGradActivity d epsilon ^ n) *
      ∑ forest : Equation571InitialGainForest Q.1,
        ∫⁻ tail : Configuration d n in nonoverlapSet d n epsilon,
          coverage epsilon Q forest root tail * productDensity f0 tail := by
  apply (enorm_integral_le_lintegral_enorm _).trans
  apply (lintegral_mono (kernel_bound positive f0 finite Q root)).trans
  rw [lintegral_const_mul' _ _ (prefactor_finite positive f0 finite Q.1 root n),
    lintegral_indicator (measurableSet_nonoverlapSet d n epsilon)]
  rw [lintegral_finsetSum (μ := volume.restrict (nonoverlapSet d n epsilon))
    (f := fun (forest : Equation571InitialGainForest Q.1) (tail : Configuration d n) =>
      coverage epsilon Q forest root tail * productDensity f0 tail)
    Finset.univ (fun forest _ =>
      (coverage_measurable epsilon Q forest root).mul (measurable_productDensity f0.measurable_toFun))]

private theorem ae_cumulant_le_coverage {d s : ℕ} (hd : 2 ≤ d)
    {epsilon : ℝ} (positive : 0 < epsilon) (f0 : OneParticleProbabilityDensity d)
    (finite : ∀ point, f0 point ≠ ⊤) (Q : PaperLabelSubset s) :
    ∀ᵐ root : LabelConfiguration d Q.1 ∂volume,
      ENNReal.ofReal |(actualInitialCoherentCumulant hd positive f0 finite).coherent.value Q.1 root| ≤
        tensor f0 Q.1 root *
          ∑ forest : Equation571InitialGainForest Q.1, weightedCoverage epsilon f0 Q forest root := by
  filter_upwards [ae_actualInitialCumulant_eq_localSeries hd positive f0 finite Q.1]
    with root original
  rw [original.2.2, ← Real.enorm_eq_ofReal_abs]
  apply enorm_tsum_le_tsum_enorm.trans
  calc
    _ ≤ ∑' n : ℕ, inverseFactorial n *
        ((tensor f0 Q.1 root * (grandCanonicalPartitionFunction d epsilon f0)⁻¹ *
          boltzmannGradActivity d epsilon ^ n) *
          ∑ forest : Equation571InitialGainForest Q.1,
            ∫⁻ tail : Configuration d n in nonoverlapSet d n epsilon,
              coverage epsilon Q forest root tail * productDensity f0 tail) := by
      apply ENNReal.tsum_le_tsum
      intro n
      rw [enorm_mul, Real.enorm_eq_ofReal ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (by simp [inverseFactorial, Nat.factorial_ne_zero])]
      exact mul_le_mul_right (row_bound positive f0 finite Q root) _
    _ = ∑' n : ℕ, ∑ forest : Equation571InitialGainForest Q.1,
        tensor f0 Q.1 root * ((grandCanonicalPartitionFunction d epsilon f0)⁻¹ *
          (inverseFactorial n * (boltzmannGradActivity d epsilon ^ n *
            ∫⁻ tail : Configuration d n in nonoverlapSet d n epsilon,
              coverage epsilon Q forest root tail * productDensity f0 tail))) := by
      apply tsum_congr
      intro n
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro forest _
      ac_rfl
    _ = tensor f0 Q.1 root *
        ∑ forest : Equation571InitialGainForest Q.1, weightedCoverage epsilon f0 Q forest root := by
      rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro forest _
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      rfl

end ActualInitialGainBound

open ActualInitialGainBound

/-- The genuine normalized initial cumulant obeys the corrected forest
bound, with coefficient one and one gain for each actual isolated vertex.
The only quantitative input is the primitive spatial-density bound; the
same threshold works for every retained subset below the original `A 0`
cap, including the empty subset. -/
theorem exists_pos_ae_actualInitialCumulant_le_initialGainForestSum_fixedScales
    (d L : ℕ) (rho : ℝ≥0∞) (hd : 2 ≤ d) (rhoFinite : rho ≠ ⊤) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ parameters : Proposition325Parameters,
        parameters.DimensionCompatible d → parameters.L = L →
        parameters.epsilon ≤ epsilon0 →
        ∀ {s : ℕ} (Q : PaperLabelSubset s), Q.1.card ≤ parameters.A 0 →
        ∀ (f0 : OneParticleProbabilityDensity d)
          (finite : ∀ point, f0 point ≠ ⊤),
          AESpatialDensityBound (fun point => f0 point) rho →
          ∀ boundary : (forest : Equation571InitialGainForest Q.1) →
              forest.Edge → InitialLinkBoundaryConvention,
          ∀ᵐ root : LabelConfiguration d Q.1 ∂volume,
            |(actualInitialCoherentCumulant hd parameters.epsilon_positive f0 finite).coherent.value
                Q.1 root| ≤
              (∏ label : Equation571InitialVertex Q.1, (f0 (root label)).toReal) *
                ∑ forest : Equation571InitialGainForest Q.1,
                  initialGainForestWeight forest parameters.epsilon (boundary forest) root := by
  obtain ⟨epsilon0, epsilon0Positive, candidateBound⟩ :=
    exists_pos_grandCanonicalWeightedEquation580PaperCandidateSeries_le_rpow_of_aeSpatialDensityBound_fixedScales
      d L rho hd rhoFinite
  refine ⟨epsilon0, epsilon0Positive, ?_⟩
  intro parameters dimension sameL small s Q bounded f0 finite spatial boundary
  have candidate : ∀ H1 : PaperLabelSubset s, H1.1.card ≤ parameters.A 0 →
      ∀ z : PaperConfiguration d s,
        (grandCanonicalPartitionFunction d parameters.epsilon f0)⁻¹ *
            (∑' n : ℕ, inverseFactorial n * (boltzmannGradActivity d parameters.epsilon ^ n *
              equation580PaperCandidateIntegral (n := n) H1 z parameters.epsilon f0)) ≤
          ENNReal.ofReal (parameters.epsilon ^ (initialLinkUpsilon d * (H1.1.card : ℝ))) := by
    intro H1 retainedBound z
    exact candidateBound parameters dimension sameL small H1 retainedBound z f0 spatial
  filter_upwards [ae_cumulant_le_coverage hd parameters.epsilon_positive f0 finite Q]
    with root original
  have tensorNonnegative :
      0 ≤ ∏ label : Equation571InitialVertex Q.1, (f0 (root label)).toReal :=
    Finset.prod_nonneg (fun _ _ => ENNReal.toReal_nonneg)
  have forestNonnegative : ∀ forest : Equation571InitialGainForest Q.1,
      0 ≤ initialGainForestWeight forest parameters.epsilon (boundary forest) root :=
    fun forest => weight_nonnegative parameters.epsilon_positive forest (boundary forest) root
  have tensorRead :
      ENNReal.ofReal (∏ label : Equation571InitialVertex Q.1, (f0 (root label)).toReal) =
        tensor f0 Q.1 root := by
    rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
    apply Finset.prod_congr rfl
    intro label _
    exact ENNReal.ofReal_toReal (finite (root label))
  have bound :
      ENNReal.ofReal |(actualInitialCoherentCumulant hd parameters.epsilon_positive f0 finite).coherent.value
          Q.1 root| ≤
        tensor f0 Q.1 root * ∑ forest : Equation571InitialGainForest Q.1,
          ENNReal.ofReal (initialGainForestWeight forest parameters.epsilon (boundary forest) root) := by
    apply original.trans
    apply mul_le_mul_right
    apply Finset.sum_le_sum
    intro forest _
    exact weightedCoverage_le_weight parameters hd f0 Q bounded candidate forest root (boundary forest)
  apply (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg tensorNonnegative (Finset.sum_nonneg (fun forest _ => forestNonnegative forest)))).mp
  rw [ENNReal.ofReal_mul tensorNonnegative, tensorRead,
    ENNReal.ofReal_sum_of_nonneg (fun forest _ => forestNonnegative forest)]
  exact bound

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
