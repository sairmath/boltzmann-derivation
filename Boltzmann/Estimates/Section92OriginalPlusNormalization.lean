module

public import Boltzmann.Estimates.Section92NormalizedRegularQualification
public import Boltzmann.Molecule.Definition73Equation78PlusInput
public import Boltzmann.Molecule.Definition73FullRegularAssociatedIntegral

/-!
# Original whole PLUS contribution under actual 10.1 normalization

The collision measure, physical epsilon, clock width and complete bottom
density product remain the original ones. A fixed finite family of the true
forest replacements majorizes the original PLUS contribution. Replacement
weights use the relaxed distance threshold and the original far value;
they are deliberately not mislabeled as standard admissible link factors.
Every candidate is a same-incidence actual molecule, qualified by the
preceding module. No fixed-root null-set restriction or measurable choice
of a pointwise majorizing candidate is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92OriginalPlusNormalization

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.Section10
open Section92InitialLinkCandidateData
open scoped BigOperators ENNReal

noncomputable section

private theorem distance_relation_le_near
    {d : ℕ} {epsilon separation value : ℝ}
    (positive : 0 < epsilon) (small : epsilon ≤ 1)
    (relation : InitialLinkDistanceFactorRelation d epsilon separation value) :
    value ≤ initialLinkDistanceFactor .near d epsilon separation := by
  have farBound : initialLinkFarFactor d epsilon ≤ 1 :=
    Real.rpow_le_one positive.le small (initialLinkUpsilon_pos d).le
  rcases relation with near | far
  · rw [near.2]
    rcases near.1.lt_or_eq with strict | equal
    · rw [initialLinkDistanceFactor_of_lt .near strict]
    · rw [equal, initialLinkDistanceFactor_at_boundary_near]
  · rw [far.2]
    rcases far.1.lt_or_eq with strict | equal
    · rw [initialLinkDistanceFactor_of_gt .near strict]
    · rw [← equal, initialLinkDistanceFactor_at_boundary_near]
      exact farBound

/-- Boundary overlap in the actual admissible product is dominated by a
single fixed near-boundary product. No convention is chosen depending on z. -/
theorem admissible_value_le_near_product
    {d : ℕ} (M : LabeledMolecule) (labels : NormalizedLineLabeling M.data.incidence)
    {epsilon : ℝ} (positive : 0 < epsilon) (small : epsilon ≤ 1)
    (links : AdmissibleInitialLinkFactor (d := d) M.wellFormed labels epsilon)
    (z : Boltzmann.Configuration d M.data.incidence.lineCount) :
    links.value z ≤ initialLinkFactor M.wellFormed labels (fun _ => .near) epsilon z := by
  obtain ⟨contribution, relation, value⟩ := links.satisfies z
  rw [value]
  unfold initialLinkFactor
  apply Finset.prod_le_prod₀
  · intro link _
    exact ((relation link).pos positive).le
  · intro link _
    exact distance_relation_le_near positive small (relation link)

/-- Each true relaxed replacement has a positive complete original gain weight. -/
theorem replacement_factor_pos
    {d : ℕ} (M : LabeledMolecule) (lowest : M.data.layers.bounds.ellLo = 1)
    (gain : InitialGainSet M.data) (labels : NormalizedLineLabeling M.data.incidence)
    (boundary : Sym2 (Boltzmann.HardSphere.Equation571InitialVertex
      (initialLinkLabelSet M)) → InitialLinkBoundaryConvention)
    {epsilon : ℝ} (positive : 0 < epsilon)
    (candidate : Candidate M) (z : Boltzmann.Configuration d M.data.incidence.lineCount) :
    0 < InitialGainNormalization.factor M gain lowest labels boundary epsilon z candidate.1 := by
  unfold InitialGainNormalization.factor initialLinkReplacementFactor
  apply mul_pos (gain.factor_pos d positive)
  apply Finset.prod_pos
  intro edge _
  exact initialLinkRelaxedFactor_pos (boundary edge.1) positive

private theorem measurable_relaxed_factor
    (boundary : InitialLinkBoundaryConvention) (d : ℕ) (epsilon : ℝ) :
    Measurable (initialLinkRelaxedFactor boundary d epsilon) := by
  unfold initialLinkRelaxedFactor
  apply Measurable.ite measurableSet_Iio measurable_const
  apply Measurable.ite measurableSet_Ioi measurable_const
  cases boundary <;> exact measurable_const

/-- The actual replacement factor is measurable in the unchanged original
normalized physical configuration. -/
theorem measurable_replacement_factor
    {d : ℕ} (M : LabeledMolecule) (lowest : M.data.layers.bounds.ellLo = 1)
    (gain : InitialGainSet M.data) (labels : NormalizedLineLabeling M.data.incidence)
    (boundary : Sym2 (Boltzmann.HardSphere.Equation571InitialVertex
      (initialLinkLabelSet M)) → InitialLinkBoundaryConvention)
    (epsilon : ℝ) (candidate : Candidate M) :
    Measurable (fun z : Boltzmann.Configuration d M.data.incidence.lineCount =>
      InitialGainNormalization.factor M gain lowest labels boundary epsilon z candidate.1) := by
  unfold InitialGainNormalization.factor initialLinkReplacementFactor
  apply measurable_const.mul
  apply Finset.measurable_prod
  intro edge _
  exact (measurable_relaxed_factor (boundary edge.1) d epsilon).comp
    (continuous_particleLinePairDistance labels.toLineLabeling _).measurable

/-- The forest-and-component subfamily does not increase the original
finite replacement count, including the empty-support case. -/
theorem candidate_card_le_pow (M : LabeledMolecule) :
    Fintype.card (Candidate M) ≤
      (initialLinkLabelSet M).card ^ (2 * (initialLinkLabelSet M).card) := by
  have bound : Fintype.card (Candidate M) ≤
      Fintype.card (InitialLinkReplacement
        (Boltzmann.HardSphere.Equation571InitialVertex (initialLinkLabelSet M))) :=
    Fintype.card_le_of_injective (fun candidate : Candidate M => candidate.1)
      Subtype.val_injective
  apply bound.trans
  simpa only [Boltzmann.HardSphere.Equation571InitialVertex, Fintype.card_coe] using
    (InitialLinkReplacement.card_le_pow
      (V := Boltzmann.HardSphere.Equation571InitialVertex (initialLinkLabelSet M)))

/-- The fixed qualified family majorizes the original complete admissible
initial weight. All selected original gains occur exactly once. -/
theorem original_initial_weight_le_candidate_sum
    {d : ℕ} (M : LabeledMolecule) (lowest : M.data.layers.bounds.ellLo = 1)
    (forest : M.data.BottomInitialLinkGraphIsForest M.wellFormed)
    (gain : InitialGainSet M.data) (labels : NormalizedLineLabeling M.data.incidence)
    (boundary : Sym2 (Boltzmann.HardSphere.Equation571InitialVertex
      (initialLinkLabelSet M)) → InitialLinkBoundaryConvention)
    {epsilon : ℝ} (positive : 0 < epsilon) (small : epsilon ≤ 1)
    (supportSmall : InitialLinkSupportSmall d epsilon (initialLinkLabelSet M).card)
    (links : AdmissibleInitialLinkFactor (d := d) M.wellFormed labels epsilon)
    (z : Boltzmann.Configuration d M.data.incidence.lineCount) :
    gain.factor d epsilon * links.value z ≤
      ∑ candidate : Candidate M,
        InitialGainNormalization.factor M gain lowest labels boundary epsilon z candidate.1 := by
  have nearBound := mul_le_mul_of_nonneg_left
    (admissible_value_le_near_product M labels positive small links z)
    (gain.factor_pos d positive).le
  obtain ⟨candidate, majorant⟩ := exists_candidate_majorant M lowest forest gain labels
    (fun _ => .near) boundary positive small supportSmall z
  exact (nearBound.trans majorant).trans
    (Finset.single_le_sum (fun other _ =>
      (replacement_factor_pos M lowest gain labels boundary positive other z).le)
      (Finset.mem_univ candidate))

/-- Every original bottom density factor, at its physical PLUS phase. -/
def bottomDensityProduct
    {d : ℕ} (M : LabeledMolecule) (lowest : 1 ≤ M.data.layers.bounds.ellLo)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (bottom : Definition73BottomEndPhaseConfiguration d M.data.incidence) : ℝ :=
  ∏ endEdge : M.data.incidence.BottomEnd,
    |fA (definition73BottomEndStartTime lowest tau endEdge)
      ((bottom endEdge).1 +
        (definition73BottomEndStartTime lowest tau endEdge : ℝ) • (bottom endEdge).2,
        (bottom endEdge).2)|

private theorem bottomDensityProduct_nonneg
    {d : ℕ} (M : LabeledMolecule) (lowest : 1 ≤ M.data.layers.bounds.ellLo)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (bottom : Definition73BottomEndPhaseConfiguration d M.data.incidence) :
    0 ≤ bottomDensityProduct M lowest tau fA bottom :=
  Finset.prod_nonneg (fun _ _ => abs_nonneg _)

private theorem measurable_bottomDensityProduct
    {d : ℕ} (M : LabeledMolecule) (lowest : 1 ≤ M.data.layers.bounds.ellLo)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d) :
    Measurable (bottomDensityProduct M lowest tau fA) := by
  unfold bottomDensityProduct
  apply Finset.measurable_prod
  intro endEdge _
  apply Measurable.abs
  apply (fA.measurable_phase _).comp
  fun_prop

/-- Exact original real carrier and clock domain with the true relaxed
candidate factor; the original gain scalar is already included once. -/
def relaxedCandidatePlusInput
    {d : ℕ} (M : LabeledMolecule) (full : M.data.IsFull)
    (lowest : M.data.layers.bounds.ellLo = 1) (gain : InitialGainSet M.data)
    (labels : NormalizedLineLabeling M.data.incidence)
    (boundary : Sym2 (Boltzmann.HardSphere.Equation571InitialVertex
      (initialLinkLabelSet M)) → InitialLinkBoundaryConvention)
    (tau : PositiveLayerWidth) (epsilon : ℝ) (fA : ApproximateOneParticleDensity d)
    (candidate : Candidate M) (input : Definition73RealAssociatedVariables d M.data.incidence) : ℝ :=
  let bottom := definition73BottomEndPhaseRestriction
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full input).1
  if input.2 ∈ definition73RealAssociatedTimeDomain M.data.layers tau then
    InitialGainNormalization.factor M gain lowest labels boundary epsilon
      (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
        M.wellFormed.lineEndWellFormed labels d bottom) candidate.1 *
      bottomDensityProduct M (by omega) tau fA bottom
  else 0

/-- The replacement input is measurable before any actual cutting. -/
theorem measurable_relaxedCandidatePlusInput
    {d : ℕ} (M : LabeledMolecule) (full : M.data.IsFull)
    (lowest : M.data.layers.bounds.ellLo = 1) (gain : InitialGainSet M.data)
    (labels : NormalizedLineLabeling M.data.incidence)
    (boundary : Sym2 (Boltzmann.HardSphere.Equation571InitialVertex
      (initialLinkLabelSet M)) → InitialLinkBoundaryConvention)
    (tau : PositiveLayerWidth) (epsilon : ℝ) (fA : ApproximateOneParticleDensity d)
    (candidate : Candidate M) :
    Measurable (relaxedCandidatePlusInput M full lowest gain labels boundary tau epsilon fA candidate) := by
  have hbottom : Measurable (fun input : Definition73RealAssociatedVariables d M.data.incidence =>
      definition73BottomEndPhaseRestriction
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full input).1) :=
    (measurable_definition73BottomEndPhaseRestriction.comp measurable_fst).comp
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full).measurable
  unfold relaxedCandidatePlusInput
  apply Measurable.ite
    ((measurableSet_definition73RealAssociatedTimeDomain M.data.layers tau).preimage measurable_snd)
  · apply Measurable.mul
    · exact (measurable_replacement_factor M lowest gain labels boundary epsilon candidate).comp
        ((definition73BottomEndToNormalizedConfigurationMeasurableEquiv
          M.wellFormed.lineEndWellFormed labels d).measurable.comp hbottom)
    · exact (measurable_bottomDensityProduct M (by omega) tau fA).comp hbottom
  · exact measurable_const

/-- Pointwise original corrected NN whole-Q domination, with no loss of
domain, original bottom factors, original far value or the once-only gain. -/
theorem original_plus_gain_le_candidate_sum
    {d : ℕ} (M : LabeledMolecule) (full : M.data.IsFull)
    (lowest : M.data.layers.bounds.ellLo = 1)
    (forest : M.data.BottomInitialLinkGraphIsForest M.wellFormed)
    (gain : InitialGainSet M.data) (labels : NormalizedLineLabeling M.data.incidence)
    (boundary : Sym2 (Boltzmann.HardSphere.Equation571InitialVertex
      (initialLinkLabelSet M)) → InitialLinkBoundaryConvention)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (positive : 0 < epsilon) (small : epsilon ≤ 1)
    (supportSmall : InitialLinkSupportSmall d epsilon (initialLinkLabelSet M).card)
    (fA : ApproximateOneParticleDensity d)
    (links : AdmissibleInitialLinkFactor (d := d) M.wellFormed labels epsilon)
    (input : Definition73RealAssociatedVariables d M.data.incidence) :
    ENNReal.ofReal (gain.factor d epsilon) * ENNReal.ofReal
        (definition73RealTimeZeroExtension
          (definition73FullProofPlusMagnitudeInput full (by omega) labels tau fA links) input) ≤
      ∑ candidate : Candidate M,
        ENNReal.ofReal (relaxedCandidatePlusInput M full lowest gain labels boundary tau epsilon fA
          candidate input) := by
  rw [definition73RealTimeZeroExtension_equation78Plus_eq_bottomWeight]
  by_cases inside : input.2 ∈ definition73RealAssociatedTimeDomain M.data.layers tau
  · simp only [ite_eq_left inside, relaxedCandidatePlusInput]
    let bottom := definition73BottomEndPhaseRestriction
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full input).1
    let z := definition73BottomEndToNormalizedConfigurationMeasurableEquiv
      M.wellFormed.lineEndWellFormed labels d bottom
    have majorant := original_initial_weight_le_candidate_sum M lowest forest gain labels boundary
      positive small supportSmall links z
    have densityNonnegative := bottomDensityProduct_nonneg M (by omega) tau fA bottom
    have sumNonnegative (candidate : Candidate M) :
        0 ≤ InitialGainNormalization.factor M gain lowest labels boundary epsilon z candidate.1 *
          bottomDensityProduct M (by omega) tau fA bottom :=
      mul_nonneg (replacement_factor_pos M lowest gain labels boundary positive candidate z).le
        densityNonnegative
    have bound := mul_le_mul_of_nonneg_right majorant densityNonnegative
    rw [Finset.sum_mul] at bound
    change ENNReal.ofReal (gain.factor d epsilon) *
      ENNReal.ofReal (links.value z * bottomDensityProduct M (by omega) tau fA bottom) ≤ _
    rw [← ENNReal.ofReal_mul (gain.factor_pos d positive).le, ← mul_assoc]
    calc
      _ ≤ ENNReal.ofReal (∑ candidate : Candidate M,
        InitialGainNormalization.factor M gain lowest labels boundary epsilon z candidate.1 *
          bottomDensityProduct M (by omega) tau fA bottom) := ENNReal.ofReal_le_ofReal bound
      _ = _ := ENNReal.ofReal_sum_of_nonneg (fun candidate _ => sumNonnegative candidate)
  · simp only [ite_eq_right inside, ENNReal.ofReal_zero, mul_zero, relaxedCandidatePlusInput]
    exact bot_le

/-- Finite normalization under the SAME original full associated collision
measure and epsilon prefactor. This transfers the complete actual PLUS
input to the actual qualified family; it is not yet an integral rate. -/
theorem original_plus_gain_lintegral_le_candidate_sum
    {d : ℕ} (M : LabeledMolecule) (full : M.data.IsFull)
    (lowest : M.data.layers.bounds.ellLo = 1)
    (forest : M.data.BottomInitialLinkGraphIsForest M.wellFormed)
    (gain : InitialGainSet M.data) (labels : NormalizedLineLabeling M.data.incidence)
    (boundary : Sym2 (Boltzmann.HardSphere.Equation571InitialVertex
      (initialLinkLabelSet M)) → InitialLinkBoundaryConvention)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (schedule : M.data.incidence.Definition73AtomLinearization)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (positive : 0 < epsilon) (small : epsilon ≤ 1)
    (supportSmall : InitialLinkSupportSmall d epsilon (initialLinkLabelSet M).card)
    (fA : ApproximateOneParticleDensity d)
    (links : AdmissibleInitialLinkFactor (d := d) M.wellFormed labels epsilon) :
    schedule.definition73FullRegularAssociatedLIntegral full M.wellFormed.linePathWellFormed
      presentations epsilon
      (fun input => ENNReal.ofReal (gain.factor d epsilon) * ENNReal.ofReal
        (definition73RealTimeZeroExtension
          (definition73FullProofPlusMagnitudeInput full (by omega) labels tau fA links) input)) ≤
      ∑ candidate : Candidate M,
        schedule.definition73FullRegularAssociatedLIntegral full M.wellFormed.linePathWellFormed
          presentations epsilon
          (fun input => ENNReal.ofReal
            (relaxedCandidatePlusInput M full lowest gain labels boundary tau epsilon fA candidate input)) := by
  unfold RawIncidence.Definition73AtomLinearization.definition73FullRegularAssociatedLIntegral
  rw [← Finset.mul_sum]
  apply mul_le_mul_right
  calc
    _ ≤ ∫⁻ input, ∑ candidate : Candidate M, ENNReal.ofReal
      (relaxedCandidatePlusInput M full lowest gain labels boundary tau epsilon fA candidate input)
        ∂schedule.definition73FullRegularAssociatedMeasure full M.wellFormed.linePathWellFormed
          presentations epsilon :=
      lintegral_mono (original_plus_gain_le_candidate_sum M full lowest forest gain labels boundary
        tau positive small supportSmall fA links)
    _ = _ := lintegral_finsetSum _ (fun candidate _ =>
      (measurable_relaxedCandidatePlusInput M full lowest gain labels boundary tau epsilon fA
        candidate).ennreal_ofReal)

end

end Boltzmann.Estimates.Section92OriginalPlusNormalization
