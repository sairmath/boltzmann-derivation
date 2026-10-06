module

public import Boltzmann.Estimates.Section6ActualFirstLayerTruncationMajorant
public import Boltzmann.Statistical.GrandCanonicalFixedCardinality
public import Boltzmann.Statistical.ConfigurationAppendMeasure

/-!
# Original spectator normalization on the same first-layer physical source

The source cylinder keeps the original retained configuration and initial
sector density. Whole nonoverlap implies TAIL nonoverlap, which remains
inside the spectator integral. Product-density append and the original
measure-preserving append chart give the genuine product-volume bound.
The existing fixed-cardinality partition-function cancellation then
removes Z inverse from the complete binomially weighted ambient series.

No rate, selected-flow support, or new source-law premise is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6ActualFirstLayerAmbientTail
open Classical MeasureTheory MeasureTheory.Measure Boltzmann.Molecule Boltzmann.Statistical Boltzmann.HardSphere
open scoped NNReal ENNReal BigOperators
noncomputable section

private def retainedHead {d q N : ℕ} (whole : Configuration d (q + N)) :
    Configuration d q := fun particle => whole (Fin.castAdd N particle)

private theorem retainedHead_append {d q N : ℕ}
    (current : Configuration d q) (tail : Configuration d N) :
    retainedHead (appendConfiguration current tail) = current := by
  funext particle
  exact appendConfiguration_castAdd current tail particle

private theorem retainedHead_quasiMeasurePreserving (d q N : ℕ) :
    QuasiMeasurePreserving (retainedHead (d := d) (q := q) (N := N)) volume volume := by
  let chart := configurationAppendMeasurableEquiv d q N
  have head : retainedHead (d := d) (q := q) (N := N) =
      fun whole => (chart.symm whole).1 := by
    funext whole
    obtain ⟨⟨current, tail⟩, rfl⟩ := chart.surjective whole
    rw [chart.symm_apply_apply, configurationAppendMeasurableEquiv_apply,
      retainedHead_append]
  rw [head]
  exact quasiMeasurePreserving_fst.comp
    ((measurePreserving_configurationAppendMeasurableEquiv d q N).symm chart).quasiMeasurePreserving

private theorem wholeNonoverlap_tail {d q N : ℕ} {epsilon : ℝ}
    (current : Configuration d q) (tail : Configuration d N)
    (whole : Nonoverlap epsilon (appendConfiguration current tail)) :
    Nonoverlap epsilon tail := by
  intro first second distinct
  have distinctWhole : Fin.natAdd q first ≠ Fin.natAdd q second := by
    intro same
    apply distinct
    apply Fin.ext
    exact Nat.add_left_cancel (congrArg Fin.val same)
  simpa only [appendConfiguration_natAdd] using
    whole (Fin.natAdd q first) (Fin.natAdd q second) distinctWhole

private theorem productDensity_append {d q N : ℕ}
    (f0 : PhasePoint d → ℝ≥0∞) (current : Configuration d q) (tail : Configuration d N) :
    productDensity f0 (appendConfiguration current tail) =
      productDensity f0 current * productDensity f0 tail := by
  unfold productDensity
  rw [Fin.prod_univ_add]
  simp only [appendConfiguration_castAdd, appendConfiguration_natAdd]

/-- The original whole-sector source mass retains the spectator hard-sphere
domain. Dropping its cross-block constraints gives the genuine product bound. -/
private theorem initialSector_cylinder_mass_le
    {d q N : ℕ} (epsilon : ℝ) (f0 : OneParticleProbabilityDensity d)
    (event : Set (Configuration d q)) (eventMeasurable : NullMeasurableSet event volume) :
    (∫⁻ whole : Configuration d (q + N) in retainedHead ⁻¹' event,
      initialSectorDensity epsilon f0 whole) ≤
      (grandCanonicalPartitionFunction d epsilon f0)⁻¹ *
        boltzmannGradActivity d epsilon ^ q *
        (∫⁻ current : Configuration d q in event, productDensity f0 current) *
        (boltzmannGradActivity d epsilon ^ N *
          ∫⁻ tail : Configuration d N in nonoverlapSet d N epsilon, productDensity f0 tail) := by
  let chart := configurationAppendMeasurableEquiv d q N
  let coefficient := (grandCanonicalPartitionFunction d epsilon f0)⁻¹ *
    boltzmannGradActivity d epsilon ^ (q + N)
  have cylinderMeasurable : NullMeasurableSet (retainedHead ⁻¹' event) volume :=
    eventMeasurable.preimage (retainedHead_quasiMeasurePreserving d q N)
  have headMeasurable := (measurable_productDensity (N := q) f0.measurable_toFun).aemeasurable.indicator₀
    eventMeasurable
  have tailMeasurable := (measurable_productDensity (N := N) f0.measurable_toFun).indicator
    (measurableSet_nonoverlapSet d N epsilon)
  have jointMeasurable : AEMeasurable
      (fun pair : Configuration d q × Configuration d N =>
        event.indicator (productDensity f0) pair.1 *
          (nonoverlapSet d N epsilon).indicator (productDensity f0) pair.2)
      ((volume : Measure (Configuration d q)).prod
        (volume : Measure (Configuration d N))) :=
    (headMeasurable.comp_quasiMeasurePreserving quasiMeasurePreserving_fst).mul
      (tailMeasurable.aemeasurable.comp_quasiMeasurePreserving quasiMeasurePreserving_snd)
  rw [← lintegral_indicator₀ cylinderMeasurable,
    ← (measurePreserving_configurationAppendMeasurableEquiv d q N).lintegral_comp_emb
      chart.measurableEmbedding]
  calc
    _ ≤ ∫⁻ pair : Configuration d q × Configuration d N,
        coefficient * (event.indicator (productDensity f0) pair.1 *
          (nonoverlapSet d N epsilon).indicator (productDensity f0) pair.2)
            ∂((volume : Measure (Configuration d q)).prod
              (volume : Measure (Configuration d N))) := by
      apply lintegral_mono
      intro pair
      dsimp only
      rw [configurationAppendMeasurableEquiv_apply]
      have cylinder : appendConfiguration pair.1 pair.2 ∈ retainedHead ⁻¹' event ↔
          pair.1 ∈ event := by
        change retainedHead (appendConfiguration pair.1 pair.2) ∈ event ↔ pair.1 ∈ event
        rw [retainedHead_append]
      by_cases member : pair.1 ∈ event
      · rw [Set.indicator_of_mem (cylinder.mpr member), Set.indicator_of_mem member]
        by_cases nonoverlap : Nonoverlap epsilon (appendConfiguration pair.1 pair.2)
        · have tailMember : pair.2 ∈ nonoverlapSet d N epsilon :=
            wholeNonoverlap_tail pair.1 pair.2 nonoverlap
          rw [Set.indicator_of_mem tailMember, initialSectorDensity_eq,
            nonoverlapIndicator_of_nonoverlap nonoverlap, mul_one, productDensity_append]
        · rw [initialSectorDensity_eq, nonoverlapIndicator_of_not_nonoverlap nonoverlap, mul_zero]
          exact bot_le
      · rw [Set.indicator_of_notMem (fun absent => member (cylinder.mp absent)),
          Set.indicator_of_notMem member, zero_mul, mul_zero]
    _ = coefficient *
        ((∫⁻ current : Configuration d q in event, productDensity f0 current) *
          ∫⁻ tail : Configuration d N in nonoverlapSet d N epsilon, productDensity f0 tail) := by
      rw [lintegral_const_mul'' coefficient jointMeasurable,
        lintegral_prod_mul headMeasurable tailMeasurable.aemeasurable,
        lintegral_indicator₀ eventMeasurable,
        lintegral_indicator (measurableSet_nonoverlapSet d N epsilon)]
    _ = _ := by
      dsimp only [coefficient]
      rw [pow_add]
      ac_rfl

/-- At the actual retained count q=s+m, the original binomially weighted
spectator series is bounded by the SAME first-layer physical source under
the original product datum. The genuine spectator nonoverlap sectors cancel
Z inverse internally, leaving exactly the original 1/m! coefficient. -/
theorem firstLayer_physicalSource_ambientTail_le_productMass
    {d s m : ℕ} {epsilon : ℝ} (hd : 2 ≤ d) (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (f0 : OneParticleProbabilityDensity d)
    (M : LabeledMolecule) (singleLayer : Definition57IsSingleLayerAt 1 M)
    (_count : M.data.incidence.lineCount = s + m)
    (labels : NormalizedLineLabeling M.data.incidence) :
    let q := M.data.incidence.lineCount
    let event : Set (Configuration d q) := definition73PhysicalLabeledReductionTimeSet M.data epsilon tau labels
      (definition73RealAssociatedTimeDomain M.data.layers tau)
    (∑' N : ℕ, inverseFactorial (m + N) * ((m + N).choose m : ℝ≥0∞) *
      (ENNReal.ofReal epsilon) ^ (s * (d - 1)) *
        ∫⁻ whole : Configuration d (q + N) in
            {whole | (fun particle => whole (Fin.castAdd N particle)) ∈ event},
          initialSectorDensity epsilon f0 whole) ≤
      inverseFactorial m * (ENNReal.ofReal epsilon) ^ (s * (d - 1)) *
        boltzmannGradActivity d epsilon ^ q *
          ∫⁻ current : Configuration d q in event, productDensity f0 current := by
  dsimp only
  let q := M.data.incidence.lineCount
  let event : Set (Configuration d q) := definition73PhysicalLabeledReductionTimeSet M.data epsilon tau labels
    (definition73RealAssociatedTimeDomain M.data.layers tau)
  let retainedMass := ∫⁻ current : Configuration d q in event, productDensity f0 current
  let retainedCoefficient := (ENNReal.ofReal epsilon) ^ (s * (d - 1)) *
    boltzmannGradActivity d epsilon ^ q * retainedMass
  have eventMeasurable : NullMeasurableSet event volume :=
    M.wellFormed.nullMeasurableSet_definition73PhysicalLabeledReductionTimeSet hd
      singleLayer.1.symm.le labels M.wellFormed.definition73AtomBranchPresentationFamily tau positive
      (definition73RealAssociatedTimeDomain M.data.layers tau) (Set.Subset.refl _)
      M.wellFormed.parentAcyclic.definition73AtomLinearization
      (measurableSet_definition73RealAssociatedTimeDomain M.data.layers tau)
  calc
    _ ≤ ∑' N : ℕ, retainedCoefficient *
        ((grandCanonicalPartitionFunction d epsilon f0)⁻¹ *
          (inverseFactorial (m + N) * ((m + N).choose m : ℝ≥0∞) *
            (boltzmannGradActivity d epsilon ^ N *
              ∫⁻ tail : Configuration d N in nonoverlapSet d N epsilon, productDensity f0 tail))) := by
      apply ENNReal.tsum_le_tsum
      intro N
      have bound := initialSector_cylinder_mass_le (N := N) epsilon f0 event eventMeasurable
      have weighted := mul_le_mul_right bound
        (inverseFactorial (m + N) * ((m + N).choose m : ℝ≥0∞) *
          (ENNReal.ofReal epsilon) ^ (s * (d - 1)))
      exact weighted.trans_eq (by dsimp only [retainedCoefficient, retainedMass]; ac_rfl)
    _ = retainedCoefficient * inverseFactorial m := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
        fixedCard_partitionFunction_cancellation positive f0 m]
    _ = _ := by
      dsimp only [retainedCoefficient, retainedMass]
      ac_rfl

/-- The ambient spectator series is consumed by the SAME approved-PLUS
first-layer weight of this original exact-root representative. Its remaining
coefficient is the literal 1/m! and original nonroot associated epsilon
factor. Fullness, empty links and roots [s] are the actual molecule inputs;
no associated-integral value or physical source identity is a premise. -/
theorem firstLayer_physicalSource_ambientTail_le_associatedPLUSWeight
    {d : ℕ} (parameters : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ layer, 1 ≤ layer → layer ≤ parameters.L → 2 ≤ parameters.Lambda layer)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (M : LabeledMolecule) (s m : ℕ)
    (roots : M.labels.rootLabelSet M.data.layers = paperParticleLabelSet s)
    (full : M.data.IsFull) (singleLayer : Definition57IsSingleLayerAt 1 M)
    (noLinks : M.data.incidence.linkCount = 0)
    (count : M.data.incidence.lineCount = s + m)
    (labels : NormalizedLineLabeling M.data.incidence)
    (links : AdmissibleInitialLinkFactor (d := d) M.wellFormed labels parameters.epsilon)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (schedule : M.data.incidence.Definition73AtomLinearization) :
    let q := M.data.incidence.lineCount
    let event := definition73PhysicalLabeledReductionTimeSet M.data parameters.epsilon
      parameters.tau labels (definition73RealAssociatedTimeDomain M.data.layers parameters.tau)
    (∑' N : ℕ, inverseFactorial (m + N) * ((m + N).choose m : ℝ≥0∞) *
      (ENNReal.ofReal parameters.epsilon) ^ (s * (d - 1)) *
        ∫⁻ whole : Configuration d (q + N) in
            {whole | (fun particle => whole (Fin.castAdd N particle)) ∈ event},
          initialSectorDensity parameters.epsilon f0 whole) ≤
      inverseFactorial m *
        ENNReal.ofReal (associatedIntegralEpsilonFactor d M.data parameters.epsilon) *
          ∫⁻ current : Configuration d q in event, productDensity f0 current := by
  dsimp only
  let mass := ∫⁻ current : Configuration d M.data.incidence.lineCount in
    definition73PhysicalLabeledReductionTimeSet M.data parameters.epsilon parameters.tau labels
      (definition73RealAssociatedTimeDomain M.data.layers parameters.tau),
    productDensity f0 current
  have same : (ENNReal.ofReal parameters.epsilon) ^ (s * (d - 1)) *
      boltzmannGradActivity d parameters.epsilon ^ M.data.incidence.lineCount * mass =
      ENNReal.ofReal (associatedIntegralEpsilonFactor d M.data parameters.epsilon) * mass := by
    have identity := Section6ActualFirstLayerTruncationMajorant.firstLayer_rootWeighted_fullRegularAssociatedLIntegral_eq_physicalSource
        parameters hd two f0 finite M s roots full singleLayer.1 singleLayer.2 noLinks
        labels links presentations schedule
    rw [Section6ActualFirstLayerTruncationIntegralSource.firstLayer_fullRegularAssociatedLIntegral_eq_initialProduct
      parameters hd two f0 finite
        M.wellFormed full singleLayer.1 singleLayer.2 noLinks labels links presentations schedule]
      at identity
    simpa only [ENNReal.ofReal_pow parameters.epsilon_positive.le, mul_assoc] using identity
  calc
    _ ≤ inverseFactorial m * (ENNReal.ofReal parameters.epsilon) ^ (s * (d - 1)) *
        boltzmannGradActivity d parameters.epsilon ^ M.data.incidence.lineCount * mass :=
      firstLayer_physicalSource_ambientTail_le_productMass hd parameters.epsilon_positive
        parameters.tau f0 M singleLayer count labels
    _ = inverseFactorial m *
        ((ENNReal.ofReal parameters.epsilon) ^ (s * (d - 1)) *
          boltzmannGradActivity d parameters.epsilon ^ M.data.incidence.lineCount * mass) := by ac_rfl
    _ = _ := by rw [same, mul_assoc]

end
end Boltzmann.Estimates.Section6ActualFirstLayerAmbientTail
