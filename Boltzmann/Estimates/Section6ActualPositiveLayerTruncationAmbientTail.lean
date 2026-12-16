module

public import Boltzmann.Estimates.Section6ActualPositiveLayerTruncationPhysicalCover
public import Boltzmann.HardSphere.Section4ActualPositiveCorrelation
public import Boltzmann.HardSphere.Section5ActualNextResidualIntegrable
public import Boltzmann.HardSphere.Section5ActualCausalOperatorSymmetry
public import Boltzmann.HardSphere.Proposition512Equation533Parameters
public import Boltzmann.HardSphere.Remark513Equation532PaperCoordinates
public import Boltzmann.Statistical.ConfigurationAppendTonelli
public import Boltzmann.Statistical.GrandCanonicalFixedCardinality

/-!
# The actual positive prior placement tail reaches the same current correlation

The original preceding sector keeps its real ordered dynamics and actual
initial law. Its proved nonnegativity, L1 and positive-correlation identity
read the original cylinder tail on the canonical physical top event.
Genuine AE permutation symmetry and the published root-fixed injection
cardinality then consume the original inverse factorials and root epsilon.

The resulting coefficient is exactly one, with the original nonroot
associated epsilon factor and the SAME preceding signed correlation.
Neither a marginal/source law, input L1, summability, coverage, nor a desired
rate is a hypothesis. All physical clocks, measures and root spectators
are retained. The bad-current cover and corrected whole-class readback
are separate actual predecessors.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6ActualPositiveLayerTruncationAmbientTail
open Classical MeasureTheory MeasureTheory.Measure Boltzmann.Molecule Boltzmann.Statistical
open Boltzmann.HardSphere Boltzmann.HardSphere.Section4ActualAE
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Boltzmann.Estimates.Section6ActualPositiveLayerTruncationPhysicalCover
open scoped NNReal ENNReal BigOperators
noncomputable section

private abbrev positiveTailPrior {d : ℕ} (parameters : Proposition325Parameters)
    (hd : 2 ≤ d) (f0 : OneParticleProbabilityDensity d)
    (i : PositiveCumulantLayerIndex parameters.L) :=
  actualTruncatedInitialSector hd parameters.epsilon_positive parameters.Lambda
    parameters.Gamma parameters.tau.1 i.1 f0

private theorem positiveTailCapPositive (parameters : Proposition325Parameters)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (i : PositiveCumulantLayerIndex parameters.L) :
    ∀ n, 1 ≤ n → n ≤ i.1 → 1 ≤ parameters.Lambda n := by
  intro n lower upper
  exact (by omega : 1 ≤ 2).trans (two n lower (upper.trans (Finset.mem_Icc.mp i.2).2))

private theorem positiveTailPrior_nonnegative {d : ℕ} (parameters : Proposition325Parameters)
    (hd : 2 ≤ d) (f0 : OneParticleProbabilityDensity d)
    (i : PositiveCumulantLayerIndex parameters.L) (N : ℕ) (point : Configuration d N) :
    0 ≤ positiveTailPrior parameters hd f0 i N point :=
  actualTruncatedIteration_nonneg hd parameters.epsilon_positive parameters.Lambda
    parameters.Gamma parameters.tau.1 i.1 _ (fun _ => ENNReal.toReal_nonneg) point

private theorem positiveTailPrior_integrable {d : ℕ} (parameters : Proposition325Parameters)
    (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (i : PositiveCumulantLayerIndex parameters.L) (N : ℕ) :
    Integrable (positiveTailPrior parameters hd f0 i N) :=
  (integrable_integral_actualTruncatedIteration hd parameters.epsilon_positive parameters.Lambda
    parameters.Gamma parameters.tau.1 i.1 (positiveTailCapPositive parameters two i) _
    (section4_integrable_initialSectorDensity_toReal parameters.epsilon_positive f0)).1

private def positiveTailHead {d q N : ℕ} (whole : Configuration d (q + N)) : Configuration d q :=
  fun particle => whole (Fin.castAdd N particle)

private theorem positiveTailHead_append {d q N : ℕ}
    (current : Configuration d q) (tail : Configuration d N) :
    positiveTailHead (appendConfiguration current tail) = current := by
  funext particle
  exact appendConfiguration_castAdd current tail particle

private theorem positiveTailHead_quasiMeasurePreserving (d q N : ℕ) :
    MeasureTheory.QuasiMeasurePreserving (positiveTailHead (d := d) (q := q) (N := N)) volume volume := by
  let chart := configurationAppendMeasurableEquiv d q N
  have read : positiveTailHead (d := d) (q := q) (N := N) = fun whole => (chart.symm whole).1 := by
    funext whole
    obtain ⟨⟨current, tail⟩, rfl⟩ := chart.surjective whole
    rw [chart.symm_apply_apply, configurationAppendMeasurableEquiv_apply, positiveTailHead_append]
  rw [read]
  exact quasiMeasurePreserving_fst.comp
    ((measurePreserving_configurationAppendMeasurableEquiv d q N).symm chart).quasiMeasurePreserving

private def positiveTailMass {d : ℕ} (parameters : Proposition325Parameters)
    (hd : 2 ≤ d) (f0 : OneParticleProbabilityDensity d)
    (i : PositiveCumulantLayerIndex parameters.L) (q N : ℕ) (current : Configuration d q) : ℝ≥0∞ :=
  ∫⁻ tail : Configuration d N,
    ENNReal.ofReal |positiveTailPrior parameters hd f0 i (q + N) (appendConfiguration current tail)|

private theorem positiveTailMass_aemeasurable {d : ℕ} (parameters : Proposition325Parameters)
    (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (i : PositiveCumulantLayerIndex parameters.L) (q N : ℕ) :
    AEMeasurable (positiveTailMass parameters hd f0 i q N) volume := by
  let chart := configurationAppendMeasurableEquiv d q N
  have pulled : AEMeasurable (fun pair : Configuration d q × Configuration d N =>
      ENNReal.ofReal |positiveTailPrior parameters hd f0 i (q + N) (chart pair)|)
      ((volume : Measure (Configuration d q)).prod volume) :=
    (positiveTailPrior_integrable parameters hd two f0 i (q + N)).abs.aestronglyMeasurable.aemeasurable.ennreal_ofReal.comp_quasiMeasurePreserving
        (measurePreserving_configurationAppendMeasurableEquiv d q N).quasiMeasurePreserving
  apply pulled.lintegral_prod_right'.congr
  filter_upwards [] with current
  apply lintegral_congr
  intro tail
  rw [configurationAppendMeasurableEquiv_apply]

private theorem positiveTail_cylinderMass_eq {d : ℕ} (parameters : Proposition325Parameters)
    (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (i : PositiveCumulantLayerIndex parameters.L)
    (q N : ℕ) (event : Set (Configuration d q)) (eventMeasurable : NullMeasurableSet event volume) :
    (∫⁻ whole : Configuration d (q + N) in positiveTailHead ⁻¹' event,
      ENNReal.ofReal |positiveTailPrior parameters hd f0 i (q + N) whole|) =
      ∫⁻ current : Configuration d q in event, positiveTailMass parameters hd f0 i q N current := by
  let chart := configurationAppendMeasurableEquiv d q N
  let weight := fun whole : Configuration d (q + N) =>
    ENNReal.ofReal |positiveTailPrior parameters hd f0 i (q + N) whole|
  have cylinderMeasurable : NullMeasurableSet (positiveTailHead ⁻¹' event) volume :=
    eventMeasurable.preimage (positiveTailHead_quasiMeasurePreserving d q N)
  have weightMeasurable : AEMeasurable weight volume :=
    (positiveTailPrior_integrable parameters hd two f0 i (q + N)).abs.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have pulled : AEMeasurable (fun pair : Configuration d q × Configuration d N =>
      ((positiveTailHead ⁻¹' event).indicator weight) (chart pair))
      ((volume : Measure (Configuration d q)).prod volume) :=
    (weightMeasurable.indicator₀ cylinderMeasurable).comp_quasiMeasurePreserving
      (measurePreserving_configurationAppendMeasurableEquiv d q N).quasiMeasurePreserving
  rw [← lintegral_indicator₀ cylinderMeasurable,
    ← (measurePreserving_configurationAppendMeasurableEquiv d q N).lintegral_comp_emb chart.measurableEmbedding]
  rw [lintegral_prod _ pulled, ← lintegral_indicator₀ eventMeasurable]
  apply lintegral_congr
  intro current
  by_cases member : current ∈ event
  · rw [Set.indicator_of_mem member]
    apply lintegral_congr
    intro tail
    have cylinder : chart (current, tail) ∈ positiveTailHead ⁻¹' event := by
      change positiveTailHead (chart (current, tail)) ∈ event
      rw [configurationAppendMeasurableEquiv_apply, positiveTailHead_append]
      exact member
    rw [Set.indicator_of_mem cylinder, configurationAppendMeasurableEquiv_apply]
  · rw [Set.indicator_of_notMem member]
    calc
      _ = ∫⁻ _tail : Configuration d N, (0 : ℝ≥0∞) := by
        apply lintegral_congr
        intro tail
        apply Set.indicator_of_notMem
        change ¬ positiveTailHead (chart (current, tail)) ∈ event
        rw [configurationAppendMeasurableEquiv_apply, positiveTailHead_append]
        exact member
      _ = 0 := lintegral_zero

private theorem positiveTail_inverseFactorial_ne_top (N : ℕ) : inverseFactorial N ≠ ⊤ := by
  simp [inverseFactorial, Nat.factorial_ne_zero]

/-- The SAME arbitrary positive prior reads its original cylinder tail
as the same current correlation mass, with precisely 1/m! and the original
nonroot epsilon factor. All series, positivity and L1 are produced internally. -/
theorem positiveLayer_physicalSource_ambientTail_eq_correlationMass
    {d s m : ℕ} (parameters : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (i : PositiveCumulantLayerIndex parameters.L)
    (M : Definition57OneLayerMolecule (i.1 + 1))
    (roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s)
    (_count : M.molecule.data.incidence.lineCount = s + m) :
    let q := M.molecule.data.incidence.lineCount
    let event := definition73PhysicalLabeledReductionTimeSet (d := d) M.molecule.data
      parameters.epsilon parameters.tau (remark513CanonicalPhysicalNormalizedLineLabeling M s roots)
      (definition73RealAssociatedTimeDomain M.molecule.data.layers parameters.tau)
    let prior := actualTruncatedInitialSector hd parameters.epsilon_positive parameters.Lambda
      parameters.Gamma parameters.tau.1 i.1 f0
    ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
        (∑' N : ℕ, inverseFactorial (m + N) * ((m + N).choose m : ℝ≥0∞) *
          ∫⁻ whole : Configuration d (q + N) in
            {whole | (fun particle => whole (Fin.castAdd N particle)) ∈ event},
            ENNReal.ofReal |prior (q + N) whole|) =
      inverseFactorial m * ENNReal.ofReal (associatedIntegralEpsilonFactor d M.molecule.data parameters.epsilon) *
        ENNReal.ofReal (∫ current : Configuration d q in event,
          |actualSignedCorrelation parameters.epsilon prior q current|) := by
  dsimp only
  let q := M.molecule.data.incidence.lineCount
  let event := definition73PhysicalLabeledReductionTimeSet (d := d) M.molecule.data
    parameters.epsilon parameters.tau (remark513CanonicalPhysicalNormalizedLineLabeling M s roots)
    (definition73RealAssociatedTimeDomain M.molecule.data.layers parameters.tau)
  let prior := positiveTailPrior parameters hd f0 i
  let correlation := actualSignedCorrelation parameters.epsilon prior q
  let tailMass := positiveTailMass parameters hd f0 i q
  let series := fun current : Configuration d q => ∑' N : ℕ, inverseFactorial N * tailMass N current
  let rootScale := ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1)))
  let currentScale := ENNReal.ofReal (parameters.epsilon ^ (q * (d - 1)))
  let inverseScale := ENNReal.ofReal (parameters.epsilon ^ (-(((d - 1) * q : ℕ) : ℤ)))
  have lowest : 1 ≤ M.molecule.data.layers.bounds.ellLo := by
    rw [M.isSingleLayerAt.1]
    omega
  have eventMeasurable : NullMeasurableSet event volume :=
    M.molecule.wellFormed.nullMeasurableSet_definition73PhysicalLabeledReductionTimeSet
      hd lowest (remark513CanonicalPhysicalNormalizedLineLabeling M s roots)
      M.molecule.wellFormed.definition73AtomBranchPresentationFamily parameters.tau
      parameters.epsilon_positive (definition73RealAssociatedTimeDomain M.molecule.data.layers parameters.tau)
      (fun _ inside => inside) M.molecule.wellFormed.parentAcyclic.definition73AtomLinearization
      (measurableSet_definition73RealAssociatedTimeDomain M.molecule.data.layers parameters.tau)
  have capPositive := positiveTailCapPositive parameters two i
  have correlationL1 : Integrable correlation := integrable_actualSignedCorrelation hd
    parameters.epsilon_positive parameters.Lambda parameters.Gamma parameters.tau.1 i.1
    capPositive f0 finite q
  have correlationNonnegative (current : Configuration d q) : 0 ≤ correlation current := by
    apply mul_nonneg (pow_nonneg parameters.epsilon_positive.le _)
    apply tsum_nonneg
    intro N
    exact mul_nonneg ENNReal.toReal_nonneg (integral_nonneg (fun tail =>
      positiveTailPrior_nonnegative parameters hd f0 i (q + N) (appendConfiguration current tail)))
  have sectorRead (N : ℕ) (whole : Configuration d N) :
      actualTruncatedPositiveSector hd parameters.epsilon_positive parameters.Lambda
        parameters.Gamma parameters.tau.1 i.1 f0 N whole = ENNReal.ofReal |prior N whole| := by
    rw [actualTruncatedPositiveSector_eq_ofReal hd parameters.epsilon_positive parameters.Lambda
      parameters.Gamma parameters.tau.1 i.1 f0 finite N]
    rw [abs_of_nonneg (positiveTailPrior_nonnegative parameters hd f0 i N whole)]
  have positiveRead : ∀ᵐ current : Configuration d q ∂volume,
      ENNReal.ofReal (correlation current) = currentScale * series current := by
    filter_upwards [ae_actualTruncatedPositiveCorrelation_eq_ofReal hd parameters.epsilon_positive
      parameters.Lambda parameters.Gamma parameters.tau.1 parameters.tau.2 i.1 capPositive f0 finite q]
      with current same
    rw [← same]
    unfold actualTruncatedPositiveCorrelation
    simp_rw [sectorRead]
    change correlationRescaling d parameters.epsilon q * series current = currentScale * series current
    congr 1
    simp only [correlationRescaling, currentScale, ENNReal.ofReal_pow parameters.epsilon_positive.le,
      Nat.mul_comm q (d - 1)]
  have massRead : ENNReal.ofReal (∫ current : Configuration d q in event, |correlation current|) =
      currentScale * ∫⁻ current : Configuration d q in event, series current := by
    rw [ofReal_integral_eq_lintegral_ofReal correlationL1.abs.integrableOn
      (Filter.Eventually.of_forall (fun _ => abs_nonneg _))]
    calc
      _ = ∫⁻ current : Configuration d q in event, currentScale * series current := by
        apply lintegral_congr_ae
        exact (ae_restrict_of_ae positiveRead).mono (fun current read => by
          change ENNReal.ofReal |correlation current| = currentScale * series current
          rw [abs_of_nonneg (correlationNonnegative current)]
          exact read)
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have scaleCancel : inverseScale * currentScale = 1 := by
    have realCancel : parameters.epsilon ^ (-(((d - 1) * q : ℕ) : ℤ)) *
        parameters.epsilon ^ (q * (d - 1)) = 1 := by
      rw [Nat.mul_comm q (d - 1), ← zpow_natCast, ← zpow_add₀ parameters.epsilon_positive.ne',
        neg_add_cancel, zpow_zero]
    change ENNReal.ofReal (parameters.epsilon ^ (-(((d - 1) * q : ℕ) : ℤ))) *
      ENNReal.ofReal (parameters.epsilon ^ (q * (d - 1))) = 1
    rw [← ENNReal.ofReal_mul (zpow_pos parameters.epsilon_positive _).le, realCancel]
    exact ENNReal.ofReal_one
  have tailIntegralRead : (∫⁻ current : Configuration d q in event, series current) =
      inverseScale * ENNReal.ofReal (∫ current : Configuration d q in event, |correlation current|) := by
    rw [massRead, ← mul_assoc, scaleCancel, one_mul]
  have rootRead : rootScale * inverseScale =
      ENNReal.ofReal (associatedIntegralEpsilonFactor d M.molecule.data parameters.epsilon) := by
    change ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
      ENNReal.ofReal (parameters.epsilon ^ (-(((d - 1) * q : ℕ) : ℤ))) = _
    rw [← ENNReal.ofReal_mul (pow_nonneg parameters.epsilon_positive.le _)]
    simpa only [RawIncidence.particleLineNumber_eq_lineCount] using congrArg ENNReal.ofReal
      (definition533_epsilon_prefactors_mul_eq_associatedIntegralEpsilonFactor
        (d := d) parameters.epsilon_positive M.molecule s roots)
  have cylinderSeriesRead :
      (∑' N : ℕ, inverseFactorial N *
        ∫⁻ whole : Configuration d (q + N) in positiveTailHead ⁻¹' event,
          ENNReal.ofReal |prior (q + N) whole|) = ∫⁻ current : Configuration d q in event, series current := by
    have cylinderRead (N : ℕ) :
        (∫⁻ whole : Configuration d (q + N) in positiveTailHead ⁻¹' event,
          ENNReal.ofReal |prior (q + N) whole|) =
          ∫⁻ current : Configuration d q in event, tailMass N current :=
      positiveTail_cylinderMass_eq parameters hd two f0 i q N event eventMeasurable
    simp_rw [cylinderRead]
    change (∑' N : ℕ, inverseFactorial N *
      ∫⁻ current : Configuration d q in event, tailMass N current) =
      ∫⁻ current : Configuration d q in event, ∑' N : ℕ, inverseFactorial N * tailMass N current
    rw [lintegral_tsum (fun N => (positiveTailMass_aemeasurable parameters hd two f0 i q N).restrict.const_mul
      (inverseFactorial N))]
    apply tsum_congr
    intro N
    exact (lintegral_const_mul' _ _ (positiveTail_inverseFactorial_ne_top N)).symm
  change rootScale * (∑' N : ℕ, inverseFactorial (m + N) * ((m + N).choose m : ℝ≥0∞) *
    ∫⁻ whole : Configuration d (q + N) in positiveTailHead ⁻¹' event,
      ENNReal.ofReal |prior (q + N) whole|) = _
  simp_rw [inverseFactorial_mul_choose (Nat.le_add_right m _), Nat.add_sub_cancel_left, mul_assoc]
  rw [ENNReal.tsum_mul_left, cylinderSeriesRead, tailIntegralRead]
  calc
    _ = inverseFactorial m * (rootScale * inverseScale) *
        ENNReal.ofReal (∫ current : Configuration d q in event, |correlation current|) := by ac_rfl
    _ = _ := by
      simp only [rootRead, mul_assoc]
      rfl

/- Actual positive prior-sector placement readback. -/

private theorem actualPriorSector_symmetric
    {d N : ℕ} (parameters : Proposition325Parameters) (hd : 2 ≤ d)
    (f0 : OneParticleProbabilityDensity d) (i : ℕ)
    (permutation : Equiv.Perm (Fin N)) :
    (fun initial => actualTruncatedInitialSector hd parameters.epsilon_positive
      parameters.Lambda parameters.Gamma parameters.tau.1 i f0 N
        (relabelConfiguration permutation initial)) =ᵐ[volume]
      actualTruncatedInitialSector hd parameters.epsilon_positive
        parameters.Lambda parameters.Gamma parameters.tau.1 i f0 N := by
  apply ae_actualTruncatedIteration_symmetric hd parameters.epsilon_positive
    parameters.Lambda parameters.Gamma parameters.tau.1 i
    (fun initial => (initialSectorDensity parameters.epsilon f0 initial).toReal)
  intro other
  exact Filter.Eventually.of_forall (fun initial => congrArg ENNReal.toReal
    (permutationInvariant_initialSectorDensity parameters.epsilon f0 other initial))

private def actualPriorPrefixMass
    {d q : ℕ} (parameters : Proposition325Parameters) (hd : 2 ≤ d)
    (f0 : OneParticleProbabilityDensity d) (i N : ℕ)
    (event : Set (Configuration d q)) : ℝ≥0∞ :=
  if support : q ≤ N then
    ∫⁻ initial : Configuration d N in
      {initial | (fun particle => initial (Fin.castLE support particle)) ∈ event},
      ENNReal.ofReal |actualTruncatedInitialSector hd parameters.epsilon_positive
        parameters.Lambda parameters.Gamma parameters.tau.1 i f0 N initial|
  else 0

private theorem actualPriorPlacement_mass_eq_prefixMass
    {d N : ℕ} (parameters : Proposition325Parameters) (hd : 2 ≤ d)
    (f0 : OneParticleProbabilityDensity d) (i : ℕ)
    (M : LabeledMolecule) (labels : NormalizedLineLabeling M.data.incidence)
    (event : Set (Configuration d M.data.incidence.lineCount))
    (placement : RootFixedPlacement N M) :
    (∫⁻ initial : Configuration d N in
      {initial | (fun particle => initial (placement.1 (labels.symm particle))) ∈ event},
      ENNReal.ofReal |actualTruncatedInitialSector hd parameters.epsilon_positive
        parameters.Lambda parameters.Gamma parameters.tau.1 i f0 N initial|) =
      actualPriorPrefixMass parameters hd f0 i N event := by
  have support : M.data.incidence.lineCount ≤ N := by
    simpa only [Identity.card, Fintype.card_fin] using
      Fintype.card_le_of_injective placement.1 placement.1.injective
  let prefixEmbedding : Fin M.data.incidence.lineCount ↪ Fin N :=
    ⟨Fin.castLE support, Fin.castLE_injective support⟩
  let selected : Fin M.data.incidence.lineCount ↪ Fin N :=
    labels.symm.toEmbedding.trans placement.1
  obtain ⟨permutation, agrees⟩ := Equiv.Perm.exists_extending_pair
    prefixEmbedding selected prefixEmbedding.injective selected.injective
  let chart := configurationRelabelMeasurableEquiv (d := d) permutation
  have preserved : MeasurePreserving chart volume volume :=
    (measurePreserving_relabelConfiguration (d := d) permutation).congr chart.measurable
      (Filter.Eventually.of_forall (fun initial =>
        (configurationRelabelMeasurableEquiv_apply permutation initial).symm))
  let prefixEvent : Set (Configuration d N) :=
    {initial | (fun particle => initial (prefixEmbedding particle)) ∈ event}
  have preimage : chart ⁻¹' prefixEvent =
      {initial | (fun particle => initial (placement.1 (labels.symm particle))) ∈ event} := by
    ext initial
    change (fun particle => chart initial (prefixEmbedding particle)) ∈ event ↔ _
    have same : (fun particle => chart initial (prefixEmbedding particle)) =
        fun particle => initial (placement.1 (labels.symm particle)) := by
      funext particle
      rw [configurationRelabelMeasurableEquiv_apply, relabelConfiguration_apply, agrees]
      rfl
    rw [same]
    rfl
  let density := fun initial : Configuration d N =>
    ENNReal.ofReal |actualTruncatedInitialSector hd parameters.epsilon_positive
      parameters.Lambda parameters.Gamma parameters.tau.1 i f0 N initial|
  have densityAE : (fun initial => density (chart initial)) =ᵐ[volume] density := by
    filter_upwards [actualPriorSector_symmetric parameters hd f0 i permutation] with initial same
    change ENNReal.ofReal |actualTruncatedInitialSector hd parameters.epsilon_positive
      parameters.Lambda parameters.Gamma parameters.tau.1 i f0 N (chart initial)| = _
    rw [configurationRelabelMeasurableEquiv_apply, same]
  rw [actualPriorPrefixMass, dite_eq_left support, ← preimage]
  change (∫⁻ initial in chart ⁻¹' prefixEvent, density initial) =
    ∫⁻ initial in prefixEvent, density initial
  calc
    _ = ∫⁻ initial in chart ⁻¹' prefixEvent, density (chart initial) :=
      lintegral_congr_ae (densityAE.symm.restrict)
    _ = _ := preserved.setLIntegral_comp_preimage_emb chart.measurableEmbedding _ prefixEvent

private theorem actualPriorPlacement_sum_eq_card_prefixMass
    {d s n : ℕ} (parameters : Proposition325Parameters) (hd : 2 ≤ d)
    (f0 : OneParticleProbabilityDensity d) (i : ℕ)
    (M : LabeledMolecule)
    (roots : M.labels.rootLabelSet M.data.layers = Finset.Icc 1 s)
    (labels : NormalizedLineLabeling M.data.incidence)
    (event : Set (Configuration d M.data.incidence.lineCount)) :
    (∑' placement : RootFixedPlacement (s + n) M,
      ∫⁻ initial : Configuration d (s + n) in
        {initial | (fun particle => initial (placement.1 (labels.symm particle))) ∈ event},
        ENNReal.ofReal |actualTruncatedInitialSector hd parameters.epsilon_positive
          parameters.Lambda parameters.Gamma parameters.tau.1 i f0 (s + n) initial|) =
      (M.data.layers.nonrootLineNumber.factorial : ℝ≥0∞) *
        (n.choose M.data.layers.nonrootLineNumber : ℝ≥0∞) *
        actualPriorPrefixMass parameters hd f0 i (s + n) event := by
  letI := Fintype.ofFinite (RootFixedPlacement (s + n) M)
  simp_rw [actualPriorPlacement_mass_eq_prefixMass]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, rootFixedPlacement_card _ roots,
    Nat.cast_mul, mul_assoc]

private theorem actualPriorPrefixMass_add
    {d q : ℕ} (parameters : Proposition325Parameters) (hd : 2 ≤ d)
    (f0 : OneParticleProbabilityDensity d) (i N : ℕ)
    (event : Set (Configuration d q)) :
    actualPriorPrefixMass parameters hd f0 i (q + N) event =
      ∫⁻ initial : Configuration d (q + N) in
        {initial | (fun particle => initial (Fin.castAdd N particle)) ∈ event},
        ENNReal.ofReal |actualTruncatedInitialSector hd parameters.epsilon_positive
          parameters.Lambda parameters.Gamma parameters.tau.1 i f0 (q + N) initial| := by
  rw [actualPriorPrefixMass, dite_eq_left (Nat.le_add_right q N)]
  rfl

/-- The entire original placement/tail series reads the SAME canonical
top physical source with its actual preceding correlation. Original
factorials and root epsilon are consumed by the true placement cardinality;
no source law, marginal identity, L1 or numerical estimate is assumed. -/
theorem positiveLayer_physicalSource_placementSeries_eq_correlationMass
    {d s : ℕ} (parameters : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (i : PositiveCumulantLayerIndex parameters.L)
    (M : Definition57OneLayerMolecule (i.1 + 1))
    (roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s) :
    let q := M.molecule.data.incidence.lineCount
    let labels := remark513CanonicalPhysicalNormalizedLineLabeling M s roots
    let event := definition73PhysicalLabeledReductionTimeSet (d := d) M.molecule.data
      parameters.epsilon parameters.tau labels
      (definition73RealAssociatedTimeDomain M.molecule.data.layers parameters.tau)
    let prior := actualTruncatedInitialSector hd parameters.epsilon_positive parameters.Lambda
      parameters.Gamma parameters.tau.1 i.1 f0
    (∑' n : ℕ, inverseFactorial n * ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
      ∑' placement : RootFixedPlacement (s + n) M.molecule,
        ∫⁻ initial : Configuration d (s + n) in
          {initial | (fun particle => initial (placement.1 (labels.symm particle))) ∈ event},
          ENNReal.ofReal |prior (s + n) initial|) =
      ENNReal.ofReal (associatedIntegralEpsilonFactor d M.molecule.data parameters.epsilon) *
        ENNReal.ofReal (∫ current : Configuration d q in event,
          |actualSignedCorrelation parameters.epsilon prior q current|) := by
  dsimp only
  let q := M.molecule.data.incidence.lineCount
  let m := M.molecule.data.layers.nonrootLineNumber
  let labels := remark513CanonicalPhysicalNormalizedLineLabeling M s roots
  let event := definition73PhysicalLabeledReductionTimeSet (d := d) M.molecule.data
    parameters.epsilon parameters.tau labels
    (definition73RealAssociatedTimeDomain M.molecule.data.layers parameters.tau)
  let rootScale := ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1)))
  let prior := actualTruncatedInitialSector hd parameters.epsilon_positive parameters.Lambda
    parameters.Gamma parameters.tau.1 i.1 f0
  let row (n : ℕ) := inverseFactorial n * rootScale *
    ((m.factorial : ℝ≥0∞) * (n.choose m : ℝ≥0∞) *
      actualPriorPrefixMass parameters hd f0 i.1 (s + n) event)
  have count : q = s + m := by
    have total := M.molecule.data.layers.rootLineNumber_add_nonrootLineNumber
    rw [rootLineNumber_eq_of_rootLabelSet_eq_Icc M.molecule s roots,
      M.molecule.data.incidence.particleLineNumber_eq_lineCount] at total
    exact total.symm
  have unsupported : ∀ n < m, row n = 0 := by
    intro n small
    simp only [row, Nat.choose_eq_zero_of_lt small, Nat.cast_zero, mul_zero, zero_mul]
  have shift : (∑' n, row n) = ∑' N, row (m + N) := by
    have formula := Summable.sum_add_tsum_nat_add' (f := row) (k := m)
      (ENNReal.summable (f := fun N => row (N + m)))
    have zero : ∑ n ∈ Finset.range m, row n = 0 :=
      Finset.sum_eq_zero (fun n member => unsupported n (Finset.mem_range.mp member))
    rw [zero, zero_add] at formula
    simpa only [Nat.add_comm] using formula.symm
  have shiftedRow (N : ℕ) : row (m + N) =
      (m.factorial : ℝ≥0∞) *
        (rootScale * (inverseFactorial (m + N) * ((m + N).choose m : ℝ≥0∞) *
          ∫⁻ initial : Configuration d (q + N) in
            {initial | (fun particle => initial (Fin.castAdd N particle)) ∈ event},
            ENNReal.ofReal |prior (q + N) initial|)) := by
    have ambient : s + (m + N) = q + N := by omega
    dsimp only [row]
    rw [ambient, actualPriorPrefixMass_add]
    ac_rfl
  have tail := positiveLayer_physicalSource_ambientTail_eq_correlationMass
    parameters hd two f0 finite i M roots count
  calc
    _ = ∑' n, row n := by
      apply tsum_congr
      intro n
      rw [actualPriorPlacement_sum_eq_card_prefixMass parameters hd f0 i.1 M.molecule roots labels event]
    _ = ∑' N, row (m + N) := shift
    _ = (m.factorial : ℝ≥0∞) * (rootScale *
        ∑' N : ℕ, inverseFactorial (m + N) * ((m + N).choose m : ℝ≥0∞) *
          ∫⁻ initial : Configuration d (q + N) in
            {initial | (fun particle => initial (Fin.castAdd N particle)) ∈ event},
            ENNReal.ofReal |prior (q + N) initial|) := by
      simp_rw [shiftedRow]
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    _ = (m.factorial : ℝ≥0∞) * (inverseFactorial m *
        ENNReal.ofReal (associatedIntegralEpsilonFactor d M.molecule.data parameters.epsilon) *
          ENNReal.ofReal (∫ current : Configuration d q in event,
            |actualSignedCorrelation parameters.epsilon prior q current|)) := by rw [tail]
    _ = _ := by
      have cancel : (m.factorial : ℝ≥0∞) * inverseFactorial m = 1 := by
        rw [inverseFactorial]
        exact ENNReal.mul_inv_cancel (by exact_mod_cast Nat.factorial_ne_zero m)
          (ENNReal.natCast_ne_top _)
      rw [← mul_assoc, ← mul_assoc, cancel, one_mul]

end
end Boltzmann.Estimates.Section6ActualPositiveLayerTruncationAmbientTail
