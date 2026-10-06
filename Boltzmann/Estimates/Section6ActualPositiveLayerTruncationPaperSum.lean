module

public import Boltzmann.Estimates.Section6ActualPositiveLayerTruncationJointSource
public import Boltzmann.HardSphere.Section5ActualCoherentTensorInput
public import Boltzmann.HardSphere.Remark513Equation532PaperCoordinates

/-!
# The actual positive truncation PAPER sum reaches the same approved PLUS

The existing actual preceding correlation estimate is used on its same
canonical top physical event. Its original finite retained-subset/source
sum is split using the actual fA and existing tensor/PAPER L1 producers.
Each term consumes the published joint source bound with the same full
corrected prefix, appended molecule, initial gain, epsilon and layer width.
The original actual preceding residual remains in the final estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6ActualPositiveLayerTruncationPaperSum
open Classical MeasureTheory Boltzmann.Molecule MoleculeData Boltzmann.Statistical
open Boltzmann.HardSphere Boltzmann.HardSphere.Section4ActualAE
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5ActualMeasurableLayerApproximation Section5ActualResidualFamilyIteration
open Section5InitialGainFullSourcePaperSum Section5InitialGainRecursiveSource
open Section5FullSourcePaperHistory (normalizedSections)
open Section6ActualTruncationPreviousCorrelationSource
open Section6ActualPositiveLayerTruncationSplice Section6ActualPositiveLayerTruncationQualification
open Section6ActualPositiveLayerTruncationJointSource
open scoped NNReal ENNReal BigOperators
noncomputable section

private instance splitRetainedFintype (q : ℕ) : Fintype (RetainedSets q) :=
  Fintype.subtype (Finset.Icc 1 q).powerset (fun _ => Finset.mem_powerset)

private instance splitFullSourceFinite (parameters : Proposition325Parameters)
    (i : PositiveCumulantLayerIndex parameters.L) (H : Finset ℕ) :
    Finite (FullSource parameters i H) := by
  letI := sourceChoice_finite (normalizedSections parameters) i.1 H
  infer_instance

private instance splitFullSourceFintype (parameters : Proposition325Parameters)
    (i : PositiveCumulantLayerIndex parameters.L) (H : Finset ℕ) :
    Fintype (FullSource parameters i H) := Fintype.ofFinite _

section PaperTerms

variable {d q : ℕ} (parameters : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
  (convention : InitialLinkBoundaryConvention)
  (i : PositiveCumulantLayerIndex parameters.L)

private def actualRetainedSourcePaperTerm (H : RetainedSets q)
    (source : FullSource parameters i H.1) (current : Configuration d q) : ℝ :=
  let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
  retainedComplementTensor H (fA ((i.1 : ℝ≥0) * parameters.tau.1)) current *
    fullSourcePaperValue source (fun _ member => (Finset.mem_Icc.mp (H.2 member)).1)
      hd parameters.epsilon_positive parameters.tau fA (fun _ => convention)
      (retainedRootConfiguration H current)

private theorem actualRetainedSourcePaperTerm_nonnegative
    (H : RetainedSets q) (source : FullSource parameters i H.1)
    (current : Configuration d q) :
    0 ≤ actualRetainedSourcePaperTerm parameters hd two f0 finite convention i H source current := by
  apply mul_nonneg
  · apply Finset.prod_nonneg
    intro label _
    split_ifs
    · exact zero_le_one
    · exact abs_nonneg _
  · exact fullSourcePaperValue_nonnegative source
      (fun _ member => (Finset.mem_Icc.mp (H.2 member)).1)
      hd parameters.epsilon_positive parameters.tau
      (actualMeasurableLayerApproximation parameters hd two f0 finite)
      (fun _ => convention) (retainedRootConfiguration H current)

private theorem actualRetainedSourcePaperTerm_integrable
    (H : RetainedSets q) (source : FullSource parameters i H.1) :
    Integrable (actualRetainedSourcePaperTerm parameters hd two f0 finite convention i H source) := by
  let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
  let factor := fA ((i.1 : ℝ≥0) * parameters.tau.1)
  let positiveH : ∀ label ∈ H.1, 1 ≤ label :=
    fun _ member => (Finset.mem_Icc.mp (H.2 member)).1
  let paper := fullSourcePaperValue source positiveH hd parameters.epsilon_positive
    parameters.tau fA (fun _ => convention)
  have spec := actualMeasurableLayerApproximation_spec parameters hd two f0 finite
  have initialL1 : Integrable (fA 0) := by
    simpa only [Nat.cast_zero, zero_mul] using (spec.2 0 (Nat.zero_le _)).2.1
  have prefixFactorL1 : ∀ n : ℕ, n + 1 ≤ i.1 →
      Integrable (fA ((n : ℝ≥0) * parameters.tau.1)) := by
    intro n bounded
    exact (spec.2 n ((Nat.le_succ n).trans
      (bounded.trans (Finset.mem_Icc.mp i.2).2))).2.1
  have capPositive : ∀ piece : PositiveCumulantLayerIndex i.1,
      1 ≤ parameters.Lambda piece.1 := by
    intro piece
    have bounds := Finset.mem_Icc.mp piece.2
    exact (by omega : 1 ≤ 2).trans
      (two piece.1 bounds.1 (bounds.2.trans (Finset.mem_Icc.mp i.2).2))
  have paperL1 : Integrable paper := integrable_fullSourcePaperValue source positiveH
    hd parameters.epsilon_positive parameters.tau fA (fun _ => convention)
    parameters.epsilon_lt_one.le capPositive f0 finite initialL1 prefixFactorL1
  have factorL1 : Integrable factor := (spec.2 i.1 (Finset.mem_Icc.mp i.2).2).2.1
  have tensorL1 := integrable_actualTensorTerm H (fun point => |factor point|)
    paper factorL1.abs paperL1
  have preserving := (measurePreserving_paperConfigurationToConfiguration d q).symm
    (paperConfigurationMeasurableEquiv d q)
  change Integrable (fun current : Configuration d q =>
    retainedComplementTensor H factor current * paper (retainedRootConfiguration H current))
  convert preserving.integrable_comp_of_integrable tensorL1 using 1 <;> rfl

private theorem actualRetainedSourcePaperTerm_aemeasurable
    (H : RetainedSets q) (source : FullSource parameters i H.1) :
    AEMeasurable (fun current => ENNReal.ofReal
      (actualRetainedSourcePaperTerm parameters hd two f0 finite convention i H source current)) volume :=
  (actualRetainedSourcePaperTerm_integrable parameters hd two f0 finite convention i H source).aestronglyMeasurable.aemeasurable.ennreal_ofReal

private theorem actualPreviousCorrelationPaperInput_ofReal_eq_sourceSum
    (current : Configuration d q) :
    ENNReal.ofReal (actualPreviousCorrelationPaperInput parameters hd two f0 finite convention i q current) =
      ∑ H : RetainedSets q, ∑ source : FullSource parameters i H.1,
        ENNReal.ofReal (actualRetainedSourcePaperTerm parameters hd two f0 finite convention i H source current) := by
  have realRead : actualPreviousCorrelationPaperInput parameters hd two f0 finite convention i q current =
      ∑ H : RetainedSets q, ∑ source : FullSource parameters i H.1,
        actualRetainedSourcePaperTerm parameters hd two f0 finite convention i H source current := by
    simp only [actualPreviousCorrelationPaperInput, tsum_fintype,
      fullSourcePaperSum, Finset.mul_sum, actualRetainedSourcePaperTerm]
  rw [realRead, ENNReal.ofReal_sum_of_nonneg (fun H _ => Finset.sum_nonneg
    (fun source _ => actualRetainedSourcePaperTerm_nonnegative parameters hd two f0 finite convention i H source current))]
  apply Finset.sum_congr rfl
  intro H _
  exact ENNReal.ofReal_sum_of_nonneg
    (fun source _ => actualRetainedSourcePaperTerm_nonnegative parameters hd two f0 finite convention i H source current)

end PaperTerms

/-- The same actual previous PAPER input on the canonical top physical
event splits into its finite original H/source terms, including H empty.
All term measurability is produced from the actual fA and existing L1. -/
private theorem actualPreviousCorrelationPaperInput_lintegral_eq_sourceSum
    {parameters : Proposition325Parameters}
    {i : PositiveCumulantLayerIndex parameters.L} {s : ℕ}
    (M : Definition57OneLayerMolecule (i.1 + 1))
    (roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s)
    {d : ℕ} (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (convention : InitialLinkBoundaryConvention) :
    let q := M.molecule.data.incidence.lineCount
    let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
    let event := definition73PhysicalLabeledReductionTimeSet (d := d) M.molecule.data
      parameters.epsilon parameters.tau (remark513CanonicalPhysicalNormalizedLineLabeling M s roots)
      (definition73RealAssociatedTimeDomain M.molecule.data.layers parameters.tau)
    (∫⁻ current : Configuration d q,
      event.indicator (fun input => ENNReal.ofReal
        (actualPreviousCorrelationPaperInput parameters hd two f0 finite convention i q input)) current) =
      ∑ H : RetainedSets q, ∑ source : FullSource parameters i H.1,
        ∫⁻ current : Configuration d q in event,
          ENNReal.ofReal (retainedComplementTensor H (fA ((i.1 : ℝ≥0) * parameters.tau.1)) current *
            fullSourcePaperValue source (fun _ member => (Finset.mem_Icc.mp (H.2 member)).1)
              hd parameters.epsilon_positive parameters.tau fA (fun _ => convention)
              (retainedRootConfiguration H current)) := by
  dsimp only
  let q := M.molecule.data.incidence.lineCount
  let event := definition73PhysicalLabeledReductionTimeSet (d := d) M.molecule.data
    parameters.epsilon parameters.tau (remark513CanonicalPhysicalNormalizedLineLabeling M s roots)
    (definition73RealAssociatedTimeDomain M.molecule.data.layers parameters.tau)
  let term := fun (H : RetainedSets q) (source : FullSource parameters i H.1)
    (current : Configuration d q) => ENNReal.ofReal
      (actualRetainedSourcePaperTerm parameters hd two f0 finite convention i H source current)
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
  have sourceMeasurable (H : RetainedSets q) (source : FullSource parameters i H.1) :
      AEMeasurable (term H source) (volume.restrict event) :=
    (actualRetainedSourcePaperTerm_aemeasurable parameters hd two f0 finite convention i H source).restrict
  change (∫⁻ current : Configuration d q,
    event.indicator (fun input => ENNReal.ofReal
      (actualPreviousCorrelationPaperInput parameters hd two f0 finite convention i q input)) current) =
    ∑ H : RetainedSets q, ∑ source : FullSource parameters i H.1, ∫⁻ current in event, term H source current
  rw [lintegral_indicator₀ eventMeasurable]
  calc
    _ = ∫⁻ current : Configuration d q in event,
        ∑ H : RetainedSets q, ∑ source : FullSource parameters i H.1, term H source current :=
      lintegral_congr (actualPreviousCorrelationPaperInput_ofReal_eq_sourceSum parameters hd two f0 finite convention i)
    _ = ∑ H : RetainedSets q, ∫⁻ current : Configuration d q in event,
        ∑ source : FullSource parameters i H.1, term H source current :=
      lintegral_finsetSum' Finset.univ (fun H _ =>
        Finset.aemeasurable_fun_sum Finset.univ (fun source _ => sourceMeasurable H source))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro H _
      exact lintegral_finsetSum' Finset.univ (fun source _ => sourceMeasurable H source)


private theorem actualTruncationTop_retainedCap
    {d : ℕ} {parameters : Proposition325Parameters}
    {i : PositiveCumulantLayerIndex parameters.L}
    (compatible : parameters.DimensionCompatible d) (hd : 2 ≤ d)
    (nextBound : i.1 + 1 ≤ parameters.L)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (M : Definition57OneLayerMolecule (i.1 + 1))
    (topClause : Definition320TruncationTopClause
      (parameters.fParameters (nextIndex i nextBound))
      M.molecule.data M.molecule.wellFormed) :
    M.molecule.data.incidence.lineCount ≤ parameters.A i.1 := by
  have topCount : M.molecule.data.incidence.lineCount ≤
      3 * parameters.Lambda (i.1 + 1) := by
    have lines := topClause.2.2.1
    have topLines : M.molecule.data.layers.linesOccurringAt
        M.molecule.data.layers.bounds.top = Finset.univ := by
      ext line
      simp only [Finset.mem_univ, iff_true]
      exact definition57320_line_mem_top M.isSingleLayerAt line
    rw [topLines] at lines
    simp only [Finset.card_univ, Identity.card] at lines
    change M.molecule.data.incidence.lineCount ≤
      3 * parameters.Lambda (i.1 + 1) at lines
    exact lines
  have lambdaTwo : 2 ≤ parameters.Lambda (i.1 + 1) :=
    two (i.1 + 1) (by omega) nextBound
  have dimensionPositive : 2 ≤ parameters.scaleDimension := by
    change parameters.scaleDimension = d at compatible
    omega
  have square : 2 * parameters.Lambda (i.1 + 1) ≤
      parameters.Lambda (i.1 + 1) ^ 2 := by nlinarith
  have cube : 4 * parameters.Lambda (i.1 + 1) ≤
      parameters.Lambda (i.1 + 1) ^ 3 := by
    calc
      4 * parameters.Lambda (i.1 + 1) =
          2 * (2 * parameters.Lambda (i.1 + 1)) := by ring
      _ ≤ 2 * parameters.Lambda (i.1 + 1) ^ 2 :=
        Nat.mul_le_mul_left 2 square
      _ ≤ parameters.Lambda (i.1 + 1) * parameters.Lambda (i.1 + 1) ^ 2 :=
        Nat.mul_le_mul_right _ lambdaTwo
      _ = parameters.Lambda (i.1 + 1) ^ 3 := by ring
  calc
    M.molecule.data.incidence.lineCount ≤ 3 * parameters.Lambda (i.1 + 1) := topCount
    _ ≤ parameters.Lambda (i.1 + 1) ^ 3 := by omega
    _ ≤ parameters.Lambda (i.1 + 1) ^ (10 * parameters.scaleDimension) :=
      pow_le_pow_right' (by omega) (by omega)
    _ = parameters.A i.1 := by
      simpa only [Nat.add_sub_cancel] using
        (parameters.A_previous_eq (i.1 + 1) (by omega) nextBound).symm


section FullPLUSSum

variable {parameters : Proposition325Parameters}
  {i : PositiveCumulantLayerIndex parameters.L} {s d : ℕ}
  (nextBound : i.1 + 1 ≤ parameters.L)
  (M : Definition57OneLayerMolecule (i.1 + 1))
  (roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s)
  (hd : 2 ≤ d)
  (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
  (convention : InitialLinkBoundaryConvention)
  (topFull : M.molecule.data.IsFull)
  (topClause : MoleculeData.Definition320TruncationTopClause
    (parameters.fParameters (nextIndex i nextBound)) M.molecule.data M.molecule.wellFormed)

/-- Exactly the single gain times the SAME appended source's approved
full PLUS. The root epsilon factor is external to this term. -/
private def actualPositiveLayerTruncationSourceFullPLUS
    (H : RetainedSets M.molecule.data.incidence.lineCount)
    (source : FullSource parameters i H.1) : ℝ≥0∞ :=
  let decorated := actualPositiveLayerTruncationDecorated nextBound M roots H source
  let qualification := actualPositiveLayerTruncation_exactRepresentative
    nextBound two M roots topFull topClause H source
  let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
  ENNReal.ofReal (decorated.gain.factor d parameters.epsilon) *
    decorated.molecule.wellFormed.parentAcyclic.definition73AtomLinearization.definition73FullRegularAssociatedLIntegral
      qualification.2.2.1 decorated.molecule.wellFormed.linePathWellFormed
      decorated.molecule.wellFormed.definition73AtomBranchPresentationFamily parameters.epsilon
      (fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
        (definition73FullProofPlusMagnitudeInput qualification.2.2.1 qualification.1.1.symm.le
          Identity.equivFin parameters.tau fA
          (AdmissibleInitialLinkFactor.ofBoundary decorated.molecule.wellFormed Identity.equivFin
            parameters.epsilon (fun _ => convention))) input))

/-- The finite sum keeps EVERY original retained subset and original
full corrected source. No class reindexing or target coverage is asserted. -/
def actualPositiveLayerTruncationFullPLUSSum : ℝ≥0∞ :=
  ∑ H : RetainedSets M.molecule.data.incidence.lineCount,
    ∑ source : FullSource parameters i H.1,
      actualPositiveLayerTruncationSourceFullPLUS nextBound M roots hd two f0 finite convention
        topFull topClause H source

private theorem actualPositiveLayerTruncationPaperSource_scaled_bound
    (H : RetainedSets M.molecule.data.incidence.lineCount)
    (source : FullSource parameters i H.1) :
    let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
    let event := definition73PhysicalLabeledReductionTimeSet (d := d) M.molecule.data
      parameters.epsilon parameters.tau (remark513CanonicalPhysicalNormalizedLineLabeling M s roots)
      (definition73RealAssociatedTimeDomain M.molecule.data.layers parameters.tau)
    ENNReal.ofReal (associatedIntegralEpsilonFactor d M.molecule.data parameters.epsilon) *
      (∫⁻ current : Configuration d M.molecule.data.incidence.lineCount in event,
        ENNReal.ofReal (retainedComplementTensor H (fA ((i.1 : ℝ≥0) * parameters.tau.1)) current *
          fullSourcePaperValue source (fun _ member => (Finset.mem_Icc.mp (H.2 member)).1)
            hd parameters.epsilon_positive parameters.tau fA (fun _ => convention)
            (retainedRootConfiguration H current))) ≤
      ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
        actualPositiveLayerTruncationSourceFullPLUS nextBound M roots hd two f0 finite convention
          topFull topClause H source := by
  dsimp only
  have bound := actualPositiveLayerTruncation_originalPaperTerm_lintegral_le_fullPLUS
    nextBound M roots H source hd two f0 finite convention topFull topClause
  exact bound.trans_eq (mul_assoc _ _ _)

/-- The actual previous-correlation PAPER input on the SAME canonical
top physical event is bounded by the complete original H/source PLUS sum.
The split, all input L1 and each true joint-history bound are proved before
this consumer. No desired sum bound, rate, flow law or source matching is
a hypothesis. The isolated initial gain is used once in every summand. -/
theorem actualPositiveLayerTruncationPaperInput_lintegral_le_fullPLUSSum :
    let event := definition73PhysicalLabeledReductionTimeSet (d := d) M.molecule.data
      parameters.epsilon parameters.tau (remark513CanonicalPhysicalNormalizedLineLabeling M s roots)
      (definition73RealAssociatedTimeDomain M.molecule.data.layers parameters.tau)
    ENNReal.ofReal (associatedIntegralEpsilonFactor d M.molecule.data parameters.epsilon) *
      (∫⁻ current : Configuration d M.molecule.data.incidence.lineCount,
        event.indicator (fun input => ENNReal.ofReal
          (actualPreviousCorrelationPaperInput parameters hd two f0 finite convention i
            M.molecule.data.incidence.lineCount input)) current) ≤
      ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
        actualPositiveLayerTruncationFullPLUSSum nextBound M roots hd two f0 finite convention
          topFull topClause := by
  dsimp only
  rw [actualPreviousCorrelationPaperInput_lintegral_eq_sourceSum M roots hd two f0 finite convention]
  simp_rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun H _ => Finset.sum_le_sum (fun source _ =>
    actualPositiveLayerTruncationPaperSource_scaled_bound nextBound M roots hd two f0 finite convention
      topFull topClause H source))).trans ?_
  unfold actualPositiveLayerTruncationFullPLUSSum
  simp_rw [Finset.mul_sum]
  exact le_rfl


end FullPLUSSum

/-- The SAME actual preceding correlation on a qualified positive
truncation source reaches the approved PLUS sum over every literal H and
corrected full prefix. The original uniform threshold, canonical current
event and actual preceding residual are supplied by the existing PAPER
consumer. Its retained count is proved from the original top clause. -/
theorem exists_pos_actualPositiveTruncationCorrelationSource_le_fullPLUSSum_fixedScales
    (d L : ℕ) (rho : ℝ≥0∞) (hd : 2 ≤ d) (rhoFinite : rho ≠ ⊤) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ parameters : Proposition325Parameters,
        (compatible : parameters.DimensionCompatible d) → parameters.L = L →
        parameters.epsilon ≤ epsilon0 →
        ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
          (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤),
          AESpatialDensityBound (fun point => f0 point) rho →
          ∀ (convention : InitialLinkBoundaryConvention)
            (i : PositiveCumulantLayerIndex parameters.L) (nextBound : i.1 + 1 ≤ parameters.L)
            (s : ℕ) (M : Definition57OneLayerMolecule (i.1 + 1))
            (roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s)
            (topFull : M.molecule.data.IsFull)
            (topClause : MoleculeData.Definition320TruncationTopClause
              (parameters.fParameters (nextIndex i nextBound)) M.molecule.data M.molecule.wellFormed),
            let q := M.molecule.data.incidence.lineCount
            let correlation := actualSignedCorrelation parameters.epsilon
              (actualTruncatedInitialSector hd parameters.epsilon_positive parameters.Lambda
                parameters.Gamma parameters.tau.1 i.1 f0) q
            let event := definition73PhysicalLabeledReductionTimeSet M.molecule.data
              parameters.epsilon parameters.tau
              (remark513CanonicalPhysicalNormalizedLineLabeling M s roots)
              (definition73RealAssociatedTimeDomain M.molecule.data.layers parameters.tau)
            Integrable correlation ∧
              ENNReal.ofReal (associatedIntegralEpsilonFactor d M.molecule.data parameters.epsilon) *
                  ENNReal.ofReal (∫ current in event, |correlation current|) ≤
                ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
                    actualPositiveLayerTruncationFullPLUSSum nextBound M roots hd two f0 finite
                      convention topFull topClause +
                  ENNReal.ofReal (associatedIntegralEpsilonFactor d M.molecule.data parameters.epsilon) *
                    ENNReal.ofReal (∫ current : Configuration d q,
                      |actualLayerResidualFamily parameters hd two f0 i.1 q current|) := by
  obtain ⟨epsilon0, positive0, previous⟩ :=
    exists_pos_actualPreviousCorrelation_physicalSource_bound_fixedScales d L rho hd rhoFinite
  refine ⟨epsilon0, positive0, ?_⟩
  intro parameters compatible sameL small two f0 finite spatial convention i nextBound s M roots topFull topClause
  dsimp only
  have qCap := actualTruncationTop_retainedCap compatible hd nextBound two M topClause
  have original := previous parameters compatible sameL small two f0 finite spatial convention
    i M.molecule M.isSingleLayerAt qCap
      (remark513CanonicalPhysicalNormalizedLineLabeling M s roots)
  have paper := actualPositiveLayerTruncationPaperInput_lintegral_le_fullPLUSSum
    nextBound M roots hd two f0 finite convention topFull topClause
  have weighted := mul_le_mul' (le_refl
    (ENNReal.ofReal (associatedIntegralEpsilonFactor d M.molecule.data parameters.epsilon))) original.2
  refine ⟨original.1, weighted.trans ?_⟩
  rw [mul_add]
  exact add_le_add paper le_rfl

end
end Boltzmann.Estimates.Section6ActualPositiveLayerTruncationPaperSum
