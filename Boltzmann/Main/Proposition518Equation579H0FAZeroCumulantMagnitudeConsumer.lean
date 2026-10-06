module

public import Boltzmann.Estimates.PageSixtyTwoCorrelationError
public import Boltzmann.Main.Proposition325LayerZeroCumulantExpansionBoundary
public import Boltzmann.Main.Proposition518Equation579H0TensorFAZeroSpecialization

/-!
# Canonical-`H0` `f^A(0)`-tensor cumulant magnitude consumer

## Source map and representation boundary

Proposition 5.18 on printed pages 54--56 proves the initial cumulant
expansion.  Equation (5.79) on printed page 55 writes the retained tensor with
an unsubscripted carrier `H`, while equation (5.82) on printed page 56 displays
the carrier `H0`.  The imported equation-(3.16) specialization makes the
choice `H = H0` explicit and rewrites its native initial-density tensor as the
literal real `f^A(0)` tensor.

The first predicate below is the remaining exact representation at one fixed
nonempty `H0`: the actual restricted initial cumulant is almost everywhere the
canonical filtered ambient series with both tensor and target carriers equal
to that same `H0`.  Nonemptiness is part of the predicate.  Consequently the
individual threshold theorem requires neither a representation nor a molecule
source for the empty cumulant.  It consumes the representation in its supplied
termwise direction and never infers it from an aggregate equality.

For fixed `d`, `L`, and finite primitive spatial-density constant `rho`, one
positive threshold works for every later compatible parameter record,
dependency record, equation-(3.16) realization, logarithmic-range sector,
represented nonempty `H0`, bottom-forest source family, and spatial-density
premise.  Its conclusion is the actual cumulant magnitude bounded by the
literal `f^A(0)` tensor times the finite sum of complete molecule initial-link
factors.

## Layer-zero and zero-time consumers

Equation (3.15) on printed page 34 is a finite sum over all `H0`.  The private
finite-sum proof uses the convention `E_empty = 1` to remove its empty term,
then applies only caller-supplied nonempty termwise majorants.  The public
extended-`L1` theorem integrates that exact finite aggregate inequality.

Equations (3.15), (3.18), and the explicit layer-zero truncation match identify
the aggregate with the actual zero-time correlation.  Equation (3.16) and the
initial-law bridge identify its empty tensor with the initial one-particle
product.  The last theorem therefore bounds the genuine generated zero-time
correlation error from equation (1.18) by the nonempty-cumulant majorant
integral plus the literal product mass outside the hard-core domain.

## Analytic and combinatorial boundary

The two terms in the zero-time conclusion are extended nonnegative integrals.
No measurability, integrability, finiteness, or scalar rate is assumed for the
generic majorant, so its integral may equal infinity.  The excluded-overlap
product mass is finite by the probability normalization; product finiteness
needed by the exact correlation-error bridge is derived pointwise from the
initial-law real representation.  This module proves no epsilon-small rate for
that excluded mass.  A later rate theorem must still bound the displayed sum
by the requested epsilon power.

This module does not prove the per-`H0` representation, construct any supplied
bottom-forest source family, identify the certified output range with all
paper forests, construct `L1 union L2`, prove printed equation (5.81), or
derive the spatial-density premise from `B0`.  It proves neither complete
equation (5.82), Proposition 5.18, the missing `B0` estimate, the zero-time
paper rate, nor Theorem 1.
-/

@[expose] public section

namespace Boltzmann.Main

open Boltzmann.Combinatorics Boltzmann.Estimates Boltzmann.Kinetic
  Boltzmann.Molecule Boltzmann.Statistical MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false
set_option warningAsError true

/-- The exact missing representation at one nonempty target `H0`, with the
ambient-series tensor carrier fixed to that same literal subset. -/
def Proposition518Equation579H0TensorAmbientSeriesCumulantRepresentationAt
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H0 : PaperLabelSubset s) : Prop :=
  H0.1.Nonempty ∧
    (fun z : PaperConfiguration d s ↦
      data.cumulant H0.1 0 (restrictPaperConfiguration H0 z)) =ᵐ[volume]
      equation579H0FilteredAmbientSeriesSum data H0 H0

/-- The empty literal paper subset. -/
private def cumulantConsumerEmptyPaperLabelSubset (s : ℕ) : PaperLabelSubset s :=
  ⟨∅, by simp [paperParticleLabelSet]⟩

@[simp] private theorem cumulantConsumerEmptyPaperLabelSubset_val (s : ℕ) :
    (cumulantConsumerEmptyPaperLabelSubset s).1 = ∅ := rfl

private theorem cumulantConsumerPaperLabelSubset_ne_empty_iff_nonempty
    {s : ℕ} (H0 : PaperLabelSubset s) :
    H0 ≠ cumulantConsumerEmptyPaperLabelSubset s ↔ H0.1.Nonempty := by
  constructor
  · intro hne
    rw [Finset.nonempty_iff_ne_empty]
    intro hval
    apply hne
    apply Subtype.ext
    simpa using hval
  · intro hnonempty hEq
    apply (Finset.nonempty_iff_ne_empty.mp hnonempty)
    simpa using congrArg Subtype.val hEq

private theorem cumulantConsumerErase_emptyPaperLabelSubset_eq_filter_nonempty
    (s : ℕ) :
    (Finset.univ : Finset (PaperLabelSubset s)).erase
        (cumulantConsumerEmptyPaperLabelSubset s) =
      Finset.univ.filter (fun H0 : PaperLabelSubset s ↦ H0.1.Nonempty) := by
  ext H0
  simp only [Finset.mem_erase, Finset.mem_univ, and_true,
    Finset.mem_filter, true_and,
    cumulantConsumerPaperLabelSubset_ne_empty_iff_nonempty]

/-- The complete source-facing literal `f^A(0)` tensor-molecule majorant for
one target `H0`, with no carrier coercion or inferred identification. -/
noncomputable def equation579H0FAZeroCumulantMoleculeMajorant
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H0 : PaperLabelSubset s)
    (sources : (H1 : PaperLabelSubset s) →
      (F : {output : Equation579UnorderedPenroseForest H1 //
        output ∈ (equation579UnorderedPenroseSpecification H1).range
          (equation579UnorderedPenrosePossibleEdges H1)}) →
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
          (equation579UnorderedPenroseSpecification H1) F = H0 →
        Equation579RetainedMoleculeBottomForestSource (d := d) H1 F)
    (z : PaperConfiguration d s) : ℝ :=
  equation579H0FAZeroRealTensor data H0
      (restrictPaperConfiguration H0 z) *
    equation579H0RetainedMoleculeInitialLinkFactorSum
      (parameters := parameters) H0
        (fun H1 F hH0 ↦
          equation579RetainedMoleculeTerm_of_bottomForestSource
            (sources H1 F hH0)) z

/-- The finite nonempty-`H0` majorant obtained from any termwise actual-
cumulant majorant.  Keeping this consumer generic avoids requiring source
data for the empty cumulant, whose equation-(3.15) term is separated exactly. -/
noncomputable def proposition518LayerZeroNonemptyCumulantMajorant
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (majorant : PaperLabelSubset s → PaperConfiguration d s → ℝ)
    (z : PaperConfiguration d s) : ℝ :=
  ∑ H0 ∈ (Finset.univ : Finset (PaperLabelSubset s)).filter
      (fun H0 ↦ H0.1.Nonempty),
    |oneParticleTensorComplement (data.fA 0) H0.1 z| *
      majorant H0 z

/-- The spatial-density threshold transfers directly to the actual
individual cumulant under the exact termwise `H0` representation. -/
theorem exists_pos_abs_cumulant_ae_le_H0FAZeroTensorMoleculeMajorant
    (d L : ℕ) (rho : ℝ≥0∞)
    (hd : 2 ≤ d) (hrho_top : rho ≠ ⊤) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters),
        parameters.DimensionCompatible d → parameters.L = L →
        parameters.epsilon ≤ epsilon0 →
        ∀ (data : Proposition325Dependencies d parameters)
          (classes : Proposition325ClassEnumerations parameters)
          (integrals : Proposition325IntegralRealizations d parameters data.fA
            classes),
          Proposition325Equation316 data classes integrals →
          ∀ {s : ℕ}, 1 ≤ s →
            (s : ℝ) ≤ |Real.log parameters.epsilon| →
            ∀ (H0 : PaperLabelSubset s),
              Proposition518Equation579H0TensorAmbientSeriesCumulantRepresentationAt
                  data H0 →
              ∀
              (sources : (H1 : PaperLabelSubset s) →
                (F : {output : Equation579UnorderedPenroseForest H1 //
                  output ∈
                    (equation579UnorderedPenroseSpecification H1).range
                      (equation579UnorderedPenrosePossibleEdges H1)}) →
                (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
                    (equation579UnorderedPenroseSpecification H1) F = H0 →
                  Equation579RetainedMoleculeBottomForestSource
                    (d := d) H1 F),
              AESpatialDensityBound
                  (fun w ↦ data.initialOneParticleDensity w) rho →
                ∀ᵐ z : PaperConfiguration d s ∂volume,
                  |data.cumulant H0.1 0
                      (restrictPaperConfiguration H0 z)| ≤
                    equation579H0FAZeroCumulantMoleculeMajorant
                      data H0 sources z := by
  obtain ⟨epsilon0, hepsilon0, hbound⟩ :=
    exists_pos_abs_equation579H0FilteredAmbientSeriesSum_ae_le_fAZeroTensor_mul_retainedMoleculeSum_of_bottomForestSources_of_aeSpatialDensityBound_of_cast_le_log_fixedScales
      d L rho hd hrho_top
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro parameters hdimension hL hepsilon data classes integrals h316
    s _hs1 hslog H0 hrepresentation sources hrho
  have hseries := hbound parameters hdimension hL hepsilon data classes
    integrals h316 hslog H0 sources hrho
  filter_upwards [hrepresentation.2, hseries] with z hrep hz
  rw [hrep]
  exact hz

/-- Termwise actual-cumulant bounds give the exact nonempty layer-zero
aggregate bound.  The direction is termwise to aggregate. -/
private theorem abs_layerZeroCumulantExpansion_sub_tensor_ae_le_majorant
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    (hEmpty : Proposition325EmptyCumulant data)
    (majorant : PaperLabelSubset s → PaperConfiguration d s → ℝ)
    (hcumulant : ∀ H0 : PaperLabelSubset s, H0.1.Nonempty →
      ∀ᵐ z : PaperConfiguration d s ∂volume,
        |data.cumulant H0.1 0 (restrictPaperConfiguration H0 z)| ≤
          majorant H0 z) :
    ∀ᵐ z : PaperConfiguration d s ∂volume,
      |proposition325LayerZeroCumulantExpansion data s z -
          oneParticleTensorComplement (data.fA 0) ∅ z| ≤
        proposition518LayerZeroNonemptyCumulantMajorant
          data majorant z := by
  classical
  let empty : PaperLabelSubset s := cumulantConsumerEmptyPaperLabelSubset s
  let term : PaperLabelSubset s → PaperConfiguration d s → ℝ :=
    fun H0 z ↦
      oneParticleTensorComplement (data.fA 0) H0.1 z *
        data.cumulant H0.1 0 (restrictPaperConfiguration H0 z)
  have hall : ∀ᵐ z : PaperConfiguration d s ∂volume,
      ∀ H0 ∈ (Finset.univ : Finset (PaperLabelSubset s)).filter
          (fun H0 ↦ H0.1.Nonempty),
        |data.cumulant H0.1 0 (restrictPaperConfiguration H0 z)| ≤
          majorant H0 z := by
    apply (Finset.eventually_all
      ((Finset.univ : Finset (PaperLabelSubset s)).filter
        (fun H0 ↦ H0.1.Nonempty))).2
    intro H0 hH0
    exact hcumulant H0 (Finset.mem_filter.mp hH0).2
  filter_upwards [hall] with z hz
  have hemptyTerm : term empty z =
      oneParticleTensorComplement (data.fA 0) ∅ z := by
    unfold term
    change oneParticleTensorComplement (data.fA 0) ∅ z *
        data.cumulant ∅ 0 (restrictPaperConfiguration empty z) = _
    rw [show data.cumulant ∅ 0 (restrictPaperConfiguration empty z) = 1 by
      simpa [Proposition325Parameters.layerTime] using
        hEmpty ⟨0, by simp⟩ (restrictPaperConfiguration empty z)]
    simp
  have hsplit :
      proposition325LayerZeroCumulantExpansion data s z -
          oneParticleTensorComplement (data.fA 0) ∅ z =
        ∑ H0 ∈ (Finset.univ : Finset (PaperLabelSubset s)).erase empty,
          term H0 z := by
    have hsum : (∑ H0 : PaperLabelSubset s, term H0 z) =
        (∑ H0 ∈ (Finset.univ : Finset (PaperLabelSubset s)).erase empty,
          term H0 z) + term empty z := by
      exact (Finset.sum_erase_add _ _ (Finset.mem_univ _)).symm
    unfold proposition325LayerZeroCumulantExpansion
    change (∑ H0 : PaperLabelSubset s, term H0 z) - _ = _
    rw [hsum, hemptyTerm]
    ring
  rw [hsplit]
  unfold proposition518LayerZeroNonemptyCumulantMajorant
  rw [← cumulantConsumerErase_emptyPaperLabelSubset_eq_filter_nonempty s]
  change |∑ H0 ∈ (Finset.univ : Finset (PaperLabelSubset s)).erase empty,
      term H0 z| ≤ _
  calc
    |∑ H0 ∈ (Finset.univ : Finset (PaperLabelSubset s)).erase empty,
        term H0 z| ≤
        ∑ H0 ∈ (Finset.univ : Finset (PaperLabelSubset s)).erase empty,
          |term H0 z| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ H0 ∈
        (Finset.univ : Finset (PaperLabelSubset s)).erase empty,
          |oneParticleTensorComplement (data.fA 0) H0.1 z| *
            majorant H0 z := by
      apply Finset.sum_le_sum
      intro H0 hH0
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (hz H0 (by
          rw [← cumulantConsumerErase_emptyPaperLabelSubset_eq_filter_nonempty s]
          exact hH0)) (abs_nonneg _)
    _ = _ := rfl

/-- The preceding almost-everywhere layer-zero bound passes directly to an
extended `L1` inequality on the full paper configuration carrier. -/
theorem layerZeroCumulantExpansionGapL1_le_majorantIntegral
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    (hEmpty : Proposition325EmptyCumulant data)
    (majorant : PaperLabelSubset s → PaperConfiguration d s → ℝ)
    (hcumulant : ∀ H0 : PaperLabelSubset s, H0.1.Nonempty →
      ∀ᵐ z : PaperConfiguration d s ∂volume,
        |data.cumulant H0.1 0 (restrictPaperConfiguration H0 z)| ≤
          majorant H0 z) :
    paperConfigurationL1Norm (fun z : PaperConfiguration d s ↦
        proposition325LayerZeroCumulantExpansion data s z -
          oneParticleTensorComplement (data.fA 0) ∅ z) ≤
      ∫⁻ z : PaperConfiguration d s,
        ENNReal.ofReal
          (proposition518LayerZeroNonemptyCumulantMajorant
            data majorant z) ∂volume := by
  unfold paperConfigurationL1Norm
  apply lintegral_mono_ae
  filter_upwards [
    abs_layerZeroCumulantExpansion_sub_tensor_ae_le_majorant
      hEmpty majorant hcumulant] with z hz
  exact ENNReal.ofReal_le_ofReal hz

/-- The exact zero-time consumer: equations (3.15), (3.18), the layer-zero
match, the empty-cumulant convention, and equation (3.16) turn the termwise
majorant into a bound for the genuine generated correlation error.  The mass
outside the hard-core domain remains a separate literal term; no rate is
claimed for either integral. -/
theorem correlationErrorL1_zero_le_H0MajorantIntegral_add_excludedOverlap
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    {initial : Proposition325InitialLaw d parameters}
    {originalFlow : Proposition325OriginalFlowRealization d}
    (hinitial : data.MatchesInitialLaw initial)
    (hflow : data.MatchesOriginalFlow initial originalFlow)
    (h315 : Proposition325Equation315 data)
    (h318 : Proposition325Equation318 data classes integrals)
    (hzero : Proposition325LayerZeroTruncationMatch data)
    (hEmpty : Proposition325EmptyCumulant data)
    (h316 : Proposition325Equation316 data classes integrals)
    (hs1 : 1 ≤ s) (hsA : s ≤ parameters.A 0)
    (majorant : PaperLabelSubset s → PaperConfiguration d s → ℝ)
    (hcumulant : ∀ H0 : PaperLabelSubset s, H0.1.Nonempty →
      ∀ᵐ z : PaperConfiguration d s ∂volume,
        |data.cumulant H0.1 0 (restrictPaperConfiguration H0 z)| ≤
          majorant H0 z) :
    correlationErrorL1 parameters.epsilon
        (originalGrandCanonicalEvolution originalFlow.regularity
          originalFlow.dimension_at_least_two
          parameters.epsilon_positive initial.oneParticleDensity)
        s 0 initial.oneParticleDensity ≤
      (∫⁻ z : PaperConfiguration d s,
        ENNReal.ofReal
          (proposition518LayerZeroNonemptyCumulantMajorant
            data majorant z) ∂volume) +
        ∫⁻ z in (Boltzmann.nonoverlapSet d s parameters.epsilon)ᶜ,
          productDensity initial.oneParticleDensity z ∂volume := by
  have haggregate :=
    abs_layerZeroCumulantExpansion_sub_tensor_ae_le_majorant
      hEmpty majorant hcumulant
  have hcorrelation : data.correlation s 0 =ᵐ[volume]
      proposition325LayerZeroCumulantExpansion data s := by
    filter_upwards [hzero s hs1 hsA] with z hz
    rw [hz]
    exact truncatedCorrelation_zero_eq_proposition325LayerZeroCumulantExpansion
      h315 h318 hs1 hsA z
  have hinitialReal :
      (fun w : Boltzmann.PhasePoint d ↦
        (initial.oneParticleDensity w).toReal) = data.fA 0 := by
    funext w
    rw [← hinitial.1]
    exact initialOneParticleDensity_toReal_eq_fA_zero h316 w
  have hgap :
      paperConfigurationL1Norm (fun z : PaperConfiguration d s ↦
        data.correlation s 0 z -
          oneParticleTensorComplement
            (fun w ↦ (initial.oneParticleDensity w).toReal) ∅ z) ≤
        ∫⁻ z : PaperConfiguration d s,
          ENNReal.ofReal
            (proposition518LayerZeroNonemptyCumulantMajorant
              data majorant z) ∂volume := by
    unfold paperConfigurationL1Norm
    apply lintegral_mono_ae
    filter_upwards [hcorrelation, haggregate] with z hcorr hbound
    rw [hcorr, hinitialReal]
    exact ENNReal.ofReal_le_ofReal hbound
  have hproductFinite :
      ∀ᵐ z : Boltzmann.Configuration d s ∂volume,
        productDensity initial.oneParticleDensity z ≠ ⊤ :=
    Filter.Eventually.of_forall fun z ↦ by
      unfold productDensity
      exact ENNReal.prod_ne_top fun i _ ↦ by
        rw [initial.oneParticleDensity_eq_ofReal]
        exact ENNReal.ofReal_ne_top
  have hbridge :=
    correlationErrorL1_le_paperCorrelationTensorGap_add_excludedOverlap
      hflow s 0 initial.oneParticleDensity
        initial.oneParticleDensity.measurable_toFun hproductFinite
  exact hbridge.trans (add_le_add hgap le_rfl)

#print axioms
  Proposition518Equation579H0TensorAmbientSeriesCumulantRepresentationAt
#print axioms equation579H0FAZeroCumulantMoleculeMajorant
#print axioms proposition518LayerZeroNonemptyCumulantMajorant
#print axioms
  exists_pos_abs_cumulant_ae_le_H0FAZeroTensorMoleculeMajorant
#print axioms layerZeroCumulantExpansionGapL1_le_majorantIntegral
#print axioms
  correlationErrorL1_zero_le_H0MajorantIntegral_add_excludedOverlap

end

end Boltzmann.Main
