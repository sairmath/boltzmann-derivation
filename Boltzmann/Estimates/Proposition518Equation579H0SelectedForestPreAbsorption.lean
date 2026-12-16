module

public import Boltzmann.Estimates.Proposition518Equation579SelectedForestLocalMass

/-!
# The local selected-forest branch before scalar absorption

## Source map and scope

Equation (3.16), printed on page 34, identifies the time-zero one-particle
density used by the layer-zero expansion.  Under the explicit
`Proposition325Equation316` premise, this module rewrites the native
initial-density tensor on the literal carrier `H0` as the corresponding
finite product of `data.fA 0`.

Equation (5.79), printed on page 55, combines a density tensor, a corrected
coverage coefficient, and the selected non-strict close product.  The Lean
coefficient here makes the explicit implementation choice `H = H0`; this is
not an identification asserted by the paper.  Every retained branch keeps the
literal `H0`, `H1`, certified output `F`, and the dependent proof
`h0Candidate F = H0`.  The same `parameters.epsilon` is used in the
coverage series, the supplied coverage power, the selected-close product, and
the closed-ball local-mass factor.

Equation (5.80), also printed on page 55, motivates the pointwise native
coverage bound consumed here.  This module does not construct that bound: it
takes the precise inequality to
`ENNReal.ofReal (epsilon ^ (initialLinkUpsilon d * |H1|))` as a premise.
The selected-forest local-mass theorem then contributes one closed-ball factor
per literal selected edge.  The fixed-branch estimate lifts only through the
two finite dependent sums over `H1` and certified outputs.  It retains the
mixed branchwise powers needed on the corrected route toward equations
(5.81)--(5.82), printed on page 56.

The mass-one identity used by local-mass integration comes from the supplied
`OneParticleProbabilityDensity`.  The spatial-density bound remains an
explicit `AESpatialDensityBound` premise.  The core permits `rho = top`;
finiteness and the logarithmic-range threshold belong to downstream wrappers.
The sole direct import is the selected-forest local-mass module; its existing
dependency closure already exposes the equation-(3.16) initial-density bridge
used below, so no redundant provenance import is added.

## Representation boundary and nonclaims

The implementation specializes the tensor carrier to `H0` and does not
claim that the paper's unsubscripted `H` equals `H0`.  The exact
`f^A(0)` rewrite is conditional on equation (3.16).  No coverage bound,
spatial-density estimate, epsilon threshold, output-count estimate, uniform
exponent, scalar absorption, or decay rate is constructed here.

The displayed finite aggregate is a sum of individual extended
`lintegral` values.  No measurability or integrability theorem for the
coverage or complete branch integrand, no interchange of a finite sum with an
integral, and no outer sum over `H0` is asserted.  No allowed-edge factor,
full signed multiplier, cancellation, all-forest identification, molecule,
configuration map, or retained-branch certificate is supplied.

This module does not prove full equation (5.79), printed equation (5.81), the
complete displayed equation (5.82), a cumulant representation,
Proposition 5.18, the missing `B0` estimate, a zero-time bound, or Theorem 1.
-/

@[expose] public section

namespace Boltzmann.Estimates

open Boltzmann.Combinatorics Boltzmann.Molecule Boltzmann.Statistical
  MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false
set_option warningAsError true

private theorem
    ofReal_equation579H0LocalAmbientSeriesRealCoefficient_le_rpow_mul_productDensity
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H0 H1 : PaperLabelSubset s) (hH1 : H1.1 ⊆ H0.1)
    (zH0 : LabelConfiguration d H0.1)
    (hcoverage :
      grandCanonicalWeightedEquation579H0RestrictedCoverageSeries
          H0 H1 hH1 zH0 parameters.epsilon
            data.initialOneParticleDensity ≤
        ENNReal.ofReal
          (parameters.epsilon ^
            (initialLinkUpsilon d * (H1.1.card : ℝ)))) :
    ENNReal.ofReal
        (equation579H0LocalAmbientSeriesRealCoefficient
          data H0 H0 (fun _ h ↦ h) H1 zH0) ≤
      ENNReal.ofReal
          (parameters.epsilon ^
            (initialLinkUpsilon d * (H1.1.card : ℝ))) *
        ∏ label : {label : ℕ // label ∈ H0.1},
          data.initialOneParticleDensity (zH0 label) := by
  classical
  let tensor : ℝ≥0∞ :=
    ∏ label : {label : ℕ // label ∈ H0.1},
      data.initialOneParticleDensity (zH0 label)
  let coverage : ℝ≥0∞ :=
    grandCanonicalWeightedEquation579H0RestrictedCoverageSeries
      H0 H1 hH1 zH0 parameters.epsilon
        data.initialOneParticleDensity
  have htensor : tensor ≠ ⊤ := by
    unfold tensor
    exact ENNReal.prod_ne_top fun label _ ↦ by
      rw [data.initialOneParticleDensity_eq_ofReal]
      exact ENNReal.ofReal_ne_top
  have hcoverageTop : coverage ≠ ⊤ := by
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    exact hcoverage
  have hcoefficient :
      equation579H0LocalAmbientSeriesRealCoefficient
          data H0 H0 (fun _ h ↦ h) H1 zH0 =
        (tensor * coverage).toReal := by
    unfold equation579H0LocalAmbientSeriesRealCoefficient tensor coverage
    simp only [hH1, dite_eq_left]
  rw [hcoefficient,
    ENNReal.ofReal_toReal (ENNReal.mul_ne_top htensor hcoverageTop)]
  simpa only [tensor, coverage, mul_comm] using
    mul_le_mul_left hcoverage tensor

/-- Equation (3.16) is the explicit implementation bridge from the local
canonical-`H0` corrected coefficient to the literal real `f^A(0)` tensor
times the native coverage coefficient. -/
theorem
    equation579H0LocalAmbientSeriesRealCoefficient_eq_fAZeroTensor_mul_coverageToReal
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (H0 H1 : PaperLabelSubset s) (hH1 : H1.1 ⊆ H0.1)
    (zH0 : LabelConfiguration d H0.1) :
    equation579H0LocalAmbientSeriesRealCoefficient
        data H0 H0 (fun _ h ↦ h) H1 zH0 =
      (∏ label : {label : ℕ // label ∈ H0.1},
          data.fA 0 (zH0 label)) *
        (grandCanonicalWeightedEquation579H0RestrictedCoverageSeries
          H0 H1 hH1 zH0 parameters.epsilon
            data.initialOneParticleDensity).toReal := by
  classical
  unfold equation579H0LocalAmbientSeriesRealCoefficient
  simp only [hH1, dite_eq_left]
  rw [ENNReal.toReal_mul, ENNReal.toReal_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro label _
  exact initialOneParticleDensity_toReal_eq_fA_zero h316 (zH0 label)

/-- A fixed retained branch of the corrected local coefficient gains the
coverage power and one closed-ball local-mass factor per selected edge. -/
private theorem
    lintegral_equation579H0LocalAmbientSeriesRealCoefficient_mul_selectedClose_le
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (hd : 0 < d) (H0 H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)})
    (hretained :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
        (equation579UnorderedPenroseSpecification H1) F = H0)
    {rho : ℝ≥0∞}
    (hrho : AESpatialDensityBound
      (fun w ↦ data.initialOneParticleDensity w) rho)
    (hcoverage : ∀ zH0 : LabelConfiguration d H0.1,
      grandCanonicalWeightedEquation579H0RestrictedCoverageSeries
          H0 H1
            (equation579H1_subset_H0_of_h0Candidate_eq H1 H0 F hretained)
            zH0 parameters.epsilon data.initialOneParticleDensity ≤
        ENNReal.ofReal
          (parameters.epsilon ^
            (initialLinkUpsilon d * (H1.1.card : ℝ)))) :
    (∫⁻ zH0 : LabelConfiguration d H0.1,
        ENNReal.ofReal
            (equation579H0LocalAmbientSeriesRealCoefficient
              data H0 H0 (fun _ h ↦ h) H1 zH0) *
          ENNReal.ofReal
            (equation579H0SelectedCloseProduct
              H0 H1 F hretained zH0 parameters.epsilon) ∂volume) ≤
      ENNReal.ofReal
          (parameters.epsilon ^
            (initialLinkUpsilon d * (H1.1.card : ℝ))) *
        (rho * ((ENNReal.ofReal parameters.epsilon) ^ d *
          euclideanBallVolumeConstant d)) ^
          ((equation579UnorderedPenroseSpecification H1).selected F.1).card := by
  let coveragePower : ℝ≥0∞ :=
    ENNReal.ofReal
      (parameters.epsilon ^
        (initialLinkUpsilon d * (H1.1.card : ℝ)))
  let selectedIntegrand : LabelConfiguration d H0.1 → ℝ≥0∞ :=
    fun zH0 ↦
      (∏ label : {label : ℕ // label ∈ H0.1},
        data.initialOneParticleDensity (zH0 label)) *
      ENNReal.ofReal
        (equation579H0SelectedCloseProduct
          H0 H1 F hretained zH0 parameters.epsilon)
  calc
    (∫⁻ zH0 : LabelConfiguration d H0.1,
        ENNReal.ofReal
            (equation579H0LocalAmbientSeriesRealCoefficient
              data H0 H0 (fun _ h ↦ h) H1 zH0) *
          ENNReal.ofReal
            (equation579H0SelectedCloseProduct
              H0 H1 F hretained zH0 parameters.epsilon) ∂volume) ≤
      ∫⁻ zH0 : LabelConfiguration d H0.1,
        coveragePower * selectedIntegrand zH0 ∂volume := by
      apply lintegral_mono
      intro zH0
      have hcoefficient :=
        ofReal_equation579H0LocalAmbientSeriesRealCoefficient_le_rpow_mul_productDensity
          data H0 H1
            (equation579H1_subset_H0_of_h0Candidate_eq H1 H0 F hretained)
            zH0 (hcoverage zH0)
      calc
        ENNReal.ofReal
              (equation579H0LocalAmbientSeriesRealCoefficient
                data H0 H0 (fun _ h ↦ h) H1 zH0) *
            ENNReal.ofReal
              (equation579H0SelectedCloseProduct
                H0 H1 F hretained zH0 parameters.epsilon) ≤
          (ENNReal.ofReal
                (parameters.epsilon ^
                  (initialLinkUpsilon d * (H1.1.card : ℝ))) *
              ∏ label : {label : ℕ // label ∈ H0.1},
                data.initialOneParticleDensity (zH0 label)) *
            ENNReal.ofReal
              (equation579H0SelectedCloseProduct
                H0 H1 F hretained zH0 parameters.epsilon) :=
          by
            simpa only [mul_comm] using
              mul_le_mul_right hcoefficient
                (ENNReal.ofReal
                  (equation579H0SelectedCloseProduct
                    H0 H1 F hretained zH0 parameters.epsilon))
        _ = coveragePower * selectedIntegrand zH0 := by
          dsimp [coveragePower, selectedIntegrand]
          ac_rfl
    _ = coveragePower *
        (∫⁻ zH0 : LabelConfiguration d H0.1,
          selectedIntegrand zH0 ∂volume) := by
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ coveragePower *
        (rho * ((ENNReal.ofReal parameters.epsilon) ^ d *
          euclideanBallVolumeConstant d)) ^
          ((equation579UnorderedPenroseSpecification H1).selected F.1).card := by
      apply mul_le_mul_right
      unfold selectedIntegrand
      exact lintegral_equation579H0SelectedCloseProduct_le
        data.initialOneParticleDensity.measurable_toFun
        data.initialOneParticleDensity.lintegral_eq_one hrho hd
          H0 H1 F hretained parameters.epsilon
    _ = _ := by rfl

/-- The same fixed-branch estimate in the single `ofReal` shape used for a
real corrected coefficient multiplied by its real selected-close factor. -/
theorem
    lintegral_ofReal_equation579H0LocalAmbientSeriesRealCoefficient_mul_selectedClose_le
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (hd : 0 < d) (H0 H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)})
    (hretained :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
        (equation579UnorderedPenroseSpecification H1) F = H0)
    {rho : ℝ≥0∞}
    (hrho : AESpatialDensityBound
      (fun w ↦ data.initialOneParticleDensity w) rho)
    (hcoverage : ∀ zH0 : LabelConfiguration d H0.1,
      grandCanonicalWeightedEquation579H0RestrictedCoverageSeries
          H0 H1
            (equation579H1_subset_H0_of_h0Candidate_eq H1 H0 F hretained)
            zH0 parameters.epsilon data.initialOneParticleDensity ≤
        ENNReal.ofReal
          (parameters.epsilon ^
            (initialLinkUpsilon d * (H1.1.card : ℝ)))) :
    (∫⁻ zH0 : LabelConfiguration d H0.1,
        ENNReal.ofReal
          (equation579H0LocalAmbientSeriesRealCoefficient
              data H0 H0 (fun _ h ↦ h) H1 zH0 *
            equation579H0SelectedCloseProduct
              H0 H1 F hretained zH0 parameters.epsilon) ∂volume) ≤
      ENNReal.ofReal
          (parameters.epsilon ^
            (initialLinkUpsilon d * (H1.1.card : ℝ))) *
        (rho * ((ENNReal.ofReal parameters.epsilon) ^ d *
          euclideanBallVolumeConstant d)) ^
          ((equation579UnorderedPenroseSpecification H1).selected F.1).card := by
  calc
    (∫⁻ zH0 : LabelConfiguration d H0.1,
        ENNReal.ofReal
          (equation579H0LocalAmbientSeriesRealCoefficient
              data H0 H0 (fun _ h ↦ h) H1 zH0 *
            equation579H0SelectedCloseProduct
              H0 H1 F hretained zH0 parameters.epsilon) ∂volume) =
      ∫⁻ zH0 : LabelConfiguration d H0.1,
        ENNReal.ofReal
            (equation579H0LocalAmbientSeriesRealCoefficient
              data H0 H0 (fun _ h ↦ h) H1 zH0) *
          ENNReal.ofReal
            (equation579H0SelectedCloseProduct
              H0 H1 F hretained zH0 parameters.epsilon) ∂volume := by
      apply lintegral_congr
      intro zH0
      rw [ENNReal.ofReal_mul
        (equation579H0LocalAmbientSeriesRealCoefficient_nonnegative
          data H0 H0 (fun _ h ↦ h) H1 zH0)]
    _ ≤ _ :=
      lintegral_equation579H0LocalAmbientSeriesRealCoefficient_mul_selectedClose_le
        data hd H0 H1 F hretained hrho hcoverage

/-- Exact finite sum of the local pre-absorption branch integrals at one
literal `H0`.  The canonical retained equality remains a dependent filter. -/
noncomputable def equation579H0SelectedPreAbsorptionIntegralSum
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H0 : PaperLabelSubset s) : ℝ≥0∞ := by
  classical
  exact ∑ H1 : PaperLabelSubset s,
    ∑ F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)},
      if hretained :
          (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
            (equation579UnorderedPenroseSpecification H1) F = H0 then
        ∫⁻ zH0 : LabelConfiguration d H0.1,
          ENNReal.ofReal
            (equation579H0LocalAmbientSeriesRealCoefficient
                data H0 H0 (fun _ h ↦ h) H1 zH0 *
              equation579H0SelectedCloseProduct
                H0 H1 F hretained zH0 parameters.epsilon) ∂volume
      else 0

/-- The exact mixed coverage/local-mass power sum indexed by the same
retained branches.  No uniform exponent or output-count estimate is built
into this definition. -/
noncomputable def equation579H0SelectedPreAbsorptionMixedPowerSum
    {d s : ℕ} {parameters : Proposition325Parameters}
    (_data : Proposition325Dependencies d parameters)
    (H0 : PaperLabelSubset s) (rho : ℝ≥0∞) : ℝ≥0∞ := by
  classical
  exact ∑ H1 : PaperLabelSubset s,
    ∑ F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)},
      if (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
          (equation579UnorderedPenroseSpecification H1) F = H0 then
        ENNReal.ofReal
            (parameters.epsilon ^
              (initialLinkUpsilon d * (H1.1.card : ℝ))) *
          (rho * ((ENNReal.ofReal parameters.epsilon) ^ d *
            euclideanBallVolumeConstant d)) ^
            ((equation579UnorderedPenroseSpecification H1).selected
              F.1).card
      else 0

/-- Fixed-branch integration lifts through both literal finite sums without
any aggregate-to-termwise inference.  The result deliberately retains the
exact mixed power for every `H1` and certified output. -/
theorem equation579H0SelectedPreAbsorptionIntegralSum_le_mixedPowerSum
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (hd : 0 < d) (H0 : PaperLabelSubset s) {rho : ℝ≥0∞}
    (hrho : AESpatialDensityBound
      (fun w ↦ data.initialOneParticleDensity w) rho)
    (hcoverage : ∀ (H1 : PaperLabelSubset s)
        (hH1 : H1.1 ⊆ H0.1)
        (zH0 : LabelConfiguration d H0.1),
      grandCanonicalWeightedEquation579H0RestrictedCoverageSeries
          H0 H1 hH1 zH0 parameters.epsilon
            data.initialOneParticleDensity ≤
        ENNReal.ofReal
          (parameters.epsilon ^
            (initialLinkUpsilon d * (H1.1.card : ℝ)))) :
    equation579H0SelectedPreAbsorptionIntegralSum data H0 ≤
      equation579H0SelectedPreAbsorptionMixedPowerSum data H0 rho := by
  classical
  unfold equation579H0SelectedPreAbsorptionIntegralSum
    equation579H0SelectedPreAbsorptionMixedPowerSum
  apply Finset.sum_le_sum
  intro H1 _
  apply Finset.sum_le_sum
  intro F _
  by_cases hretained :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
        (equation579UnorderedPenroseSpecification H1) F = H0
  · simp only [hretained, dite_eq_left, ite_eq_left]
    apply
      lintegral_ofReal_equation579H0LocalAmbientSeriesRealCoefficient_mul_selectedClose_le
        data hd H0 H1 F hretained hrho
    intro zH0
    exact hcoverage H1
      (equation579H1_subset_H0_of_h0Candidate_eq H1 H0 F hretained) zH0
  · simp [hretained]

private theorem ofReal_abs_equation579H0FAZeroTensor_eq_productDensity
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (H0 : PaperLabelSubset s) (zH0 : LabelConfiguration d H0.1) :
    ENNReal.ofReal
        |∏ label : {label : ℕ // label ∈ H0.1},
          data.fA 0 (zH0 label)| =
      ∏ label : {label : ℕ // label ∈ H0.1},
        data.initialOneParticleDensity (zH0 label) := by
  classical
  rw [Finset.abs_prod,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  apply Finset.prod_congr rfl
  intro label _
  rw [abs_of_nonneg]
  · exact (initialOneParticleDensity_eq_ofReal_fA_zero
      h316 (zH0 label)).symm
  · rw [h316.1]
    exact data.initialOneParticleDensityReal_nonnegative _

/-- Equation (3.16) exposes the same fixed-branch estimate with the literal
real `f^A(0)` tensor on `H0`, before scalar absorption. -/
theorem
    lintegral_equation579H0FAZeroTensor_mul_coverage_mul_selectedClose_le
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (hd : 0 < d) (H0 H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)})
    (hretained :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
        (equation579UnorderedPenroseSpecification H1) F = H0)
    {rho : ℝ≥0∞}
    (hrho : AESpatialDensityBound
      (fun w ↦ data.initialOneParticleDensity w) rho)
    (hcoverage : ∀ zH0 : LabelConfiguration d H0.1,
      grandCanonicalWeightedEquation579H0RestrictedCoverageSeries
          H0 H1
            (equation579H1_subset_H0_of_h0Candidate_eq H1 H0 F hretained)
            zH0 parameters.epsilon data.initialOneParticleDensity ≤
        ENNReal.ofReal
          (parameters.epsilon ^
            (initialLinkUpsilon d * (H1.1.card : ℝ)))) :
    (∫⁻ zH0 : LabelConfiguration d H0.1,
        (ENNReal.ofReal
            |∏ label : {label : ℕ // label ∈ H0.1},
              data.fA 0 (zH0 label)| *
          grandCanonicalWeightedEquation579H0RestrictedCoverageSeries
            H0 H1
              (equation579H1_subset_H0_of_h0Candidate_eq
                H1 H0 F hretained)
              zH0 parameters.epsilon data.initialOneParticleDensity) *
          ENNReal.ofReal
            (equation579H0SelectedCloseProduct
              H0 H1 F hretained zH0 parameters.epsilon) ∂volume) ≤
      ENNReal.ofReal
          (parameters.epsilon ^
            (initialLinkUpsilon d * (H1.1.card : ℝ))) *
        (rho * ((ENNReal.ofReal parameters.epsilon) ^ d *
          euclideanBallVolumeConstant d)) ^
          ((equation579UnorderedPenroseSpecification H1).selected F.1).card := by
  let coveragePower : ℝ≥0∞ :=
    ENNReal.ofReal
      (parameters.epsilon ^
        (initialLinkUpsilon d * (H1.1.card : ℝ)))
  let selectedIntegrand : LabelConfiguration d H0.1 → ℝ≥0∞ :=
    fun zH0 ↦
      (∏ label : {label : ℕ // label ∈ H0.1},
        data.initialOneParticleDensity (zH0 label)) *
      ENNReal.ofReal
        (equation579H0SelectedCloseProduct
          H0 H1 F hretained zH0 parameters.epsilon)
  calc
    (∫⁻ zH0 : LabelConfiguration d H0.1,
        (ENNReal.ofReal
            |∏ label : {label : ℕ // label ∈ H0.1},
              data.fA 0 (zH0 label)| *
          grandCanonicalWeightedEquation579H0RestrictedCoverageSeries
            H0 H1
              (equation579H1_subset_H0_of_h0Candidate_eq
                H1 H0 F hretained)
              zH0 parameters.epsilon data.initialOneParticleDensity) *
          ENNReal.ofReal
            (equation579H0SelectedCloseProduct
              H0 H1 F hretained zH0 parameters.epsilon) ∂volume) =
      ∫⁻ zH0 : LabelConfiguration d H0.1,
        ((∏ label : {label : ℕ // label ∈ H0.1},
            data.initialOneParticleDensity (zH0 label)) *
          grandCanonicalWeightedEquation579H0RestrictedCoverageSeries
            H0 H1
              (equation579H1_subset_H0_of_h0Candidate_eq
                H1 H0 F hretained)
              zH0 parameters.epsilon data.initialOneParticleDensity) *
          ENNReal.ofReal
            (equation579H0SelectedCloseProduct
              H0 H1 F hretained zH0 parameters.epsilon) ∂volume := by
      apply lintegral_congr
      intro zH0
      rw [ofReal_abs_equation579H0FAZeroTensor_eq_productDensity h316]
    _ ≤ ∫⁻ zH0 : LabelConfiguration d H0.1,
        coveragePower * selectedIntegrand zH0 ∂volume := by
      apply lintegral_mono
      intro zH0
      have hpoint := hcoverage zH0
      unfold coveragePower selectedIntegrand
      calc
        ((∏ label : {label : ℕ // label ∈ H0.1},
              data.initialOneParticleDensity (zH0 label)) *
            grandCanonicalWeightedEquation579H0RestrictedCoverageSeries
              H0 H1
                (equation579H1_subset_H0_of_h0Candidate_eq
                  H1 H0 F hretained)
                zH0 parameters.epsilon data.initialOneParticleDensity) *
            ENNReal.ofReal
              (equation579H0SelectedCloseProduct
                H0 H1 F hretained zH0 parameters.epsilon) ≤
          ((∏ label : {label : ℕ // label ∈ H0.1},
              data.initialOneParticleDensity (zH0 label)) *
            ENNReal.ofReal
              (parameters.epsilon ^
                (initialLinkUpsilon d * (H1.1.card : ℝ)))) *
            ENNReal.ofReal
              (equation579H0SelectedCloseProduct
                H0 H1 F hretained zH0 parameters.epsilon) :=
          by
            simpa only [mul_comm, mul_left_comm, mul_assoc] using
              mul_le_mul_right (mul_le_mul_left hpoint
                (∏ label : {label : ℕ // label ∈ H0.1},
                  data.initialOneParticleDensity (zH0 label)))
                (ENNReal.ofReal
                  (equation579H0SelectedCloseProduct
                    H0 H1 F hretained zH0 parameters.epsilon))
        _ = _ := by ac_rfl
    _ = coveragePower *
        (∫⁻ zH0 : LabelConfiguration d H0.1,
          selectedIntegrand zH0 ∂volume) := by
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ coveragePower *
        (rho * ((ENNReal.ofReal parameters.epsilon) ^ d *
          euclideanBallVolumeConstant d)) ^
          ((equation579UnorderedPenroseSpecification H1).selected F.1).card := by
      apply mul_le_mul_right
      unfold selectedIntegrand
      exact lintegral_equation579H0SelectedCloseProduct_le
        data.initialOneParticleDensity.measurable_toFun
        data.initialOneParticleDensity.lintegral_eq_one hrho hd
          H0 H1 F hretained parameters.epsilon
    _ = _ := by rfl

#print axioms
  equation579H0LocalAmbientSeriesRealCoefficient_eq_fAZeroTensor_mul_coverageToReal
#print axioms
  lintegral_equation579H0LocalAmbientSeriesRealCoefficient_mul_selectedClose_le
#print axioms
  lintegral_ofReal_equation579H0LocalAmbientSeriesRealCoefficient_mul_selectedClose_le
#print axioms equation579H0SelectedPreAbsorptionIntegralSum
#print axioms equation579H0SelectedPreAbsorptionMixedPowerSum
#print axioms
  equation579H0SelectedPreAbsorptionIntegralSum_le_mixedPowerSum
#print axioms
  lintegral_equation579H0FAZeroTensor_mul_coverage_mul_selectedClose_le

end

end Boltzmann.Estimates
