module

public import Boltzmann.Estimates.Proposition518Equation579H0SelectedForestPreAbsorption
public import Boltzmann.Main.Proposition518Equation579H0RestrictedTensorMoleculeSpatialDensityLogRangeThreshold

/-!
# Fixed-scale selected-forest bounds before absorption

## Source map and scope

Equation (3.16), printed on page 34, identifies the time-zero one-particle
density.  The first theorem uses an explicit `Proposition325Equation316`
premise only to expose the literal real `f^A(0)` tensor.  The second theorem
stays in the corrected local-coefficient representation and therefore does
not require that premise.

Equations (5.79)--(5.80), printed on page 55, motivate the retained native
coverage power and the selected non-strict close product.  The imported
fixed-scale coverage theorem supplies one positive threshold, and this module
uses the same `parameters.epsilon` in the coverage coefficient, selected-close
factor, and closed-ball local-mass power.  The result is the two-factor bound
for one retained branch and its termwise lift through the literal finite
`H1` and certified-output sums toward equations (5.81)--(5.82), printed on
page 56.

The binders `d`, `L`, `rho`, `2 <= d`, and `rho != top` all occur before the
existential `epsilon0`.  Parameters, initial data, the logarithmic particle
range, retained carriers, and the supplied `AESpatialDensityBound` occur
later.  Thus the threshold is uniform in those later inputs but depends on
the fixed dimension, scale, and finite spatial-density bound.

## Representation boundary and nonclaims

The inherited coefficient specializes the tensor carrier to `H0`; this is a
Lean implementation choice, not an identification of the paper's
unsubscripted `H` with `H0`.  The logarithmic-range theorem supplies the
coverage premise but does not construct `rho` or the spatial-density bound.

The conclusions retain the separate coverage exponent indexed by `|H1|` and
the selected-edge local-mass exponent.  No uniform exponent, certified-output
count, scalar absorption, or epsilon rate is proved.  The aggregate is a sum
of individual `lintegral` values: no complete-integrand measurability or
integrability and no sum-integral interchange is asserted.  This module does
not prove full equation (5.79), printed equation (5.81), complete equation
(5.82), Proposition 5.18, a zero-time estimate, or Theorem 1.
-/

@[expose] public section

namespace Boltzmann.Main

open Boltzmann.Combinatorics Boltzmann.Estimates Boltzmann.Molecule
  Boltzmann.Statistical MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false
set_option warningAsError true

/-- The committed logarithmic-range coverage threshold and the selected
forest local-mass theorem give the two-factor pre-absorption bound for every
fixed retained branch. -/
theorem
    exists_pos_lintegral_equation579H0FAZeroTensor_mul_coverage_mul_selectedClose_le_fixedScales
    (d L : ℕ) (rho : ℝ≥0∞)
    (hd : 2 ≤ d) (hrho_top : rho ≠ ⊤) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters),
        parameters.DimensionCompatible d → parameters.L = L →
        parameters.epsilon ≤ epsilon0 →
        ∀ (data : Proposition325Dependencies d parameters)
          (classes : Proposition325ClassEnumerations parameters)
          (integrals : Proposition325IntegralRealizations d parameters
            data.fA classes),
          Proposition325Equation316 data classes integrals →
          ∀ {s : ℕ},
            (s : ℝ) ≤ |Real.log parameters.epsilon| →
            ∀ (H0 H1 : PaperLabelSubset s)
              (F : {output : Equation579UnorderedPenroseForest H1 //
                output ∈
                  (equation579UnorderedPenroseSpecification H1).range
                    (equation579UnorderedPenrosePossibleEdges H1)})
              (hretained :
                (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
                    (equation579UnorderedPenroseSpecification H1) F = H0),
              AESpatialDensityBound
                  (fun w ↦ data.initialOneParticleDensity w) rho →
                (∫⁻ zH0 : LabelConfiguration d H0.1,
                    (ENNReal.ofReal
                        |∏ label : {label : ℕ // label ∈ H0.1},
                          data.fA 0 (zH0 label)| *
                      grandCanonicalWeightedEquation579H0RestrictedCoverageSeries
                        H0 H1
                          (equation579H1_subset_H0_of_h0Candidate_eq
                            H1 H0 F hretained)
                          zH0 parameters.epsilon
                            data.initialOneParticleDensity) *
                      ENNReal.ofReal
                        (equation579H0SelectedCloseProduct
                          H0 H1 F hretained zH0 parameters.epsilon) ∂volume) ≤
                  ENNReal.ofReal
                      (parameters.epsilon ^
                        (initialLinkUpsilon d * (H1.1.card : ℝ))) *
                    (rho * ((ENNReal.ofReal parameters.epsilon) ^ d *
                      euclideanBallVolumeConstant d)) ^
                      ((equation579UnorderedPenroseSpecification H1).selected
                        F.1).card := by
  obtain ⟨epsilon0, hepsilon0, hcoverage⟩ :=
    exists_pos_grandCanonicalWeightedEquation579H0RestrictedCoverageSeries_le_rpow_of_aeSpatialDensityBound_of_cast_le_log_fixedScales
      d L rho hd hrho_top
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro parameters hdimension hL hepsilon data classes integrals h316 s hslog
    H0 H1 F hretained hrho
  apply
    lintegral_equation579H0FAZeroTensor_mul_coverage_mul_selectedClose_le
      h316 (by omega) H0 H1 F hretained hrho
  intro zH0
  exact hcoverage parameters hdimension hL hepsilon data hslog H0 H1
    (equation579H1_subset_H0_of_h0Candidate_eq H1 H0 F hretained) zH0 hrho

/-- The same logarithmic-range threshold lifts the exact fixed-branch bounds
through the literal finite `H1` and certified-output sums.  The conclusion
retains the mixed branchwise exponents and makes no uniform-rate claim. -/
theorem
    exists_pos_equation579H0SelectedPreAbsorptionIntegralSum_le_mixedPowerSum_fixedScales
    (d L : ℕ) (rho : ℝ≥0∞)
    (hd : 2 ≤ d) (hrho_top : rho ≠ ⊤) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters),
        parameters.DimensionCompatible d → parameters.L = L →
        parameters.epsilon ≤ epsilon0 →
        ∀ (data : Proposition325Dependencies d parameters) {s : ℕ},
          (s : ℝ) ≤ |Real.log parameters.epsilon| →
          ∀ H0 : PaperLabelSubset s,
            AESpatialDensityBound
                (fun w ↦ data.initialOneParticleDensity w) rho →
              equation579H0SelectedPreAbsorptionIntegralSum data H0 ≤
                equation579H0SelectedPreAbsorptionMixedPowerSum
                  data H0 rho := by
  obtain ⟨epsilon0, hepsilon0, hcoverage⟩ :=
    exists_pos_grandCanonicalWeightedEquation579H0RestrictedCoverageSeries_le_rpow_of_aeSpatialDensityBound_of_cast_le_log_fixedScales
      d L rho hd hrho_top
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro parameters hdimension hL hepsilon data s hslog H0 hrho
  apply equation579H0SelectedPreAbsorptionIntegralSum_le_mixedPowerSum
    data (by omega) H0 hrho
  intro H1 hH1 zH0
  exact hcoverage parameters hdimension hL hepsilon data hslog
    H0 H1 hH1 zH0 hrho

#print axioms
  exists_pos_lintegral_equation579H0FAZeroTensor_mul_coverage_mul_selectedClose_le_fixedScales
#print axioms
  exists_pos_equation579H0SelectedPreAbsorptionIntegralSum_le_mixedPowerSum_fixedScales

end

end Boltzmann.Main
