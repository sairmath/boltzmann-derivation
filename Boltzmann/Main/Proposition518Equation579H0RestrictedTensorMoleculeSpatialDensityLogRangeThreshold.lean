module

public import Boltzmann.Estimates.Proposition518Equation579H0RestrictedCoverageCandidateBridge
public import Boltzmann.Estimates.Proposition518Equation579RetainedMoleculeFamilyReduction
public import Boltzmann.Estimates.Proposition518InitialCapRange
public import Boltzmann.Main.Proposition518Equation582CorrectedCandidateSpatialDensityAllSubsets

/-!
# Spatial-density/log-range canonical-`H0` molecule threshold

## Source map

The logarithmic range in equation (1.32) on printed page 14 puts every
retained subset of the literal carrier below the layer-zero particle cap.
The corrected canonical-`H0` contribution in equation (5.79) and the
retained-tail candidate in equation (5.80), both on printed page 55, are
connected by the explicit local-to-full configuration bridge.  The
all-subsets Main threshold then applies the conservative corrected auxiliary
route around printed equation (5.81) and the factorial-tail estimate
associated with equation (5.82) on printed page 56.

For fixed `d`, `L`, and finite primitive spatial-density constant `rho`, one
positive threshold works for every later compatible parameter record,
dependency record, particle count in the displayed logarithmic range,
literal `H1 subset H0`, and local `H0` configuration.  The first theorem
therefore discharges the native restricted-coverage premise with the same
`parameters.epsilon`.  Empty and singleton `H1`, including the outer
particle-number sector `n = 0`, retain their literal behavior.

The second theorem supplies that family of coverage bounds to the
tensor-retaining canonical-`H0` aggregate.  It keeps independent `H subset
H0`, the native initial-density tensor, and every caller-supplied exact
retained-molecule branch.  The third theorem exposes the same conclusion
from source-facing molecule data: its branches contain the Definition
3.20(1c) bottom initial-link forest on printed page 31 and are converted by
the committed family reduction before the aggregate is applied.

## Nonclaims

The explicit zero extension is only a representation section of the
restriction map, not an equivalence, a unique extension, or a physical
far-particle construction.  No local series is compared with the smaller
ambient external series, and no known ambient-to-local inequality is
reversed.  The supplied `AESpatialDensityBound` and its finite constant are
not derived from a `Bol`/`B0` estimate.  No parameter record, dependency
record, or bottom-forest source is constructed, and every exact family or
source branch remains caller supplied; the third theorem only applies the
committed deterministic conversion from those sources to retained terms.

This module does not validate printed equation (5.81), identify the retained
tensor with the printed `f^A(0)` tensor through equation (3.16), bound that
tensor by one, choose the paper's `H`, `H0`, `H1`, `L1`, or `L2`, identify
the certified Penrose range with all forests, or prove a full signed equation
(5.79), complete displayed bound (5.82), cumulant representation,
Proposition 5.18, missing `B0` estimate, zero-time bound, or Theorem 1.
-/

@[expose] public section

namespace Boltzmann.Main

open Boltzmann.Combinatorics Boltzmann.Estimates Boltzmann.Molecule
  Boltzmann.Statistical MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false
set_option warningAsError true

/-- The all-subsets spatial-density candidate threshold and the source
logarithmic range bound the local native `H0`-restricted coverage series at
every explicit extension. -/
theorem
    exists_pos_grandCanonicalWeightedEquation579H0RestrictedCoverageSeries_le_rpow_of_aeSpatialDensityBound_of_cast_le_log_fixedScales
    (d L : ℕ) (rho : ℝ≥0∞)
    (hd : 2 ≤ d) (hrho_top : rho ≠ ⊤) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters),
        parameters.DimensionCompatible d → parameters.L = L →
        parameters.epsilon ≤ epsilon0 →
        ∀ (data : Proposition325Dependencies d parameters) {s : ℕ},
          (s : ℝ) ≤ |Real.log parameters.epsilon| →
          ∀ (H0 H1 : PaperLabelSubset s) (hH1 : H1.1 ⊆ H0.1)
            (zH0 : LabelConfiguration d H0.1),
            AESpatialDensityBound
                (fun w ↦ data.initialOneParticleDensity w) rho →
              grandCanonicalWeightedEquation579H0RestrictedCoverageSeries
                  H0 H1 hH1 zH0 parameters.epsilon
                    data.initialOneParticleDensity ≤
                ENNReal.ofReal
                  (parameters.epsilon ^
                    (initialLinkUpsilon d * (H1.1.card : ℝ))) := by
  obtain ⟨epsilon0, hepsilon0, hcandidate⟩ :=
    exists_pos_grandCanonicalWeightedEquation580PaperCandidateSeries_le_rpow_of_aeSpatialDensityBound_fixedScales
      d L rho hd hrho_top
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro parameters hdimension hL hepsilon data s hslog H0 H1 hH1 zH0
    hrho
  exact
    (grandCanonicalWeightedEquation579H0RestrictedCoverageSeries_le_equation580PaperCandidateSeries
      (by omega) H0 H1 hH1 zH0 parameters.epsilon_positive
        data.initialOneParticleDensity).trans
      (hcandidate parameters hdimension hL hepsilon H1
        (paperLabelSubset_card_le_A_zero_of_cast_le_log parameters
          hdimension (by omega) H1 hslog)
        (equation579H0PaperConfigurationExtension H0 zH0)
        data.initialOneParticleDensity hrho)

/-- The same threshold discharges the complete family of local native
coverage premises for the tensor-retaining canonical-`H0` molecule
aggregate. -/
theorem
    exists_pos_abs_equation579H0FilteredAmbientSeriesSum_ae_le_tensor_mul_retainedMoleculeSum_of_aeSpatialDensityBound_of_cast_le_log_fixedScales
    (d L : ℕ) (rho : ℝ≥0∞)
    (hd : 2 ≤ d) (hrho_top : rho ≠ ⊤) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters),
        parameters.DimensionCompatible d → parameters.L = L →
        parameters.epsilon ≤ epsilon0 →
        ∀ (data : Proposition325Dependencies d parameters) {s : ℕ},
          (s : ℝ) ≤ |Real.log parameters.epsilon| →
          ∀ (H H0 : PaperLabelSubset s) (hH : H.1 ⊆ H0.1)
            (family : (H1 : PaperLabelSubset s) →
              (F : {output : Equation579UnorderedPenroseForest H1 //
                output ∈
                  (equation579UnorderedPenroseSpecification H1).range
                    (equation579UnorderedPenrosePossibleEdges H1)}) →
              (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
                  (equation579UnorderedPenroseSpecification H1) F = H0 →
                Equation579RetainedMoleculeTerm (d := d) H1 F),
            AESpatialDensityBound
                (fun w ↦ data.initialOneParticleDensity w) rho →
              ∀ᵐ z : PaperConfiguration d s ∂volume,
                |equation579H0FilteredAmbientSeriesSum data H H0 z| ≤
                  equation579H0TensorMoleculeInitialLinkFactorSum
                    data H H0 hH family z := by
  obtain ⟨epsilon0, hepsilon0, hcoverage⟩ :=
    exists_pos_grandCanonicalWeightedEquation579H0RestrictedCoverageSeries_le_rpow_of_aeSpatialDensityBound_of_cast_le_log_fixedScales
      d L rho hd hrho_top
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro parameters hdimension hL hepsilon data s hslog H H0 hH family hrho
  apply
    abs_equation579H0FilteredAmbientSeriesSum_ae_le_tensor_mul_retainedMoleculeSum_of_coverage
      data H H0 hH family
  intro H1 hH1 zH0
  exact hcoverage parameters hdimension hL hepsilon data hslog
    H0 H1 hH1 zH0 hrho

/-- The same threshold closes the tensor-retaining aggregate from dependent
source-facing branches carrying the Definition-3.20 bottom forest. -/
theorem
    exists_pos_abs_equation579H0FilteredAmbientSeriesSum_ae_le_tensor_mul_retainedMoleculeSum_of_bottomForestSources_of_aeSpatialDensityBound_of_cast_le_log_fixedScales
    (d L : ℕ) (rho : ℝ≥0∞)
    (hd : 2 ≤ d) (hrho_top : rho ≠ ⊤) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters),
        parameters.DimensionCompatible d → parameters.L = L →
        parameters.epsilon ≤ epsilon0 →
        ∀ (data : Proposition325Dependencies d parameters) {s : ℕ},
          (s : ℝ) ≤ |Real.log parameters.epsilon| →
          ∀ (H H0 : PaperLabelSubset s) (hH : H.1 ⊆ H0.1)
            (sources : (H1 : PaperLabelSubset s) →
              (F : {output : Equation579UnorderedPenroseForest H1 //
                output ∈
                  (equation579UnorderedPenroseSpecification H1).range
                    (equation579UnorderedPenrosePossibleEdges H1)}) →
              (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
                  (equation579UnorderedPenroseSpecification H1) F = H0 →
                Equation579RetainedMoleculeBottomForestSource (d := d) H1 F),
            AESpatialDensityBound
                (fun w ↦ data.initialOneParticleDensity w) rho →
              ∀ᵐ z : PaperConfiguration d s ∂volume,
                |equation579H0FilteredAmbientSeriesSum data H H0 z| ≤
                  equation579H0TensorMoleculeInitialLinkFactorSum
                    data H H0 hH
                      (fun H1 F hH0 ↦
                        equation579RetainedMoleculeTerm_of_bottomForestSource
                          (sources H1 F hH0)) z := by
  obtain ⟨epsilon0, hepsilon0, hcoverage⟩ :=
    exists_pos_grandCanonicalWeightedEquation579H0RestrictedCoverageSeries_le_rpow_of_aeSpatialDensityBound_of_cast_le_log_fixedScales
      d L rho hd hrho_top
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro parameters hdimension hL hepsilon data s hslog H H0 hH sources hrho
  apply
    abs_equation579H0FilteredAmbientSeriesSum_ae_le_tensor_mul_retainedMoleculeSum_of_bottomForestSources_of_coverage
      data H H0 hH sources
  intro H1 hH1 zH0
  exact hcoverage parameters hdimension hL hepsilon data hslog
    H0 H1 hH1 zH0 hrho

end

end Boltzmann.Main
