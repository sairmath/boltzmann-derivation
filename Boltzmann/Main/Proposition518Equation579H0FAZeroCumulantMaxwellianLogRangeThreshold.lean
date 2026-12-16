module

public import Boltzmann.Main.Proposition518Equation579ConcreteTensorMoleculeMaxwellianEndpointForestLogRangeThreshold
public import Boltzmann.Main.Proposition518Equation579H0FAZeroCumulantMagnitudeConsumer

/-!
# Maxwellian canonical-`H0` actual-cumulant log-range threshold

## Source map

The paper solution and its time-zero identity come from the Boltzmann equation
(1.13), while the Maxwellian essential-supremum estimate is equation (1.16)
on printed page 6.  Velocity integration turns that estimate into the finite
spatial-density constant

```text
ENNReal.ofReal A * gaussianMass (2 * beta) d.
```

Proposition 3.25, equation (3.16) on printed page 34, identifies the retained
initial tensor with literal `f^A(0)`.  Equations (5.79)--(5.82) on printed
pages 55--56 motivate the canonical-`H0` filtered series, the actual-cumulant
representation boundary, and the complete molecule initial-link majorant.

## Dependency order and result

Only `d`, `L`, `beta`, `A`, `2 <= d`, and `0 < beta` precede the positive
epsilon threshold.  The final time and its nonnegativity, compatible parameter
record, dependency record, equation-(3.16) realization, time-dependent
density, paper solution, Maxwellian estimate, logarithmic particle sector,
represented nonempty target `H0`, and dependent bottom-forest sources all
remain later.  In particular, the same threshold is uniform in `T`, the
solution, and every later representation and source choice.

The one-target representation already contains `H0.1.Nonempty`.  Its label
membership proves `1 <= s` internally, so the one-target wrapper does not
expose that redundant sector premise.  Its conclusion is the inherited
almost-everywhere bound for the actual restricted initial cumulant by the
literal real `f^A(0)` tensor times the finite sum of converted complete
molecule factors.

The all-target interface requests representations and source branches only
for nonempty `H0`.  It extends their majorant by the irrelevant value zero at
the empty subset, then supplies every termwise bound to the generic layer-zero
consumer.  The resulting terminal theorem derives the particle cap from the
logarithmic range and bounds the genuine generated zero-time correlation error
by the integral of the finite nonempty-target majorant sum plus the literal
product mass outside the hard-core domain.  The generic-majorant integral may
equal infinity.
Probability normalization makes the excluded-overlap mass finite and at most
one, but this module proves no epsilon-small rate for it.

## Nonclaims

This module constructs neither the paper solution nor its Maxwellian bound,
equation-(3.16) data, the one-target cumulant representation, or any
bottom-forest source.  It uses no `LatticeBallsCover`, `B0`, gradient premise,
or concrete Main initial-data assumption.  It does not prove the supplied
all-nonempty-target representation or source family, bound the generic
majorant integral, give an epsilon-small excluded-overlap estimate, validate
printed equation (5.81), prove complete equation (5.82), Proposition 5.18,
the zero-time epsilon rate, or Theorem 1.
-/

@[expose] public section

namespace Boltzmann.Main

open Boltzmann.Combinatorics Boltzmann.Estimates Boltzmann.Kinetic
  Boltzmann.Molecule Boltzmann.Statistical MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false
set_option warningAsError true

/-- Dependent bottom-forest source data for every nonempty target `H0` in one
fixed particle sector. -/
abbrev Equation579NonemptyH0BottomForestSourceFamily
    (d s : ℕ) :=
  (H0 : PaperLabelSubset s) → H0.1.Nonempty →
    (H1 : PaperLabelSubset s) →
      (F : {output : Equation579UnorderedPenroseForest H1 //
        output ∈ (equation579UnorderedPenroseSpecification H1).range
          (equation579UnorderedPenrosePossibleEdges H1)}) →
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
          (equation579UnorderedPenroseSpecification H1) F = H0 →
        Equation579RetainedMoleculeBottomForestSource (d := d) H1 F

/-- The literal `f^A(0)` molecule majorant supplied by the nonempty-target
source family.  Its empty value is irrelevant to the generic consumer, whose
finite sum is filtered to nonempty targets. -/
noncomputable def equation579AllH0FAZeroCumulantMoleculeMajorant
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (sources : Equation579NonemptyH0BottomForestSourceFamily d s)
    (H0 : PaperLabelSubset s) (z : PaperConfiguration d s) : ℝ :=
  if hH0 : H0.1.Nonempty then
    equation579H0FAZeroCumulantMoleculeMajorant data H0
      (sources H0 hH0) z
  else 0

/-- A later paper solution and Maxwellian essential-supremum estimate eliminate
the primitive spatial-density premise from the canonical-`H0` actual-cumulant
threshold, uniformly in the final time and all later source data. -/
theorem
    exists_pos_abs_cumulant_ae_le_H0FAZeroTensorMoleculeMajorant_of_paperSolution_maxwellianEssSupBound_of_cast_le_log_fixedScales
    (d L : ℕ) (beta A : ℝ)
    (hd : 2 ≤ d) (hbeta : 0 < beta) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (T : ℝ), 0 ≤ T →
        ∀ (parameters : Proposition325Parameters),
          parameters.DimensionCompatible d → parameters.L = L →
          parameters.epsilon ≤ epsilon0 →
          ∀ (data : Proposition325Dependencies d parameters)
            (classes : Proposition325ClassEnumerations parameters)
            (integrals : Proposition325IntegralRealizations d parameters
              data.fA classes),
            Proposition325Equation316 data classes integrals →
            ∀ (f : TimeDependentDensity d),
              PaperBoltzmannSolution T
                  (fun w ↦ data.initialOneParticleDensity w) f →
              maxwellianEssSupBound beta A f T →
              ∀ {s : ℕ},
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
                    ∀ᵐ z : PaperConfiguration d s ∂volume,
                      |data.cumulant H0.1 0
                          (restrictPaperConfiguration H0 z)| ≤
                        equation579H0FAZeroCumulantMoleculeMajorant
                          data H0 sources z := by
  have htwoBeta : 0 < 2 * beta := mul_pos (by norm_num) hbeta
  have hrho_top :
      ENNReal.ofReal A * gaussianMass (2 * beta) d ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (gaussianMass_ne_top htwoBeta d)
  obtain ⟨epsilon0, hepsilon0, hconsumer⟩ :=
    exists_pos_abs_cumulant_ae_le_H0FAZeroTensorMoleculeMajorant
      d L (ENNReal.ofReal A * gaussianMass (2 * beta) d) hd hrho_top
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro T hT parameters hdimension hL hepsilon data classes integrals h316
    f solution hmax s hslog H0 hrepresentation sources
  have hs1 : 1 ≤ s := by
    obtain ⟨label, hlabel⟩ := hrepresentation.1
    have hlabelPaper : label ∈ paperParticleLabelSet s :=
      (Finset.mem_powerset.mp H0.2) hlabel
    rw [paperParticleLabelSet] at hlabelPaper
    exact (Finset.mem_Icc.mp hlabelPaper).1.trans
      (Finset.mem_Icc.mp hlabelPaper).2
  exact hconsumer parameters hdimension hL hepsilon data classes integrals
    h316 hs1 hslog H0 hrepresentation sources
      (aeSpatialDensityBound_initial_of_paperSolution_maxwellianEssSupBound
        hT data.initialOneParticleDensity solution hmax)

/-- Supplied representations and bottom-forest sources for every nonempty
target turn the same uniform Maxwellian threshold into the exact generated
zero-time correlation-error bound.  The right side retains the generic
majorant integral and excluded-overlap mass without an epsilon rate. -/
theorem
    exists_pos_correlationErrorL1_zero_le_allH0FAZeroCumulantMoleculeMajorantIntegral_add_excludedOverlap_of_paperSolution_maxwellianEssSupBound_of_cast_le_log_fixedScales
    (d L : ℕ) (beta A : ℝ)
    (hd : 2 ≤ d) (hbeta : 0 < beta) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (T : ℝ), 0 ≤ T →
        ∀ (parameters : Proposition325Parameters),
          parameters.DimensionCompatible d → parameters.L = L →
          parameters.epsilon ≤ epsilon0 →
          ∀ (data : Proposition325Dependencies d parameters)
            (classes : Proposition325ClassEnumerations parameters)
            (integrals : Proposition325IntegralRealizations d parameters
              data.fA classes),
            Proposition325Equation316 data classes integrals →
            ∀ (initial : Proposition325InitialLaw d parameters)
              (originalFlow : Proposition325OriginalFlowRealization d),
              data.MatchesInitialLaw initial →
              data.MatchesOriginalFlow initial originalFlow →
              Proposition325Equation315 data →
              Proposition325Equation318 data classes integrals →
              Proposition325LayerZeroTruncationMatch data →
              Proposition325EmptyCumulant data →
              ∀ (f : TimeDependentDensity d),
                PaperBoltzmannSolution T
                    (fun w ↦ data.initialOneParticleDensity w) f →
                maxwellianEssSupBound beta A f T →
                ∀ {s : ℕ}, 1 ≤ s →
                  (s : ℝ) ≤ |Real.log parameters.epsilon| →
                  (∀ (H0 : PaperLabelSubset s), H0.1.Nonempty →
                    Proposition518Equation579H0TensorAmbientSeriesCumulantRepresentationAt
                      data H0) →
                  ∀ (sources :
                    Equation579NonemptyH0BottomForestSourceFamily d s),
                    correlationErrorL1 parameters.epsilon
                        (originalGrandCanonicalEvolution
                          originalFlow.regularity
                          originalFlow.dimension_at_least_two
                          parameters.epsilon_positive
                          initial.oneParticleDensity)
                        s 0 initial.oneParticleDensity ≤
                      (∫⁻ z : PaperConfiguration d s,
                        ENNReal.ofReal
                          (proposition518LayerZeroNonemptyCumulantMajorant data
                            (equation579AllH0FAZeroCumulantMoleculeMajorant
                              data sources) z) ∂volume) +
                        ∫⁻ z in
                            (Boltzmann.nonoverlapSet d s
                              parameters.epsilon)ᶜ,
                          productDensity initial.oneParticleDensity z
                            ∂volume := by
  obtain ⟨epsilon0, hepsilon0, hcumulant⟩ :=
    exists_pos_abs_cumulant_ae_le_H0FAZeroTensorMoleculeMajorant_of_paperSolution_maxwellianEssSupBound_of_cast_le_log_fixedScales
      d L beta A hd hbeta
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro T hT parameters hdimension hL hepsilon data classes integrals h316
    initial originalFlow hinitial hflow h315 h318 hzero hEmpty f solution hmax
    s hs1 hslog representations sources
  have hsA : s ≤ parameters.A 0 :=
    ((parameters.A_terminal_spec s).2 hslog).trans
      (A_terminal_le_A_zero parameters hdimension (by omega))
  have hall : ∀ (H0 : PaperLabelSubset s), H0.1.Nonempty →
      ∀ᵐ z : PaperConfiguration d s ∂volume,
        |data.cumulant H0.1 0 (restrictPaperConfiguration H0 z)| ≤
          equation579AllH0FAZeroCumulantMoleculeMajorant
            data sources H0 z := by
    intro H0 hH0
    have hbound := hcumulant T hT parameters hdimension hL hepsilon data
      classes integrals h316 f solution hmax hslog H0
        (representations H0 hH0) (sources H0 hH0)
    simpa [equation579AllH0FAZeroCumulantMoleculeMajorant, hH0]
      using hbound
  exact correlationErrorL1_zero_le_H0MajorantIntegral_add_excludedOverlap
    hinitial hflow h315 h318 hzero hEmpty h316 hs1 hsA
      (equation579AllH0FAZeroCumulantMoleculeMajorant data sources) hall

end

end Boltzmann.Main
