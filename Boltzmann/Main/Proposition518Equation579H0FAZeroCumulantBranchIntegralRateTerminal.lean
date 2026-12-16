module

public import Boltzmann.Main.Proposition518Equation579H0FAZeroCumulantBranchIntegralRateConsumer
public import Boltzmann.Main.Proposition518Equation579H0FAZeroCumulantMaxwellianExcludedOverlapLogRate
public import Boltzmann.Main.Proposition518Equation579H0TensorAmbientSeriesCumulantRepresentationBridge
public import Boltzmann.Estimates.PageSixtyTwoFinalRateAbsorption

/-!
# Termwise-certified canonical-`H0` zero-time rate terminal

## Source map

Proposition 3.25, equations (3.15)--(3.16) on printed page 34 provide the
layer-zero cumulant expansion and identify `f^A(0)` with the normalized
initial one-particle density.  Proposition 5.18, equations (5.71)--(5.72) on
printed page 54 give the target branch majorant and complete initial-link
factors.  Equations (5.77)--(5.79) on printed page 55 motivate the literal
retained carrier `H1`, certified Penrose output `F`, and canonical
nonempty-target representation.  Equations (5.81)--(5.82) on printed page 56
motivate the supplied termwise integral certificate and finite bound-sum
power estimate.  Step 5 on printed page 62 supplies the independent
excluded-overlap power.

The first theorem composes three exact interfaces.  For every nonempty target,
the caller supplies its actual-cumulant representation and bottom-forest
source branches.  A termwise certificate supplies almost-everywhere
measurability and a branch integral bound, while a separate finite bound-sum
premise supplies `epsilon ^ sourceRate`.  The excluded-overlap endpoint
supplies `epsilon ^ overlapRate`.  Strict inequalities from `targetRate`
to both exponents allow their two powers to be absorbed into
`epsilon ^ targetRate` after one uniform positive threshold.  The same
`parameters.epsilon` occurs in the representation, source integrands,
certificate estimate, overlap bound, and conclusion.

The second theorem replaces only the current-sector family of nonempty-target
representations by one supplied global canonical concrete-signed predicate.
That predicate is placed after the paper solution and Maxwellian estimate but
before the sector binder because it quantifies over every admissible sector
and target, including the empty target.  The logarithmic sector cap derives
`s <= parameters.A 0`, and the explicit representation bridge then supplies
the exact nonempty family.  The inherited `1 <= s` premise is retained.

## Scope boundary

The conclusions are decaying epsilon rates only when the caller additionally
chooses `0 < targetRate`; positivity is not needed for either proved
inequality and is therefore not added as a premise.  The representation
family or stronger global representation, source family, termwise
certificate, and finite bound-sum power estimate all remain supplied.  The
global predicate is not proved inhabited.

No termwise fact is inferred from an aggregate identity.  In particular, this
module does not establish the local-mass estimate or combinatorial summation
of equation (5.81), complete equation (5.82), Proposition 5.18, or Theorem 1.
It gives only the stated conditional generated zero-time endpoint.
-/

@[expose] public section

namespace Boltzmann.Main

open Boltzmann.Combinatorics Boltzmann.Estimates Boltzmann.Kinetic
  Boltzmann.Molecule Boltzmann.Statistical MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false
set_option warningAsError true

/-- Conditional generated zero-time power bound obtained only after the
explicit termwise branch certificate, its finite bound-sum power estimate,
and the independent excluded-overlap rate are supplied.  The conclusion is
a decaying rate only when the caller additionally has `0 < targetRate`;
that condition is not needed for this inequality. -/
theorem
    exists_pos_correlationErrorL1_zero_le_rpow_of_retainedBranchCertificate_of_paperSolution_maxwellianEssSupBound_of_cast_le_log_fixedScales
    (d L : ℕ) (beta A sourceRate overlapRate targetRate : ℝ)
    (hd : 2 ≤ d) (hbeta : 0 < beta)
    (hoverlap : overlapRate < (d : ℝ))
    (hsource : targetRate < sourceRate)
    (htargetOverlap : targetRate < overlapRate) :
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
                    Equation579NonemptyH0BottomForestSourceFamily d s)
                    (certificate :
                      Equation579RetainedBranchIntegralCertificate
                        data sources),
                    equation579RetainedBranchBoundSum certificate ≤
                        ENNReal.ofReal
                          (parameters.epsilon ^ sourceRate) →
                      correlationErrorL1 parameters.epsilon
                          (originalGrandCanonicalEvolution
                            originalFlow.regularity
                            originalFlow.dimension_at_least_two
                            parameters.epsilon_positive
                            initial.oneParticleDensity)
                          s 0 initial.oneParticleDensity ≤
                        ENNReal.ofReal
                          (parameters.epsilon ^ targetRate) := by
  obtain ⟨epsilonBase, hepsilonBase, hbase⟩ :=
    exists_pos_correlationErrorL1_zero_le_allH0FAZeroCumulantMoleculeMajorantIntegral_add_rpow_of_paperSolution_maxwellianEssSupBound_of_cast_le_log_fixedScales
      d L beta A overlapRate hd hbeta hoverlap
  let rates : Fin 2 → ℝ := ![sourceRate, overlapRate]
  have hrates : ∀ i : Fin 2, targetRate < rates i := by
    intro i
    fin_cases i <;> simp [rates, hsource, htargetOverlap]
  obtain ⟨epsilonSum, hepsilonSum, hsum⟩ :=
    exists_pos_finset_sum_ofReal_rpow_le_ofReal_rpow
      Finset.univ rates targetRate (fun i _ ↦ hrates i)
  let epsilon0 : ℝ := min epsilonBase epsilonSum
  have hepsilon0 : 0 < epsilon0 := lt_min hepsilonBase hepsilonSum
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro T hT parameters hdimension hL hepsilon data classes integrals h316
    initial originalFlow hinitial hflow h315 h318 hzero hEmpty f solution hmax
    s hs1 hslog representations sources certificate hboundSum
  have hzeroTime :=
    hbase T hT parameters hdimension hL
      (hepsilon.trans (min_le_left _ _)) data classes integrals h316 initial
      originalFlow hinitial hflow h315 h318 hzero hEmpty f solution hmax hs1
      hslog representations sources
  have hmajorant :=
    lintegral_layerZeroMajorant_le_rpow_of_retainedBranchCertificate
      h316 sources certificate sourceRate hboundSum
  have hpowers :
      ENNReal.ofReal (parameters.epsilon ^ sourceRate) +
          ENNReal.ofReal (parameters.epsilon ^ overlapRate) ≤
        ENNReal.ofReal (parameters.epsilon ^ targetRate) := by
    simpa [rates, Fin.sum_univ_succ] using
      hsum parameters.epsilon parameters.epsilon_positive
        (hepsilon.trans (min_le_right _ _))
  exact hzeroTime.trans ((add_le_add hmajorant le_rfl).trans hpowers)

/-- Replace the current-sector nonempty representation family by one supplied
stronger global canonical concrete-signed representation.  The power bound
has the same conditional decay interpretation as the base theorem. -/
theorem
    exists_pos_correlationErrorL1_zero_le_rpow_of_retainedBranchCertificate_of_concreteSigned_of_paperSolution_maxwellianEssSupBound_of_cast_le_log_fixedScales
    (d L : ℕ) (beta A sourceRate overlapRate targetRate : ℝ)
    (hd : 2 ≤ d) (hbeta : 0 < beta)
    (hoverlap : overlapRate < (d : ℝ))
    (hsource : targetRate < sourceRate)
    (htargetOverlap : targetRate < overlapRate) :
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
                Proposition518Equation579ConcreteSignedCumulantRepresentation
                  data
                    (fun _s H0 H1 _F z ↦
                      equation579AmbientSeriesRealCoefficient
                        data H0 H1 z) →
                ∀ {s : ℕ}, 1 ≤ s →
                  (s : ℝ) ≤ |Real.log parameters.epsilon| →
                  ∀ (sources :
                    Equation579NonemptyH0BottomForestSourceFamily d s)
                    (certificate :
                      Equation579RetainedBranchIntegralCertificate
                        data sources),
                    equation579RetainedBranchBoundSum certificate ≤
                        ENNReal.ofReal
                          (parameters.epsilon ^ sourceRate) →
                      correlationErrorL1 parameters.epsilon
                          (originalGrandCanonicalEvolution
                            originalFlow.regularity
                            originalFlow.dimension_at_least_two
                            parameters.epsilon_positive
                            initial.oneParticleDensity)
                          s 0 initial.oneParticleDensity ≤
                        ENNReal.ofReal
                          (parameters.epsilon ^ targetRate) := by
  obtain ⟨epsilon0, hepsilon0, hterminal⟩ :=
    exists_pos_correlationErrorL1_zero_le_rpow_of_retainedBranchCertificate_of_paperSolution_maxwellianEssSupBound_of_cast_le_log_fixedScales
      d L beta A sourceRate overlapRate targetRate hd hbeta hoverlap hsource
        htargetOverlap
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro T hT parameters hdimension hL hepsilon data classes integrals h316
    initial originalFlow hinitial hflow h315 h318 hzero hEmpty f solution hmax
    hrepresentation s hs1 hslog sources certificate hboundSum
  have hsA : s ≤ parameters.A 0 :=
    ((parameters.A_terminal_spec s).2 hslog).trans
      (A_terminal_le_A_zero parameters hdimension (by omega))
  exact hterminal T hT parameters hdimension hL hepsilon data classes
    integrals h316 initial originalFlow hinitial hflow h315 h318 hzero hEmpty
      f solution hmax hs1 hslog
        (all_nonempty_H0TensorAmbientSeriesCumulantRepresentations_of_concreteSigned
          hrepresentation hsA) sources certificate hboundSum

end

end Boltzmann.Main
