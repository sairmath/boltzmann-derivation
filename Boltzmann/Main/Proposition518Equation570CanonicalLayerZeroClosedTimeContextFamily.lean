import Boltzmann.Main.CommonClosedTimeTerminalRawAggregateBoundary
import Boltzmann.Main.Proposition518Equation570CanonicalFiniteCorrelationTarget
import Boltzmann.Main.Proposition518Equation579RawAggregateClosedTimeContextFamily

/-!
# Canonical exact layer-zero override

Definition 1.3 and equations (1.7)--(1.8) and (1.11), printed on page 5,
supply the inherited initial law and original-flow match.  Definition 1.4 and
equations (1.13), (1.16), and (1.18), printed on page 6, give the paper
solution, global Maxwellian hypothesis, and correlation-error target.
Definition 1.6 and equation (1.30), printed on page 13, and equations (1.32)
and (1.34), printed on page 14, provide the inherited time and hierarchy
scales.  Proposition 3.25 and equations (3.14)--(3.19), printed on pages
33--34, supply the inherited positive-time branch.  The new zero-time route
specifically consumes equation (3.15), the initial-value clause of equation
(3.16) in the downstream raw-aggregate construction, and the zero-layer
clause of equation (3.18); it does not consume equation (3.17).  Equations
(3.14), the positive-layer clauses of (3.16) and (3.18), and equation (3.19)
remain transported positive-time data rather than direct zero-override
inputs.

Equation (5.23), printed on page 43, underlies the inherited finite Penrose
identity.  Proposition 5.16, printed on page 49, supplies the empty-cumulant
normalization.  Equation (5.70), printed on page 54, is a triangular
finite-subset expansion: for any chosen target, the existing constructor
supplies a recursively constructed coefficient family.  The imported
forward raw-aggregate route uses equations (5.74)--(5.80), printed on page
55, and the corrected route toward equations (5.81)--(5.82), printed on page
56.  Propositions 6.1--6.3 and equations (6.1)--(6.5), printed on page 61,
feed the time assembly and zero/positive-time split in Steps 1--5 on printed
page 62.  The canonical override and the resulting threshold are Lean-derived
and are not stated verbatim in the paper.

This module chooses target value one on the empty carrier and the canonical
finite-carrier extension of the exact zero-time correlation on every nonempty
carrier.  It replaces `truncatedCorrelation` by `correlation` only at time zero
and replaces only the zero-time cumulants by the triangular coefficients of
that target.  Consequently the new dependency package constructs
`Proposition325LayerZeroTruncationMatch`.  Equations (3.15) and (3.18) prove
the new zero-layer formula directly; every positive layer retains the supplied
data.  The complete `Proposition325Formulae`, `MainEstimates`, context family,
and positive-time analytic inputs therefore transport to the override.

The first public theorem applies the legacy conditional closed-time capstone
to that mapped family.  The second applies the representation-neutral common
capstone to an explicitly mapped `MainEstimateCommonContext`,
`CommonPositiveTimeContextFamily`, and ten-field
`CommonPositiveTimeAnalyticInputs`.  The third performs the same auxiliary
override for the eight-field `CommonPositiveTimeCoreAnalyticInputs`.  It
changes only the analytic-package type and calls the core terminal endpoint;
all quantifiers and the raw closed-time conclusion are unchanged.  The common
routes reconstruct only `RepresentationNeutralMainEstimates`, never a
complete formula package or enumeration payload.  All three public endpoints
remove their terminal-match binder without changing the initial density,
solution, original flow, epsilon, particle range, time interval, or paper
exponent.
The family, its override, the zero-time and positive-time thresholds, and the
conclusion use one unchanged epsilon.  Every positive-time field is retained;
the two changed fields transport at positive final and layer times through
the proved nonzero-time rewrites.  The global equation-(1.16)
`maxwellianEssSupBound` remains an explicit premise.  It is not inferred from
the selected-context Maxwellian field in either analytic package, which
controls only the positive contexts and is transported unchanged.  The core
companion requires neither the deleted `fA_measurable` premise nor the deleted
pointwise `solution_ne_top` premise.  The downstream positive assembly obtains
intrinsic `fA` measurability and only almost-everywhere solution/product
finiteness; it changes no representative and proves no pointwise statement.

For a fixed supplied dependency package, the exact/truncated match remains
underdetermined by `MatchesOriginalFlow`, either consumer/formula package, and
either estimate bundle.  This construction does not derive that match for
the caller's original data.  It instead creates a new dependency package with
new zero-time auxiliary `truncatedCorrelation` and `cumulant` fields, and
asserts no equality between those coefficients and the caller's original
cumulants.  In the common branch, the match belongs only to the data inside
the explicitly overridden common context and family.

Apart from forward transport of a supplied ten-field or eight-field analytic
package to the auxiliary family, the module constructs no original family,
analytic proof, paper solution, or global Maxwellian bound.  It does not
construct or consume the seven-field global-Maxwellian core and does not
derive the global bound from selected positive-time data.  It constructs no individual raw
Penrose family, locality statement, individual equation-(5.79)
representation, relabeling naturality, legacy enumeration payload, or reverse
representation.  The imported common terminal route constructs only the
whole raw aggregate forward from the overridden neutral view and does not
infer an individual term from it.  The public theorems expose no terminal
`hzero`, separate `hEmpty`, `B0`, individual `RepresentationAt`, global
`ConcreteSigned`, raw Penrose, or naturality premise.  They do not prove
printed equation (5.81), complete equation (5.82), Proposition 5.18 in full,
the allowed dependencies of `L` or `Cstar14`, the missing `B0` estimate, or
Theorem 1.
-/

namespace Boltzmann.Main

open Boltzmann.Estimates Boltzmann.Kinetic Boltzmann.Molecule
open scoped ENNReal NNReal BigOperators

noncomputable section

set_option autoImplicit false
set_option warningAsError true

private noncomputable def canonicalExactLayerZeroTarget
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters) :
    Equation570CumulantFamily d :=
  fun Q z => if Q = ∅ then 1 else equation570CanonicalCorrelationTarget data Q z

private theorem canonicalExactLayerZeroTarget_empty
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (z : LabelConfiguration d ∅) :
    canonicalExactLayerZeroTarget data ∅ z = 1 := by
  simp [canonicalExactLayerZeroTarget]

private theorem canonicalExactLayerZeroTarget_paper
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (s : ℕ) (hs : 1 ≤ s) (z : PaperConfiguration d s) :
    canonicalExactLayerZeroTarget data (paperParticleLabelSet s) z =
      data.correlation s 0 z := by
  have hne : paperParticleLabelSet s ≠ ∅ :=
    Finset.nonempty_iff_ne_empty.mp
      ⟨1, by simp [paperParticleLabelSet, hs]⟩
  rw [canonicalExactLayerZeroTarget, if_neg hne,
    equation570CanonicalCorrelationTarget_paperParticleLabelSet]

private noncomputable def canonicalExactLayerZeroData
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters) :
    Proposition325Dependencies d parameters :=
  { proposition325DependenciesWithEquation570Cumulant data
      (canonicalExactLayerZeroTarget data) with
    truncatedCorrelation := fun s t z =>
      if t = 0 then data.correlation s 0 z
      else data.truncatedCorrelation s t z }

private theorem layerTime_ne_zero_of_ne_zero
    (parameters : Proposition325Parameters) {ell : ℕ} (hell : ell ≠ 0) :
    parameters.layerTime ell ≠ 0 := by
  unfold Proposition325Parameters.layerTime
  apply mul_ne_zero
  · exact_mod_cast hell
  · exact ne_of_gt parameters.tau.2

private theorem finalTime_ne_zero
    (parameters : Proposition325Parameters) : parameters.finalTime ≠ 0 := by
  exact layerTime_ne_zero_of_ne_zero parameters
    (Nat.ne_of_gt parameters.L_positive)

private theorem canonicalExactLayerZeroData_matchesInitialLaw
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {initial : Proposition325InitialLaw d parameters}
    (h : data.MatchesInitialLaw initial) :
    (canonicalExactLayerZeroData data).MatchesInitialLaw initial := by
  change (proposition325DependenciesWithEquation570Cumulant data
    (canonicalExactLayerZeroTarget data)).MatchesInitialLaw initial
  exact
    (proposition325DependenciesWithEquation570Cumulant_matchesInitialLaw_iff
      data (canonicalExactLayerZeroTarget data) initial).2 h

private theorem canonicalExactLayerZeroData_matchesOriginalFlow
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {initial : Proposition325InitialLaw d parameters}
    {originalFlow : Proposition325OriginalFlowRealization d}
    (h : data.MatchesOriginalFlow initial originalFlow) :
    (canonicalExactLayerZeroData data).MatchesOriginalFlow
      initial originalFlow := by
  change (proposition325DependenciesWithEquation570Cumulant data
    (canonicalExactLayerZeroTarget data)).MatchesOriginalFlow
      initial originalFlow
  exact
    (proposition325DependenciesWithEquation570Cumulant_matchesOriginalFlow_iff
      data (canonicalExactLayerZeroTarget data) initial originalFlow).2 h

private theorem canonicalExactLayerZeroData_layerZeroTruncationMatch
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters) :
    Proposition325LayerZeroTruncationMatch
      (canonicalExactLayerZeroData data) := by
  intro s hs1 _hsA
  filter_upwards [] with z
  simp [canonicalExactLayerZeroData,
    proposition325DependenciesWithEquation570Cumulant]

private theorem canonicalExactLayerZeroData_equation315
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h315 : Proposition325Equation315 data)
    (h318 : Proposition325Equation318 data classes integrals) :
    Proposition325Equation315 (canonicalExactLayerZeroData data) := by
  intro ell s hs1 hsA z
  by_cases hell : ell.1 = 0
  · have hsA0 : s ≤ parameters.A 0 := by simpa [hell] using hsA
    rw [show parameters.layerTime ell.1 = 0 by
      simp [Proposition325Parameters.layerTime, hell]]
    simp only [canonicalExactLayerZeroData,
      proposition325DependenciesWithEquation570Cumulant_zero, if_true]
    change data.correlation s 0 z =
      equation570Expansion (data.fA 0)
        (equation570CumulantFamilyOfCorrelation (data.fA 0)
          (canonicalExactLayerZeroTarget data))
        (paperParticleLabelSet s) z + data.totalError s 0 z
    rw [equation570Expansion_cumulantFamilyOfCorrelation,
      canonicalExactLayerZeroTarget_paper data s hs1 z,
      h318.1 s hs1 hsA0 z, add_zero]
  · have ht := layerTime_ne_zero_of_ne_zero parameters hell
    simpa [canonicalExactLayerZeroData,
      proposition325DependenciesWithEquation570Cumulant, ht] using
      h315 ell s hs1 hsA z

private theorem canonicalExactLayerZeroData_equation314
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    (h314 : Proposition325Equation314 data) :
    Proposition325Equation314 (canonicalExactLayerZeroData data) := by
  have ht := finalTime_ne_zero parameters
  simpa [Proposition325Equation314, canonicalExactLayerZeroData,
    proposition325DependenciesWithEquation570Cumulant, ht] using h314

private theorem canonicalExactLayerZeroData_emptyCumulant
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    (hempty : Proposition325EmptyCumulant data) :
    Proposition325EmptyCumulant (canonicalExactLayerZeroData data) := by
  have h := proposition325DependenciesWithEquation570Cumulant_emptyCumulant_of
    data (canonicalExactLayerZeroTarget data) hempty
      (canonicalExactLayerZeroTarget_empty data)
  change Proposition325EmptyCumulant
    (proposition325DependenciesWithEquation570Cumulant data
      (canonicalExactLayerZeroTarget data))
  exact h

private theorem canonicalExactLayerZeroData_equation317
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h317 : Proposition325Equation317 data classes integrals) :
    Proposition325Equation317 (canonicalExactLayerZeroData data)
      classes integrals := by
  intro ell s hs1 hsA H z
  have hell : ell.1 ≠ 0 :=
    Nat.ne_of_gt (Finset.mem_Icc.mp ell.2).1
  have ht := layerTime_ne_zero_of_ne_zero parameters hell
  simpa [canonicalExactLayerZeroData,
    proposition325DependenciesWithEquation570Cumulant, ht] using
    h317 ell s hs1 hsA H z

private theorem canonicalExactLayerZeroData_formulae
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (formulae : Proposition325Formulae data classes integrals) :
    Proposition325Formulae (canonicalExactLayerZeroData data)
      classes integrals := by
  refine
    { l1Finiteness :=
        { equation319ErrorTwo := by
            simpa [canonicalExactLayerZeroData,
              proposition325DependenciesWithEquation570Cumulant] using
              formulae.l1Finiteness.equation319ErrorTwo
          equation319PreviousTotalError := by
            simpa [canonicalExactLayerZeroData,
              proposition325DependenciesWithEquation570Cumulant] using
              formulae.l1Finiteness.equation319PreviousTotalError
          equation320TruncationError := by
            simpa [canonicalExactLayerZeroData,
              proposition325DependenciesWithEquation570Cumulant] using
              formulae.l1Finiteness.equation320TruncationError
          equation320TruncationClass := by
            simpa [canonicalExactLayerZeroData,
              proposition325DependenciesWithEquation570Cumulant] using
              formulae.l1Finiteness.equation320TruncationClass
          equation320PreviousTotalError := by
            simpa [canonicalExactLayerZeroData,
              proposition325DependenciesWithEquation570Cumulant] using
              formulae.l1Finiteness.equation320PreviousTotalError }
      equation314 := canonicalExactLayerZeroData_equation314
        formulae.equation314
      equation315 := canonicalExactLayerZeroData_equation315
        formulae.equation315 formulae.equation318
      emptyCumulant := canonicalExactLayerZeroData_emptyCumulant
        formulae.emptyCumulant
      equation316 := by
        simpa [Proposition325Equation316, canonicalExactLayerZeroData,
          proposition325DependenciesWithEquation570Cumulant] using
          formulae.equation316
      equation317 := canonicalExactLayerZeroData_equation317
        formulae.equation317
      equation318 := by
        simpa [Proposition325Equation318, canonicalExactLayerZeroData,
          proposition325DependenciesWithEquation570Cumulant] using
          formulae.equation318
      equation319 := by
        simpa [Proposition325Equation319, canonicalExactLayerZeroData,
          proposition325DependenciesWithEquation570Cumulant] using
          formulae.equation319
      equation320 := by
        simpa [Proposition325Equation320, canonicalExactLayerZeroData,
          proposition325DependenciesWithEquation570Cumulant] using
          formulae.equation320 }

private noncomputable def canonicalExactLayerZeroContext
    {d : ℕ} (ctx : MainEstimateContext d) : MainEstimateContext d :=
  { ctx with data := canonicalExactLayerZeroData ctx.data }

private theorem canonicalExactLayerZeroContext_mainEstimates
    {d : ℕ} {ctx : MainEstimateContext d}
    (estimates : MainEstimates ctx) :
    MainEstimates (canonicalExactLayerZeroContext ctx) := by
  refine
    { proposition325 := canonicalExactLayerZeroData_formulae
        estimates.proposition325
      proposition61 := ?_
      proposition62 := ?_
      proposition63 := ?_ }
  · simpa [Proposition61Bounds, Proposition61At,
      canonicalExactLayerZeroContext, canonicalExactLayerZeroData,
      proposition325DependenciesWithEquation570Cumulant,
      MainEstimateContext.time, MainEstimateContext.weight,
      MainEstimateContext.exponent] using estimates.proposition61
  · intro ell hone hL hpast
    have hpast' : ∀ ell' : ℕ, ell' < ell → Proposition61At ctx ell' := by
      intro ell' hell'
      simpa [Proposition61At, canonicalExactLayerZeroContext,
        canonicalExactLayerZeroData,
        proposition325DependenciesWithEquation570Cumulant,
        MainEstimateContext.time, MainEstimateContext.weight,
        MainEstimateContext.exponent] using hpast ell' hell'
    have hold := estimates.proposition62 ell hone hL hpast'
    have ht := layerTime_ne_zero_of_ne_zero ctx.parameters
      (Nat.ne_of_gt hone)
    simpa [Proposition62At, Proposition62CumulantBound,
      Proposition62ErrorBound, canonicalExactLayerZeroContext,
      canonicalExactLayerZeroData,
      proposition325DependenciesWithEquation570Cumulant,
      MainEstimateContext.time, MainEstimateContext.weight,
      MainEstimateContext.exponent, ht] using hold
  · simpa [Proposition63Bounds, canonicalExactLayerZeroContext,
      canonicalExactLayerZeroData,
      proposition325DependenciesWithEquation570Cumulant] using
      estimates.proposition63

private noncomputable def canonicalExactLayerZeroFamily
    {d L : ℕ} {T : ℝ≥0} {epsilon beta Cstar14 : ℝ}
    {f0 : Boltzmann.Statistical.OneParticleProbabilityDensity d}
    {f : TimeDependentDensity d}
    {originalFlow : Proposition325OriginalFlowRealization d}
    (family : PositiveTimeContextFamily d L T epsilon beta Cstar14
      f0 f originalFlow) :
    PositiveTimeContextFamily d L T epsilon beta Cstar14
      f0 f originalFlow where
  context t := canonicalExactLayerZeroContext (family.context t)
  layerCount_eq t := by
    simpa [canonicalExactLayerZeroContext] using family.layerCount_eq t
  tau_eq_div t := by
    simpa [canonicalExactLayerZeroContext] using family.tau_eq_div t
  epsilon_eq t := by
    simpa [canonicalExactLayerZeroContext] using family.epsilon_eq t
  beta_eq t := by
    simpa [canonicalExactLayerZeroContext] using family.beta_eq t
  Cstar14_eq t := by
    simpa [canonicalExactLayerZeroContext] using family.Cstar14_eq t
  solution_eq t := by
    simpa [canonicalExactLayerZeroContext] using family.solution_eq t
  initial t := family.initial t
  initialDensity_eq t := family.initialDensity_eq t
  matchesInitialLaw t := canonicalExactLayerZeroData_matchesInitialLaw
    (family.matchesInitialLaw t)
  matchesOriginalFlow t := canonicalExactLayerZeroData_matchesOriginalFlow
    (family.matchesOriginalFlow t)

private theorem canonicalExactLayerZeroFamily_match
    {d L : ℕ} {T : ℝ≥0} {epsilon beta Cstar14 : ℝ}
    {f0 : Boltzmann.Statistical.OneParticleProbabilityDensity d}
    {f : TimeDependentDensity d}
    {originalFlow : Proposition325OriginalFlowRealization d}
    (family : PositiveTimeContextFamily d L T epsilon beta Cstar14
      f0 f originalFlow) (t : Set.Ioc (0 : ℝ≥0) T) :
    Proposition325LayerZeroTruncationMatch
      ((canonicalExactLayerZeroFamily family).context t).data := by
  exact canonicalExactLayerZeroData_layerZeroTruncationMatch
    (family.context t).data

private theorem canonicalExactLayerZeroFamily_analyticInputs
    {d L : ℕ} {T : ℝ≥0} {epsilon beta Cstar14 maxwellianA : ℝ}
    {f0 : Boltzmann.Statistical.OneParticleProbabilityDensity d}
    {f : TimeDependentDensity d}
    {originalFlow : Proposition325OriginalFlowRealization d}
    {family : PositiveTimeContextFamily d L T epsilon beta Cstar14
      f0 f originalFlow}
    (inputs : PositiveTimeAnalyticInputs family maxwellianA) :
    PositiveTimeAnalyticInputs
      (canonicalExactLayerZeroFamily family) maxwellianA := by
  refine
    { mainEstimates := fun t =>
        canonicalExactLayerZeroContext_mainEstimates (inputs.mainEstimates t)
      errorOne_aemeasurable := ?_
      truncatedCorrelation_aemeasurable := ?_
      fA_measurable := ?_
      cumulant_measurable := ?_
      remainderL1 := ?_
      solution_measurable := ?_
      solution_ne_top := ?_
      solution_mass := ?_
      maxwellian_bound := ?_ }
  · intro t s hs1 hslog ell
    simpa [canonicalExactLayerZeroFamily, canonicalExactLayerZeroContext,
      canonicalExactLayerZeroData,
      proposition325DependenciesWithEquation570Cumulant] using
      inputs.errorOne_aemeasurable t s hs1 hslog ell
  · intro t s hs1 hslog
    have ht := finalTime_ne_zero (family.context t).parameters
    simpa [canonicalExactLayerZeroFamily, canonicalExactLayerZeroContext,
      canonicalExactLayerZeroData,
      proposition325DependenciesWithEquation570Cumulant, ht] using
      inputs.truncatedCorrelation_aemeasurable t s hs1 hslog
  · intro t
    simpa [canonicalExactLayerZeroFamily, canonicalExactLayerZeroContext,
      canonicalExactLayerZeroData,
      proposition325DependenciesWithEquation570Cumulant] using
      inputs.fA_measurable t
  · intro t s hs1 hslog H hH
    have ht : (family.context t).parameters.layerTime
        (family.context t).layerCount ≠ 0 :=
      finalTime_ne_zero (family.context t).parameters
    simpa [canonicalExactLayerZeroFamily, canonicalExactLayerZeroContext,
      canonicalExactLayerZeroData,
      proposition325DependenciesWithEquation570Cumulant, ht] using
      inputs.cumulant_measurable t s hs1 hslog H hH
  · intro t
    simpa [Proposition61L1RemainderBoundAt,
      canonicalExactLayerZeroFamily, canonicalExactLayerZeroContext,
      canonicalExactLayerZeroData,
      proposition325DependenciesWithEquation570Cumulant,
      MainEstimateContext.weight, MainEstimateContext.exponent] using
      inputs.remainderL1 t
  · intro t
    simpa [canonicalExactLayerZeroFamily, canonicalExactLayerZeroContext,
      MainEstimateContext.time] using inputs.solution_measurable t
  · intro t z
    simpa [canonicalExactLayerZeroFamily, canonicalExactLayerZeroContext,
      MainEstimateContext.time] using inputs.solution_ne_top t z
  · intro t
    simpa [canonicalExactLayerZeroFamily, canonicalExactLayerZeroContext,
      MainEstimateContext.time] using inputs.solution_mass t
  · intro t
    simpa [canonicalExactLayerZeroFamily, canonicalExactLayerZeroContext,
      MainEstimateContext.time] using inputs.maxwellian_bound t

/-- The canonical override removes the separate terminal layer-zero-match
binder from the conditional closed-time capstone. -/
theorem
    exists_pos_concreteMainStatementModel_correlationError_closedTime_le_paperTheta_of_contextFamily_of_canonicalLayerZeroOverride
    (d L : ℕ) (T : ℝ≥0)
    (beta maxwellianA Cstar14 : ℝ)
    (hd : 2 ≤ d) (hT : 0 < T) (hL : 1 ≤ L)
    (hTL : (T : ℝ) < (L : ℝ))
    (hbeta : 0 < beta) (hCstar14 : 0 < Cstar14) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (gradientBound : ℝ → ℝ → NonnegativePhaseDensity d → Prop)
        (f0 : Boltzmann.Statistical.OneParticleProbabilityDensity d)
        (f : TimeDependentDensity d)
        (originalFlow : Proposition325OriginalFlowRealization d),
        PaperBoltzmannSolution (T : ℝ) (fun z ↦ f0 z) f →
        maxwellianEssSupBound beta maxwellianA f (T : ℝ) →
        ∀ (epsilon : ℝ) (hepsilon : 0 < epsilon), epsilon ≤ epsilon0 →
          ∀ (family : PositiveTimeContextFamily d L T epsilon beta Cstar14
            f0 f originalFlow),
          PositiveTimeAnalyticInputs family maxwellianA →
          ∀ (s : ℕ), 1 ≤ s → (s : ℝ) ≤ |Real.log epsilon| →
            ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) (T : ℝ) →
              (concreteMainStatementModel gradientBound).correlationError
                  (Boltzmann.Statistical.originalGrandCanonicalEvolution
                    originalFlow.regularity
                    originalFlow.dimension_at_least_two
                    hepsilon f0)
                  epsilon s t (fun z ↦ f0 z) f ≤
                Real.rpow epsilon (paperTheta d) := by
  obtain ⟨epsilon0, hepsilon0, hclosed⟩ :=
    exists_pos_concreteMainStatementModel_correlationError_closedTime_le_paperTheta_of_contextFamily_of_terminalLayerZeroMatch
      d L T beta maxwellianA Cstar14 hd hT hL hTL hbeta hCstar14
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro gradientBound f0 f originalFlow solution hmax epsilon hepsilon
    hepsilon_le family inputs s hs1 hslog t ht
  exact hclosed gradientBound f0 f originalFlow solution hmax epsilon hepsilon
    hepsilon_le (canonicalExactLayerZeroFamily family)
    (canonicalExactLayerZeroFamily_analyticInputs inputs)
    (canonicalExactLayerZeroFamily_match family ⟨T, hT, le_rfl⟩)
    s hs1 hslog t ht

private theorem
    canonicalExactLayerZeroData_equation315_of_initialTotalErrorZero
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    (h315 : Proposition325Equation315 data)
    (hzero : Proposition325InitialTotalErrorZero data) :
    Proposition325Equation315 (canonicalExactLayerZeroData data) := by
  intro ell s hs1 hsA z
  by_cases hell : ell.1 = 0
  · have hsA0 : s ≤ parameters.A 0 := by simpa [hell] using hsA
    rw [show parameters.layerTime ell.1 = 0 by
      simp [Proposition325Parameters.layerTime, hell]]
    simp only [canonicalExactLayerZeroData,
      proposition325DependenciesWithEquation570Cumulant_zero, if_true]
    change data.correlation s 0 z =
      equation570Expansion (data.fA 0)
        (equation570CumulantFamilyOfCorrelation (data.fA 0)
          (canonicalExactLayerZeroTarget data))
        (paperParticleLabelSet s) z + data.totalError s 0 z
    rw [equation570Expansion_cumulantFamilyOfCorrelation,
      canonicalExactLayerZeroTarget_paper data s hs1 z,
      hzero s hs1 hsA0 z, add_zero]
  · have ht := layerTime_ne_zero_of_ne_zero parameters hell
    simpa [canonicalExactLayerZeroData,
      proposition325DependenciesWithEquation570Cumulant, ht] using
      h315 ell s hs1 hsA z

private theorem canonicalExactLayerZeroData_consumerView
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    (view : Proposition325RepresentationNeutralConsumerView data) :
    Proposition325RepresentationNeutralConsumerView
      (canonicalExactLayerZeroData data) where
  equation314 := canonicalExactLayerZeroData_equation314 view.equation314
  equation315 :=
    canonicalExactLayerZeroData_equation315_of_initialTotalErrorZero
      view.equation315 view.initialTotalErrorZero
  emptyCumulant := canonicalExactLayerZeroData_emptyCumulant
    view.emptyCumulant
  initialApproximation := by
    simpa [Proposition325InitialApproximation,
      canonicalExactLayerZeroData,
      proposition325DependenciesWithEquation570Cumulant] using
      view.initialApproximation
  initialTotalErrorZero := by
    simpa [Proposition325InitialTotalErrorZero,
      canonicalExactLayerZeroData,
      proposition325DependenciesWithEquation570Cumulant] using
      view.initialTotalErrorZero
  positiveLayerTotalErrorSplit := by
    simpa [Proposition325PositiveLayerTotalErrorSplit,
      canonicalExactLayerZeroData,
      proposition325DependenciesWithEquation570Cumulant] using
      view.positiveLayerTotalErrorSplit
  equation319 := by
    simpa [Proposition325Equation319, canonicalExactLayerZeroData,
      proposition325DependenciesWithEquation570Cumulant] using
      view.equation319

private noncomputable def canonicalExactLayerZeroCommonContext
    {d : ℕ} (ctx : MainEstimateCommonContext d) :
    MainEstimateCommonContext d :=
  { ctx with data := canonicalExactLayerZeroData ctx.data }

private theorem canonicalExactLayerZeroCommonContext_mainEstimates
    {d : ℕ} {ctx : MainEstimateCommonContext d}
    (estimates : RepresentationNeutralMainEstimates ctx) :
    RepresentationNeutralMainEstimates
      (canonicalExactLayerZeroCommonContext ctx) := by
  refine
    { proposition325 := canonicalExactLayerZeroData_consumerView
        estimates.proposition325
      proposition61 := ?_
      proposition62 := ?_
      proposition63 := ?_ }
  · simpa [CommonProposition61Bounds, CommonProposition61At,
      canonicalExactLayerZeroCommonContext, canonicalExactLayerZeroData,
      proposition325DependenciesWithEquation570Cumulant,
      MainEstimateCommonContext.time, MainEstimateCommonContext.weight,
      MainEstimateCommonContext.exponent] using estimates.proposition61
  · intro ell hone hL hpast
    have hpast' : ∀ ell' : ℕ, ell' < ell → CommonProposition61At ctx ell' := by
      intro ell' hell'
      simpa [CommonProposition61At, canonicalExactLayerZeroCommonContext,
        canonicalExactLayerZeroData,
        proposition325DependenciesWithEquation570Cumulant,
        MainEstimateCommonContext.time, MainEstimateCommonContext.weight,
        MainEstimateCommonContext.exponent] using hpast ell' hell'
    have hold := estimates.proposition62 ell hone hL hpast'
    have ht := layerTime_ne_zero_of_ne_zero ctx.parameters
      (Nat.ne_of_gt hone)
    simpa [CommonProposition62At, CommonProposition62CumulantBound,
      CommonProposition62ErrorBound, canonicalExactLayerZeroCommonContext,
      canonicalExactLayerZeroData,
      proposition325DependenciesWithEquation570Cumulant,
      MainEstimateCommonContext.time, MainEstimateCommonContext.weight,
      MainEstimateCommonContext.exponent, ht] using hold
  · simpa [CommonProposition63Bounds,
      canonicalExactLayerZeroCommonContext, canonicalExactLayerZeroData,
      proposition325DependenciesWithEquation570Cumulant] using
      estimates.proposition63

private noncomputable def canonicalExactLayerZeroCommonFamily
    {d L : ℕ} {T : ℝ≥0} {epsilon beta Cstar14 : ℝ}
    {f0 : Boltzmann.Statistical.OneParticleProbabilityDensity d}
    {f : TimeDependentDensity d}
    {originalFlow : Proposition325OriginalFlowRealization d}
    (family : CommonPositiveTimeContextFamily d L T epsilon beta Cstar14
      f0 f originalFlow) :
    CommonPositiveTimeContextFamily d L T epsilon beta Cstar14
      f0 f originalFlow where
  context t := canonicalExactLayerZeroCommonContext (family.context t)
  layerCount_eq t := by
    simpa [canonicalExactLayerZeroCommonContext] using family.layerCount_eq t
  tau_eq_div t := by
    simpa [canonicalExactLayerZeroCommonContext] using family.tau_eq_div t
  epsilon_eq t := by
    simpa [canonicalExactLayerZeroCommonContext] using family.epsilon_eq t
  beta_eq t := by
    simpa [canonicalExactLayerZeroCommonContext] using family.beta_eq t
  Cstar14_eq t := by
    simpa [canonicalExactLayerZeroCommonContext] using family.Cstar14_eq t
  solution_eq t := by
    simpa [canonicalExactLayerZeroCommonContext] using family.solution_eq t
  initial t := family.initial t
  initialDensity_eq t := family.initialDensity_eq t
  matchesInitialLaw t := canonicalExactLayerZeroData_matchesInitialLaw
    (family.matchesInitialLaw t)
  matchesOriginalFlow t := canonicalExactLayerZeroData_matchesOriginalFlow
    (family.matchesOriginalFlow t)

private theorem canonicalExactLayerZeroCommonFamily_match
    {d L : ℕ} {T : ℝ≥0} {epsilon beta Cstar14 : ℝ}
    {f0 : Boltzmann.Statistical.OneParticleProbabilityDensity d}
    {f : TimeDependentDensity d}
    {originalFlow : Proposition325OriginalFlowRealization d}
    (family : CommonPositiveTimeContextFamily d L T epsilon beta Cstar14
      f0 f originalFlow) (t : Set.Ioc (0 : ℝ≥0) T) :
    Proposition325LayerZeroTruncationMatch
      ((canonicalExactLayerZeroCommonFamily family).context t).data := by
  exact canonicalExactLayerZeroData_layerZeroTruncationMatch
    (family.context t).data

private theorem canonicalExactLayerZeroCommonFamily_analyticInputs
    {d L : ℕ} {T : ℝ≥0} {epsilon beta Cstar14 maxwellianA : ℝ}
    {f0 : Boltzmann.Statistical.OneParticleProbabilityDensity d}
    {f : TimeDependentDensity d}
    {originalFlow : Proposition325OriginalFlowRealization d}
    {family : CommonPositiveTimeContextFamily d L T epsilon beta Cstar14
      f0 f originalFlow}
    (inputs : CommonPositiveTimeAnalyticInputs family maxwellianA) :
    CommonPositiveTimeAnalyticInputs
      (canonicalExactLayerZeroCommonFamily family) maxwellianA := by
  refine
    { mainEstimates := fun t =>
        canonicalExactLayerZeroCommonContext_mainEstimates
          (inputs.mainEstimates t)
      errorOne_aemeasurable := ?_
      truncatedCorrelation_aemeasurable := ?_
      fA_measurable := ?_
      cumulant_measurable := ?_
      remainderL1 := ?_
      solution_measurable := ?_
      solution_ne_top := ?_
      solution_mass := ?_
      maxwellian_bound := ?_ }
  · intro t s hs1 hslog ell
    simpa [canonicalExactLayerZeroCommonFamily,
      canonicalExactLayerZeroCommonContext, canonicalExactLayerZeroData,
      proposition325DependenciesWithEquation570Cumulant] using
      inputs.errorOne_aemeasurable t s hs1 hslog ell
  · intro t s hs1 hslog
    have ht := finalTime_ne_zero (family.context t).parameters
    simpa [canonicalExactLayerZeroCommonFamily,
      canonicalExactLayerZeroCommonContext, canonicalExactLayerZeroData,
      proposition325DependenciesWithEquation570Cumulant, ht] using
      inputs.truncatedCorrelation_aemeasurable t s hs1 hslog
  · intro t
    simpa [canonicalExactLayerZeroCommonFamily,
      canonicalExactLayerZeroCommonContext, canonicalExactLayerZeroData,
      proposition325DependenciesWithEquation570Cumulant] using
      inputs.fA_measurable t
  · intro t s hs1 hslog H hH
    have ht : (family.context t).parameters.layerTime
        (family.context t).layerCount ≠ 0 :=
      finalTime_ne_zero (family.context t).parameters
    simpa [canonicalExactLayerZeroCommonFamily,
      canonicalExactLayerZeroCommonContext, canonicalExactLayerZeroData,
      proposition325DependenciesWithEquation570Cumulant, ht] using
      inputs.cumulant_measurable t s hs1 hslog H hH
  · intro t
    simpa [CommonProposition61L1RemainderBoundAt,
      canonicalExactLayerZeroCommonFamily,
      canonicalExactLayerZeroCommonContext, canonicalExactLayerZeroData,
      proposition325DependenciesWithEquation570Cumulant,
      MainEstimateCommonContext.weight,
      MainEstimateCommonContext.exponent] using inputs.remainderL1 t
  · intro t
    simpa [canonicalExactLayerZeroCommonFamily,
      canonicalExactLayerZeroCommonContext,
      MainEstimateCommonContext.time] using inputs.solution_measurable t
  · intro t z
    simpa [canonicalExactLayerZeroCommonFamily,
      canonicalExactLayerZeroCommonContext,
      MainEstimateCommonContext.time] using inputs.solution_ne_top t z
  · intro t
    simpa [canonicalExactLayerZeroCommonFamily,
      canonicalExactLayerZeroCommonContext,
      MainEstimateCommonContext.time] using inputs.solution_mass t
  · intro t
    simpa [canonicalExactLayerZeroCommonFamily,
      canonicalExactLayerZeroCommonContext,
      MainEstimateCommonContext.time] using inputs.maxwellian_bound t

private theorem canonicalExactLayerZeroCommonFamily_coreAnalyticInputs
    {d L : ℕ} {T : ℝ≥0} {epsilon beta Cstar14 maxwellianA : ℝ}
    {f0 : Boltzmann.Statistical.OneParticleProbabilityDensity d}
    {f : TimeDependentDensity d}
    {originalFlow : Proposition325OriginalFlowRealization d}
    {family : CommonPositiveTimeContextFamily d L T epsilon beta Cstar14
      f0 f originalFlow}
    (inputs : CommonPositiveTimeCoreAnalyticInputs family maxwellianA) :
    CommonPositiveTimeCoreAnalyticInputs
      (canonicalExactLayerZeroCommonFamily family) maxwellianA := by
  refine
    { mainEstimates := fun t =>
        canonicalExactLayerZeroCommonContext_mainEstimates
          (inputs.mainEstimates t)
      errorOne_aemeasurable := ?_
      truncatedCorrelation_aemeasurable := ?_
      cumulant_measurable := ?_
      remainderL1 := ?_
      solution_measurable := ?_
      solution_mass := ?_
      maxwellian_bound := ?_ }
  · intro t s hs1 hslog ell
    simpa [canonicalExactLayerZeroCommonFamily,
      canonicalExactLayerZeroCommonContext, canonicalExactLayerZeroData,
      proposition325DependenciesWithEquation570Cumulant] using
      inputs.errorOne_aemeasurable t s hs1 hslog ell
  · intro t s hs1 hslog
    have ht := finalTime_ne_zero (family.context t).parameters
    simpa [canonicalExactLayerZeroCommonFamily,
      canonicalExactLayerZeroCommonContext, canonicalExactLayerZeroData,
      proposition325DependenciesWithEquation570Cumulant, ht] using
      inputs.truncatedCorrelation_aemeasurable t s hs1 hslog
  · intro t s hs1 hslog H hH
    have ht : (family.context t).parameters.layerTime
        (family.context t).layerCount ≠ 0 :=
      finalTime_ne_zero (family.context t).parameters
    simpa [canonicalExactLayerZeroCommonFamily,
      canonicalExactLayerZeroCommonContext, canonicalExactLayerZeroData,
      proposition325DependenciesWithEquation570Cumulant, ht] using
      inputs.cumulant_measurable t s hs1 hslog H hH
  · intro t
    simpa [CommonProposition61L1RemainderBoundAt,
      canonicalExactLayerZeroCommonFamily,
      canonicalExactLayerZeroCommonContext, canonicalExactLayerZeroData,
      proposition325DependenciesWithEquation570Cumulant,
      MainEstimateCommonContext.weight,
      MainEstimateCommonContext.exponent] using inputs.remainderL1 t
  · intro t
    simpa [canonicalExactLayerZeroCommonFamily,
      canonicalExactLayerZeroCommonContext,
      MainEstimateCommonContext.time] using inputs.solution_measurable t
  · intro t
    simpa [canonicalExactLayerZeroCommonFamily,
      canonicalExactLayerZeroCommonContext,
      MainEstimateCommonContext.time] using inputs.solution_mass t
  · intro t
    simpa [canonicalExactLayerZeroCommonFamily,
      canonicalExactLayerZeroCommonContext,
      MainEstimateCommonContext.time] using inputs.maxwellian_bound t

/-- The canonical override maps a supplied representation-neutral common
family to new data whose layer-zero exact and truncated correlations agree,
then applies the global-Maxwellian common closed-time capstone.  It makes no
such claim about the caller's original dependency package. -/
theorem
    exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_canonicalLayerZeroOverride_of_paperSolution_maxwellianEssSupBound
    (d L : ℕ) (T : ℝ≥0)
    (beta maxwellianA Cstar14 : ℝ)
    (hd : 2 ≤ d) (hT : 0 < T) (hL : 1 ≤ L)
    (hTL : (T : ℝ) < (L : ℝ))
    (hbeta : 0 < beta) (hCstar14 : 0 < Cstar14) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (f0 : Boltzmann.Statistical.OneParticleProbabilityDensity d)
        (f : TimeDependentDensity d)
        (originalFlow : Proposition325OriginalFlowRealization d),
        PaperBoltzmannSolution (T : ℝ) (fun z ↦ f0 z) f →
        maxwellianEssSupBound beta maxwellianA f (T : ℝ) →
        ∀ (epsilon : ℝ) (hepsilon : 0 < epsilon), epsilon ≤ epsilon0 →
          ∀ (family : CommonPositiveTimeContextFamily
            d L T epsilon beta Cstar14 f0 f originalFlow),
          CommonPositiveTimeAnalyticInputs family maxwellianA →
          ∀ (s : ℕ), 1 ≤ s → (s : ℝ) ≤ |Real.log epsilon| →
            ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) (T : ℝ) →
              Boltzmann.Statistical.correlationErrorL1 epsilon
                  (Boltzmann.Statistical.originalGrandCanonicalEvolution
                    originalFlow.regularity
                    originalFlow.dimension_at_least_two hepsilon f0)
                  s t.toNNReal (f t) ≤
                ENNReal.ofReal
                  (Real.rpow epsilon (paperThetaZero d / 2)) := by
  obtain ⟨epsilon0, hepsilon0, hclosed⟩ :=
    exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_terminalLayerZeroTruncationMatch_of_paperSolution_maxwellianEssSupBound
      d L T beta maxwellianA Cstar14 hd hT hL hTL hbeta hCstar14
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro f0 f originalFlow solution hmax epsilon hepsilon hepsilon_le family
    inputs s hs1 hslog t ht
  exact hclosed f0 f originalFlow solution hmax epsilon hepsilon hepsilon_le
    (canonicalExactLayerZeroCommonFamily family)
    (canonicalExactLayerZeroCommonFamily_analyticInputs inputs)
    (canonicalExactLayerZeroCommonFamily_match family ⟨T, hT, le_rfl⟩)
    s hs1 hslog t ht

/-- The canonical override maps a supplied representation-neutral common
family and eight-field analytic core to auxiliary data whose layer-zero exact
and truncated correlations agree, then applies the core global-Maxwellian
closed-time capstone.  It makes no such claim about the caller's original
dependency package. -/
theorem
    exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_canonicalLayerZeroOverride_of_paperSolution_maxwellianEssSupBound_of_coreAnalyticInputs
    (d L : ℕ) (T : ℝ≥0)
    (beta maxwellianA Cstar14 : ℝ)
    (hd : 2 ≤ d) (hT : 0 < T) (hL : 1 ≤ L)
    (hTL : (T : ℝ) < (L : ℝ))
    (hbeta : 0 < beta) (hCstar14 : 0 < Cstar14) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (f0 : Boltzmann.Statistical.OneParticleProbabilityDensity d)
        (f : TimeDependentDensity d)
        (originalFlow : Proposition325OriginalFlowRealization d),
        PaperBoltzmannSolution (T : ℝ) (fun z ↦ f0 z) f →
        maxwellianEssSupBound beta maxwellianA f (T : ℝ) →
        ∀ (epsilon : ℝ) (hepsilon : 0 < epsilon), epsilon ≤ epsilon0 →
          ∀ (family : CommonPositiveTimeContextFamily
            d L T epsilon beta Cstar14 f0 f originalFlow),
          CommonPositiveTimeCoreAnalyticInputs family maxwellianA →
          ∀ (s : ℕ), 1 ≤ s → (s : ℝ) ≤ |Real.log epsilon| →
            ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) (T : ℝ) →
              Boltzmann.Statistical.correlationErrorL1 epsilon
                  (Boltzmann.Statistical.originalGrandCanonicalEvolution
                    originalFlow.regularity
                    originalFlow.dimension_at_least_two hepsilon f0)
                  s t.toNNReal (f t) ≤
                ENNReal.ofReal
                  (Real.rpow epsilon (paperThetaZero d / 2)) := by
  obtain ⟨epsilon0, hepsilon0, hclosed⟩ :=
    exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_terminalLayerZeroTruncationMatch_of_paperSolution_maxwellianEssSupBound_of_coreAnalyticInputs
      d L T beta maxwellianA Cstar14 hd hT hL hTL hbeta hCstar14
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro f0 f originalFlow solution hmax epsilon hepsilon hepsilon_le family
    inputs s hs1 hslog t ht
  exact hclosed f0 f originalFlow solution hmax epsilon hepsilon hepsilon_le
    (canonicalExactLayerZeroCommonFamily family)
    (canonicalExactLayerZeroCommonFamily_coreAnalyticInputs inputs)
    (canonicalExactLayerZeroCommonFamily_match family ⟨T, hT, le_rfl⟩)
    s hs1 hslog t ht


end

end Boltzmann.Main
