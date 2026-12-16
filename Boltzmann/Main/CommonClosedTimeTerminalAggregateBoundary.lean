module

public import Boltzmann.Basic.Definition16Sequences
public import Boltzmann.Estimates.PositiveTimeCommonContextFamily
public import Boltzmann.Estimates.Proposition325ExactRootFiberMainEstimateContextBoundary
public import Boltzmann.Estimates.Proposition325RepresentationNeutralMainEstimates
public import Boltzmann.Kinetic.PaperSolution
public import Boltzmann.Main.CommonClosedTimeContextFamily
public import Boltzmann.Main.Proposition325LayerZeroCumulantExpansionBoundary
public import Boltzmann.Main.ZeroTimeCorrelationBoundary
public import Boltzmann.Molecule.CumulantFormula
public import Boltzmann.Statistical.CorrelationError

/-!
# Common closed time from a terminal layer-zero aggregate boundary

The raw closed-time theorems already package the positive-time common family
and the zero/positive split on printed page 62.  This module discharges their
explicit zero-time premise from two terminal common-context inputs: the exact
almost-everywhere `Proposition325LayerZeroTruncationMatch` and the complete
`Proposition325LayerZeroCumulantExpansionBound`.  The terminal context is
literally `family.context ⟨T, hT, le_rfl⟩`.

Definition 1.3 and equations (1.7)--(1.8) and (1.11), printed page 5,
supply the inherited initial-series representation.  Definition 1.4 and
equations (1.13), (1.16), and (1.18), printed page 6, supply the initial
condition, Maxwellian premise, and raw target.  Definition 1.6 and equation
(1.30), printed page 13, and equations (1.32), (1.34), printed page 14,
supply the inherited time and hierarchy conventions.  The positive branch
inherits Proposition 3.25 and equations (3.14)--(3.19), printed pages 33--34.
The zero-boundary step projects only equation (3.15) and the zero-layer clause
of equation (3.18) from the terminal neutral view, and separately consumes the
supplied initial-law and original-flow representation seams; it does not
consume equation (3.16) or equation (3.17).  The separately supplied
layer-zero truncation match is the independent almost-everywhere exact-
correlation/truncated-correlation seam, not the equation-(3.18) zero-layer
clause.
Proposition 5.16 on printed page 49 supplies the inherited empty-subset
normalization.  Proposition 5.18 and equations (5.70)--(5.82), printed pages
54--56, motivate the still-supplied complete aggregate bound.  Propositions
6.1--6.3 and equations (6.1)--(6.5), printed page 61, feed the inherited
positive-time Steps 1--5 on printed page 62.

The positive threshold retains exactly the dependency order of the existing
common closed-time theorem.  In particular it precedes the initial density,
solution, original flow, paper-solution proof, epsilon, family, analytic
inputs, both terminal structural premises, particle number, and real time.
The first companion changes only the positive analytic package from ten
fields to the committed eight-field core and delegates to the core
zero-boundary theorem.  The appended initial-equality companion retains that
eight-field core and changes only the complete `PaperBoltzmannSolution`
premise to the exact initial-value equality from equation (1.13).  Its
terminal aggregate-to-zero construction is unchanged; only the downstream
zero/positive split calls the committed initial-equality core.  The conclusion
remains the same raw equation-(1.18) bound on real `[0, T]`, with the
nonnegative-real time argument exactly `t.toNNReal`.

None of the three theorems constructs either terminal premise, the common
family, or its analytic inputs.  The eight-field companions require neither
deleted positive-time premise, and the final companion constructs neither its
supplied initial equality nor a paper solution.  The first two theorems retain
the complete paper-solution premise.  The downstream positive assembly
obtains intrinsic `fA` measurability and only almost-everywhere
solution/product finiteness; it changes no representative and proves no
pointwise statement.  No initial-density, raw-aggregate, canonical-override,
or global-Maxwellian consumer is migrated in this module.
The declarations prove no
Proposition 5.18 estimate, interval subdivision, hierarchy, actual
Maxwellian-amplitude identification, allowed parameter-family dependency, or
Theorem 1.  They introduce no legacy payload, perform no reverse
representation or Formulae reconstruction, and infer no individual cumulant
or termwise fact from the whole aggregate bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Set Boltzmann.Kinetic Boltzmann.Molecule
open scoped ENNReal NNReal

noncomputable section

/-- One common closed-time threshold with the zero branch supplied by the
terminal layer-zero truncation match and complete cumulant-aggregate bound. -/
theorem
    exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_terminalLayerZeroTruncationMatch_of_terminalLayerZeroCumulantExpansionBound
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
        ∀ (epsilon : ℝ) (hepsilon : 0 < epsilon), epsilon ≤ epsilon0 →
          ∀ (family : Boltzmann.Estimates.CommonPositiveTimeContextFamily
            d L T epsilon beta Cstar14 f0 f originalFlow),
          Boltzmann.Estimates.CommonPositiveTimeAnalyticInputs
              family maxwellianA →
          Proposition325LayerZeroTruncationMatch
              (family.context ⟨T, hT, le_rfl⟩).data →
          Proposition325LayerZeroCumulantExpansionBound
              (family.context ⟨T, hT, le_rfl⟩).data →
          ∀ (s : ℕ), 1 ≤ s → (s : ℝ) ≤ |Real.log epsilon| →
            ∀ t : ℝ, t ∈ Icc (0 : ℝ) (T : ℝ) →
              Boltzmann.Statistical.correlationErrorL1 epsilon
                  (Boltzmann.Statistical.originalGrandCanonicalEvolution
                    originalFlow.regularity
                    originalFlow.dimension_at_least_two hepsilon f0)
                  s t.toNNReal (f t) ≤
                ENNReal.ofReal
                  (Real.rpow epsilon (paperThetaZero d / 2)) := by
  obtain ⟨epsilon0, hepsilon0, hclosed⟩ :=
    exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_zeroBoundary
      d L T beta maxwellianA Cstar14 hd hT hL hTL hbeta hCstar14
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro f0 f originalFlow solution epsilon hepsilon hepsilon_le family inputs
    htruncationMatch haggregateBound s hs1 hslog t ht
  let terminal : Ioc (0 : ℝ≥0) T := ⟨T, hT, le_rfl⟩
  let ctx := family.context terminal
  let initial := family.initial terminal
  have hzeroAtTerminal :
      ZeroTimeCorrelationBound ctx.parameters.epsilon
        ctx.parameters.epsilon_positive initial.oneParticleDensity
        originalFlow.regularity originalFlow.dimension_at_least_two :=
    (zeroTimeCorrelationBound_iff_proposition325LayerZeroCumulantExpansionBound_of_representationNeutralConsumerView
      ctx.dimension_compatible (family.matchesInitialLaw terminal)
      (family.matchesOriginalFlow terminal)
      (inputs.mainEstimates terminal).proposition325
      (by simpa [ctx, terminal] using htruncationMatch)).2
        (by simpa [ctx, terminal] using haggregateBound)
  have hzero :
      ZeroTimeCorrelationBound epsilon hepsilon f0
        originalFlow.regularity originalFlow.dimension_at_least_two := by
    simpa only [ctx, initial, family.epsilon_eq terminal,
      family.initialDensity_eq terminal] using hzeroAtTerminal
  exact hclosed f0 f originalFlow solution epsilon hepsilon hepsilon_le hzero
    family inputs s hs1 hslog t ht

/-- The same terminal aggregate-to-zero construction with the positive branch
consuming the AE-minimal eight-field analytic core. -/
theorem
    exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_terminalLayerZeroTruncationMatch_of_terminalLayerZeroCumulantExpansionBound_of_coreAnalyticInputs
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
        ∀ (epsilon : ℝ) (hepsilon : 0 < epsilon), epsilon ≤ epsilon0 →
          ∀ (family : Boltzmann.Estimates.CommonPositiveTimeContextFamily
            d L T epsilon beta Cstar14 f0 f originalFlow),
          Boltzmann.Estimates.CommonPositiveTimeCoreAnalyticInputs
              family maxwellianA →
          Proposition325LayerZeroTruncationMatch
              (family.context ⟨T, hT, le_rfl⟩).data →
          Proposition325LayerZeroCumulantExpansionBound
              (family.context ⟨T, hT, le_rfl⟩).data →
          ∀ (s : ℕ), 1 ≤ s → (s : ℝ) ≤ |Real.log epsilon| →
            ∀ t : ℝ, t ∈ Icc (0 : ℝ) (T : ℝ) →
              Boltzmann.Statistical.correlationErrorL1 epsilon
                  (Boltzmann.Statistical.originalGrandCanonicalEvolution
                    originalFlow.regularity
                    originalFlow.dimension_at_least_two hepsilon f0)
                  s t.toNNReal (f t) ≤
                ENNReal.ofReal
                  (Real.rpow epsilon (paperThetaZero d / 2)) := by
  obtain ⟨epsilon0, hepsilon0, hclosed⟩ :=
    exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_zeroBoundary_of_coreAnalyticInputs
      d L T beta maxwellianA Cstar14 hd hT hL hTL hbeta hCstar14
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro f0 f originalFlow solution epsilon hepsilon hepsilon_le family inputs
    htruncationMatch haggregateBound s hs1 hslog t ht
  let terminal : Ioc (0 : ℝ≥0) T := ⟨T, hT, le_rfl⟩
  let ctx := family.context terminal
  let initial := family.initial terminal
  have hzeroAtTerminal :
      ZeroTimeCorrelationBound ctx.parameters.epsilon
        ctx.parameters.epsilon_positive initial.oneParticleDensity
        originalFlow.regularity originalFlow.dimension_at_least_two :=
    (zeroTimeCorrelationBound_iff_proposition325LayerZeroCumulantExpansionBound_of_representationNeutralConsumerView
      ctx.dimension_compatible (family.matchesInitialLaw terminal)
      (family.matchesOriginalFlow terminal)
      (inputs.mainEstimates terminal).proposition325
      (by simpa [ctx, terminal] using htruncationMatch)).2
        (by simpa [ctx, terminal] using haggregateBound)
  have hzero :
      ZeroTimeCorrelationBound epsilon hepsilon f0
        originalFlow.regularity originalFlow.dimension_at_least_two := by
    simpa only [ctx, initial, family.epsilon_eq terminal,
      family.initialDensity_eq terminal] using hzeroAtTerminal
  exact hclosed f0 f originalFlow solution epsilon hepsilon hepsilon_le hzero
    family inputs s hs1 hslog t ht

/-- The same terminal aggregate-to-zero construction with the eight-field
positive core and only the exact initial-value equality needed at zero. -/
theorem
    exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_terminalLayerZeroTruncationMatch_of_terminalLayerZeroCumulantExpansionBound_of_initial_eq_of_coreAnalyticInputs
    (d L : ℕ) (T : ℝ≥0)
    (beta maxwellianA Cstar14 : ℝ)
    (hd : 2 ≤ d) (hT : 0 < T) (hL : 1 ≤ L)
    (hTL : (T : ℝ) < (L : ℝ))
    (hbeta : 0 < beta) (hCstar14 : 0 < Cstar14) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (f0 : Boltzmann.Statistical.OneParticleProbabilityDensity d)
        (f : TimeDependentDensity d)
        (originalFlow : Proposition325OriginalFlowRealization d),
        f 0 = (fun z ↦ f0 z) →
        ∀ (epsilon : ℝ) (hepsilon : 0 < epsilon), epsilon ≤ epsilon0 →
          ∀ (family : Boltzmann.Estimates.CommonPositiveTimeContextFamily
            d L T epsilon beta Cstar14 f0 f originalFlow),
          Boltzmann.Estimates.CommonPositiveTimeCoreAnalyticInputs
              family maxwellianA →
          Proposition325LayerZeroTruncationMatch
              (family.context ⟨T, hT, le_rfl⟩).data →
          Proposition325LayerZeroCumulantExpansionBound
              (family.context ⟨T, hT, le_rfl⟩).data →
          ∀ (s : ℕ), 1 ≤ s → (s : ℝ) ≤ |Real.log epsilon| →
            ∀ t : ℝ, t ∈ Icc (0 : ℝ) (T : ℝ) →
              Boltzmann.Statistical.correlationErrorL1 epsilon
                  (Boltzmann.Statistical.originalGrandCanonicalEvolution
                    originalFlow.regularity
                    originalFlow.dimension_at_least_two hepsilon f0)
                  s t.toNNReal (f t) ≤
                ENNReal.ofReal
                  (Real.rpow epsilon (paperThetaZero d / 2)) := by
  obtain ⟨epsilon0, hepsilon0, hclosed⟩ :=
    exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_zeroBoundary_of_initial_eq_of_coreAnalyticInputs
      d L T beta maxwellianA Cstar14 hd hT hL hTL hbeta hCstar14
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro f0 f originalFlow hinitial epsilon hepsilon hepsilon_le family inputs
    htruncationMatch haggregateBound s hs1 hslog t ht
  let terminal : Ioc (0 : ℝ≥0) T := ⟨T, hT, le_rfl⟩
  let ctx := family.context terminal
  let initial := family.initial terminal
  have hzeroAtTerminal :
      ZeroTimeCorrelationBound ctx.parameters.epsilon
        ctx.parameters.epsilon_positive initial.oneParticleDensity
        originalFlow.regularity originalFlow.dimension_at_least_two :=
    (zeroTimeCorrelationBound_iff_proposition325LayerZeroCumulantExpansionBound_of_representationNeutralConsumerView
      ctx.dimension_compatible (family.matchesInitialLaw terminal)
      (family.matchesOriginalFlow terminal)
      (inputs.mainEstimates terminal).proposition325
      (by simpa [ctx, terminal] using htruncationMatch)).2
        (by simpa [ctx, terminal] using haggregateBound)
  have hzero :
      ZeroTimeCorrelationBound epsilon hepsilon f0
        originalFlow.regularity originalFlow.dimension_at_least_two := by
    simpa only [ctx, initial, family.epsilon_eq terminal,
      family.initialDensity_eq terminal] using hzeroAtTerminal
  exact hclosed f0 f originalFlow hinitial epsilon hepsilon hepsilon_le hzero
    family inputs s hs1 hslog t ht

end

end Boltzmann.Main

#print axioms Boltzmann.Main.exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_terminalLayerZeroTruncationMatch_of_terminalLayerZeroCumulantExpansionBound
#print axioms Boltzmann.Main.exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_terminalLayerZeroTruncationMatch_of_terminalLayerZeroCumulantExpansionBound_of_coreAnalyticInputs
#print axioms Boltzmann.Main.exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_terminalLayerZeroTruncationMatch_of_terminalLayerZeroCumulantExpansionBound_of_initial_eq_of_coreAnalyticInputs
