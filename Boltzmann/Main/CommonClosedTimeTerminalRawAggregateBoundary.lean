module

public import Boltzmann.Basic.Definition16Sequences
public import Boltzmann.Estimates.MaxwellianDensity
public import Boltzmann.Estimates.PositiveTimeCommonContextFamily
public import Boltzmann.Estimates.Proposition325ExactRootFiberMainEstimateContextBoundary
public import Boltzmann.Estimates.Proposition325RepresentationNeutralMainEstimates
public import Boltzmann.Estimates.TwoParticle
public import Boltzmann.Kinetic.PaperSolution
public import Boltzmann.Main.CommonClosedTimeTerminalAggregateBoundary
public import Boltzmann.Main.ConcreteModel
public import Boltzmann.Main.InitialMaxwellianSpatialDensityBoundary
public import Boltzmann.Main.Proposition325LayerZeroCumulantExpansionBoundary
public import Boltzmann.Main.Proposition518Equation579AggregateInitialSeriesBoundary
public import Boltzmann.Main.Proposition518Equation579RawAggregateCumulantRepresentation
public import Boltzmann.Main.Proposition518RepresentationNeutralRawAggregateBoundary
public import Boltzmann.Molecule.CumulantFormula
public import Boltzmann.Statistical.CorrelationError

/-!
# Common closed time from terminal neutral data and an initial density cap

## Source map

Definition 1.3 and equations (1.7)--(1.8) and (1.11), printed on page 5,
supply the inherited initial law and hard-sphere correlation.  Definition 1.4
and equations (1.13) and (1.18), printed on page 6, supply the inherited
Boltzmann solution and the correlation-error target.  Equation (1.16), on the
same page, supplies the global Maxwellian premise used by the third theorem in
each analytic-package trio to derive its initial spatial-density cap.  The
first two theorems in each trio instead state that cap directly on `f0`.
Definition 1.6 and equation (1.30), printed on page 13, provide the inherited
time convention.  Equations (1.32) and (1.34), printed on page 14, fix the
hierarchy scales with `A_L = |log epsilon|` and the paper exponent.
Proposition 3.25 and equations (3.14)--(3.19), printed on pages 33--34,
provide the inherited positive-time branch.  The forward raw-aggregate
constructor projects equation (3.15), only the initial-value clause of
equation (3.16), and the zero-layer clause of equation (3.18) from the terminal
neutral view; it does not consume equation (3.17).  In the explicit-raw
endpoints, the fixed-scale aggregate-bound constructor projects only
`initialApproximation`, the initial-value clause of equation (3.16), from the
neutral main estimates and consumes the supplied whole raw representation and
density cap; it consumes neither equation (3.15), the zero-layer clause of
equation (3.18), nor the truncation match.  The later aggregate-to-zero step
projects only equation (3.15) and the zero-layer clause of equation (3.18),
separately consumes the supplied initial-law and original-flow representation
seams, and consumes neither equation (3.16) nor equation (3.17).  The still-
explicit `Proposition325LayerZeroTruncationMatch` is the independent almost-
everywhere seam between the exact and truncated correlations, not the
equation-(3.18) zero-layer clause.
Equation (5.23), printed on page 43, supplies the finite Penrose identity used
inside the forward whole-aggregate constructor.
Proposition 5.16, printed on page 49, supplies the inherited empty-subset
normalization.
Equations (5.70) and (5.74)--(5.80), printed on pages 54--55, motivate the
supplied whole raw aggregate representation.  The corrected selected-forest
route toward equations (5.81)--(5.82), printed on page 56, supplies the
imported aggregate gap rate, while Step 5 on printed page 62 supplies the
excluded-overlap rate.  The existing terminal aggregate theorem then combines
the constructed zero boundary with the positive-time common family, whose
Propositions 6.1--6.3 and equations (6.1)--(6.5), printed on page 61, feed
the inherited Steps 1--5 on printed page 62.

The positive-time analytic input controls the solution only at selected
positive times.  The third theorem in each trio therefore keeps the
independent global equation-(1.16) premise and uses its time-zero
specialization rather than inferring an initial cap from that positive-time
field.

The appended companions change only the positive analytic package from the
ten-field input to `CommonPositiveTimeCoreAnalyticInputs`.  The first core
companion calls the terminal aggregate core theorem; the second constructs
the same whole raw aggregate forward; and the third derives the same initial
spatial-density cap from the supplied paper solution and global Maxwellian
bound.  Intrinsic `fA` measurability and only almost-everywhere solution and
product finiteness are obtained by the downstream positive assembly.  No
representative is changed and no pointwise statement is proved.

## Nonclaims

The first theorem in each of the two analytic-package trios keeps the whole
raw aggregate explicit.  The second constructs that aggregate forward from
the terminal neutral view, independent truncation match, and family law/flow
matches before calling the first.  The third derives only the initial
spatial-density cap from a supplied paper solution and global Maxwellian bound
before calling the second.  None constructs the view, truncation match, family,
analytic inputs, solution, or global Maxwellian premise.  None infers the
global bound from the
selected-time Maxwellian field, projects an aggregate equality to an
individual cumulant, constructs a legacy enumeration payload, or reverses a
representation.  They do not prove printed equation (5.81), complete equation
(5.82), Proposition 5.18, the missing B0 estimate, or Theorem 1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Set Boltzmann.Estimates Boltzmann.Kinetic Boltzmann.Molecule
open scoped ENNReal NNReal

noncomputable section

/-- One common closed-time threshold when the terminal zero branch is supplied
by a truncation match, a whole raw aggregate representation, and an explicit
finite initial spatial-density cap. -/
theorem
    exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_terminalLayerZeroTruncationMatch_of_terminalRawAggregate_of_initialAESpatialDensityBound
    (d L : ℕ) (T : ℝ≥0) (rho : ℝ≥0∞)
    (beta maxwellianA Cstar14 : ℝ)
    (hd : 2 ≤ d) (hT : 0 < T) (hL : 1 ≤ L)
    (hTL : (T : ℝ) < (L : ℝ))
    (hbeta : 0 < beta) (hCstar14 : 0 < Cstar14)
    (hrho_top : rho ≠ ⊤) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (f0 : Boltzmann.Statistical.OneParticleProbabilityDensity d)
        (f : TimeDependentDensity d)
        (originalFlow : Proposition325OriginalFlowRealization d),
        PaperBoltzmannSolution (T : ℝ) (fun z ↦ f0 z) f →
        ∀ (epsilon : ℝ) (hepsilon : 0 < epsilon), epsilon ≤ epsilon0 →
          ∀ (family : CommonPositiveTimeContextFamily
            d L T epsilon beta Cstar14 f0 f originalFlow),
          CommonPositiveTimeAnalyticInputs family maxwellianA →
          Proposition325LayerZeroTruncationMatch
              (family.context ⟨T, hT, le_rfl⟩).data →
          Proposition518Equation579RawAggregateCumulantRepresentation
              (family.context ⟨T, hT, le_rfl⟩).data →
          AESpatialDensityBound
              (fun w ↦ f0 w) rho →
          ∀ (s : ℕ), 1 ≤ s → (s : ℝ) ≤ |Real.log epsilon| →
            ∀ t : ℝ, t ∈ Icc (0 : ℝ) (T : ℝ) →
              Boltzmann.Statistical.correlationErrorL1 epsilon
                  (Boltzmann.Statistical.originalGrandCanonicalEvolution
                    originalFlow.regularity
                    originalFlow.dimension_at_least_two hepsilon f0)
                  s t.toNNReal (f t) ≤
                ENNReal.ofReal
                  (Real.rpow epsilon (paperThetaZero d / 2)) := by
  obtain ⟨epsilonClosed, hepsilonClosed, hclosed⟩ :=
    Boltzmann.Main.exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_terminalLayerZeroTruncationMatch_of_terminalLayerZeroCumulantExpansionBound
      d L T beta maxwellianA Cstar14 hd hT hL hTL hbeta hCstar14
  obtain ⟨epsilonAggregate, hepsilonAggregate, haggregate⟩ :=
    exists_pos_proposition325LayerZeroCumulantExpansionBound_of_commonContext_of_rawAggregate_of_aeSpatialDensityBound_fixedScales
      d L rho hd hrho_top
  let epsilon0 : ℝ := min epsilonClosed epsilonAggregate
  have hepsilon0 : 0 < epsilon0 :=
    lt_min hepsilonClosed hepsilonAggregate
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro f0 f originalFlow solution epsilon hepsilon hepsilonBound family inputs
    htruncation hraw hrho s hs1 hslog t ht
  let terminal : Ioc (0 : ℝ≥0) T := ⟨T, hT, le_rfl⟩
  let ctx := family.context terminal
  have haggregateAtTerminal :
      Proposition325LayerZeroCumulantExpansionBound ctx.data :=
    haggregate ctx (family.layerCount_eq terminal)
      (by
        rw [family.epsilon_eq terminal]
        exact le_trans hepsilonBound (min_le_right _ _))
      (inputs.mainEstimates terminal)
      (by simpa [ctx, terminal] using hraw)
      (by
        have hdensity_eq :
            (family.context terminal).data.initialOneParticleDensity = f0 :=
          ((family.matchesInitialLaw terminal).1).trans
            (family.initialDensity_eq terminal)
        simpa [ctx, hdensity_eq] using hrho)
  exact hclosed f0 f originalFlow solution epsilon hepsilon
    (le_trans hepsilonBound (min_le_left _ _)) family inputs
    (by simpa [ctx, terminal] using htruncation)
    (by simpa [ctx, terminal] using haggregateAtTerminal)
    s hs1 hslog t ht

/-- One common closed-time threshold whose terminal whole raw aggregate is
constructed forward from the common neutral view and family law/flow data.
The truncation match and finite initial spatial-density cap remain explicit. -/
theorem
    exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_terminalLayerZeroTruncationMatch_of_initialAESpatialDensityBound
    (d L : ℕ) (T : ℝ≥0) (rho : ℝ≥0∞)
    (beta maxwellianA Cstar14 : ℝ)
    (hd : 2 ≤ d) (hT : 0 < T) (hL : 1 ≤ L)
    (hTL : (T : ℝ) < (L : ℝ))
    (hbeta : 0 < beta) (hCstar14 : 0 < Cstar14)
    (hrho_top : rho ≠ ⊤) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (f0 : Boltzmann.Statistical.OneParticleProbabilityDensity d)
        (f : TimeDependentDensity d)
        (originalFlow : Proposition325OriginalFlowRealization d),
        PaperBoltzmannSolution (T : ℝ) (fun z ↦ f0 z) f →
        ∀ (epsilon : ℝ) (hepsilon : 0 < epsilon), epsilon ≤ epsilon0 →
          ∀ (family : CommonPositiveTimeContextFamily
            d L T epsilon beta Cstar14 f0 f originalFlow),
          CommonPositiveTimeAnalyticInputs family maxwellianA →
          Proposition325LayerZeroTruncationMatch
              (family.context ⟨T, hT, le_rfl⟩).data →
          AESpatialDensityBound (fun w ↦ f0 w) rho →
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
    exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_terminalLayerZeroTruncationMatch_of_terminalRawAggregate_of_initialAESpatialDensityBound
      d L T rho beta maxwellianA Cstar14 hd hT hL hTL hbeta hCstar14
      hrho_top
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro f0 f originalFlow solution epsilon hepsilon hepsilonBound family inputs
    htruncation hrho s hs1 hslog t ht
  let terminal : Ioc (0 : ℝ≥0) T := ⟨T, hT, le_rfl⟩
  have hraw :
      Proposition518Equation579RawAggregateCumulantRepresentation
        (family.context terminal).data :=
    proposition518Equation579RawAggregateCumulantRepresentation_of_representationNeutralConsumerView
      (inputs.mainEstimates terminal).proposition325
      (by simpa [terminal] using htruncation)
      (family.matchesOriginalFlow terminal)
      (family.matchesInitialLaw terminal)
  exact hclosed f0 f originalFlow solution epsilon hepsilon hepsilonBound
    family inputs htruncation (by simpa [terminal] using hraw) hrho
    s hs1 hslog t ht

/-- One common closed-time threshold whose finite initial spatial-density cap
is derived from a supplied paper solution and global equation-(1.16)
Maxwellian bound.  The terminal truncation match remains explicit. -/
theorem
    exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_terminalLayerZeroTruncationMatch_of_paperSolution_maxwellianEssSupBound
    (d L : ℕ) (T : ℝ≥0) (beta maxwellianA Cstar14 : ℝ)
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
          Proposition325LayerZeroTruncationMatch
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
  let rho : ℝ≥0∞ :=
    ENNReal.ofReal maxwellianA * gaussianMass (2 * beta) d
  have htwoBeta : 0 < 2 * beta := mul_pos (by norm_num) hbeta
  have hrho_top : rho ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (gaussianMass_ne_top htwoBeta d)
  obtain ⟨epsilon0, hepsilon0, hterminal⟩ :=
    exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_terminalLayerZeroTruncationMatch_of_initialAESpatialDensityBound
      d L T rho beta maxwellianA Cstar14 hd hT hL hTL hbeta hCstar14
      hrho_top
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro f0 f originalFlow solution hmax epsilon hepsilon hepsilonBound family
    inputs htruncation s hs1 hslog t ht
  exact hterminal f0 f originalFlow solution epsilon hepsilon hepsilonBound
    family inputs htruncation
      (aeSpatialDensityBound_initial_of_paperSolution_maxwellianEssSupBound
        (show (0 : ℝ) ≤ (T : ℝ) by positivity) f0 solution hmax)
    s hs1 hslog t ht

/-- The explicit terminal raw-aggregate and spatial-density endpoint with the
positive branch consuming the AE-minimal eight-field analytic core. -/
theorem
    exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_terminalLayerZeroTruncationMatch_of_terminalRawAggregate_of_initialAESpatialDensityBound_of_coreAnalyticInputs
    (d L : ℕ) (T : ℝ≥0) (rho : ℝ≥0∞)
    (beta maxwellianA Cstar14 : ℝ)
    (hd : 2 ≤ d) (hT : 0 < T) (hL : 1 ≤ L)
    (hTL : (T : ℝ) < (L : ℝ))
    (hbeta : 0 < beta) (hCstar14 : 0 < Cstar14)
    (hrho_top : rho ≠ ⊤) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (f0 : Boltzmann.Statistical.OneParticleProbabilityDensity d)
        (f : TimeDependentDensity d)
        (originalFlow : Proposition325OriginalFlowRealization d),
        PaperBoltzmannSolution (T : ℝ) (fun z ↦ f0 z) f →
        ∀ (epsilon : ℝ) (hepsilon : 0 < epsilon), epsilon ≤ epsilon0 →
          ∀ (family : CommonPositiveTimeContextFamily
            d L T epsilon beta Cstar14 f0 f originalFlow),
          CommonPositiveTimeCoreAnalyticInputs family maxwellianA →
          Proposition325LayerZeroTruncationMatch
              (family.context ⟨T, hT, le_rfl⟩).data →
          Proposition518Equation579RawAggregateCumulantRepresentation
              (family.context ⟨T, hT, le_rfl⟩).data →
          AESpatialDensityBound
              (fun w ↦ f0 w) rho →
          ∀ (s : ℕ), 1 ≤ s → (s : ℝ) ≤ |Real.log epsilon| →
            ∀ t : ℝ, t ∈ Icc (0 : ℝ) (T : ℝ) →
              Boltzmann.Statistical.correlationErrorL1 epsilon
                  (Boltzmann.Statistical.originalGrandCanonicalEvolution
                    originalFlow.regularity
                    originalFlow.dimension_at_least_two hepsilon f0)
                  s t.toNNReal (f t) ≤
                ENNReal.ofReal
                  (Real.rpow epsilon (paperThetaZero d / 2)) := by
  obtain ⟨epsilonClosed, hepsilonClosed, hclosed⟩ :=
    Boltzmann.Main.exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_terminalLayerZeroTruncationMatch_of_terminalLayerZeroCumulantExpansionBound_of_coreAnalyticInputs
      d L T beta maxwellianA Cstar14 hd hT hL hTL hbeta hCstar14
  obtain ⟨epsilonAggregate, hepsilonAggregate, haggregate⟩ :=
    exists_pos_proposition325LayerZeroCumulantExpansionBound_of_commonContext_of_rawAggregate_of_aeSpatialDensityBound_fixedScales
      d L rho hd hrho_top
  let epsilon0 : ℝ := min epsilonClosed epsilonAggregate
  have hepsilon0 : 0 < epsilon0 :=
    lt_min hepsilonClosed hepsilonAggregate
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro f0 f originalFlow solution epsilon hepsilon hepsilonBound family inputs
    htruncation hraw hrho s hs1 hslog t ht
  let terminal : Ioc (0 : ℝ≥0) T := ⟨T, hT, le_rfl⟩
  let ctx := family.context terminal
  have haggregateAtTerminal :
      Proposition325LayerZeroCumulantExpansionBound ctx.data :=
    haggregate ctx (family.layerCount_eq terminal)
      (by
        rw [family.epsilon_eq terminal]
        exact le_trans hepsilonBound (min_le_right _ _))
      (inputs.mainEstimates terminal)
      (by simpa [ctx, terminal] using hraw)
      (by
        have hdensity_eq :
            (family.context terminal).data.initialOneParticleDensity = f0 :=
          ((family.matchesInitialLaw terminal).1).trans
            (family.initialDensity_eq terminal)
        simpa [ctx, hdensity_eq] using hrho)
  exact hclosed f0 f originalFlow solution epsilon hepsilon
    (le_trans hepsilonBound (min_le_left _ _)) family inputs
    (by simpa [ctx, terminal] using htruncation)
    (by simpa [ctx, terminal] using haggregateAtTerminal)
    s hs1 hslog t ht

/-- The terminal raw aggregate is constructed from the neutral view while the
initial spatial-density cap remains explicit and the positive branch consumes
the AE-minimal eight-field analytic core. -/
theorem
    exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_terminalLayerZeroTruncationMatch_of_initialAESpatialDensityBound_of_coreAnalyticInputs
    (d L : ℕ) (T : ℝ≥0) (rho : ℝ≥0∞)
    (beta maxwellianA Cstar14 : ℝ)
    (hd : 2 ≤ d) (hT : 0 < T) (hL : 1 ≤ L)
    (hTL : (T : ℝ) < (L : ℝ))
    (hbeta : 0 < beta) (hCstar14 : 0 < Cstar14)
    (hrho_top : rho ≠ ⊤) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (f0 : Boltzmann.Statistical.OneParticleProbabilityDensity d)
        (f : TimeDependentDensity d)
        (originalFlow : Proposition325OriginalFlowRealization d),
        PaperBoltzmannSolution (T : ℝ) (fun z ↦ f0 z) f →
        ∀ (epsilon : ℝ) (hepsilon : 0 < epsilon), epsilon ≤ epsilon0 →
          ∀ (family : CommonPositiveTimeContextFamily
            d L T epsilon beta Cstar14 f0 f originalFlow),
          CommonPositiveTimeCoreAnalyticInputs family maxwellianA →
          Proposition325LayerZeroTruncationMatch
              (family.context ⟨T, hT, le_rfl⟩).data →
          AESpatialDensityBound (fun w ↦ f0 w) rho →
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
    exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_terminalLayerZeroTruncationMatch_of_terminalRawAggregate_of_initialAESpatialDensityBound_of_coreAnalyticInputs
      d L T rho beta maxwellianA Cstar14 hd hT hL hTL hbeta hCstar14
      hrho_top
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro f0 f originalFlow solution epsilon hepsilon hepsilonBound family inputs
    htruncation hrho s hs1 hslog t ht
  let terminal : Ioc (0 : ℝ≥0) T := ⟨T, hT, le_rfl⟩
  have hraw :
      Proposition518Equation579RawAggregateCumulantRepresentation
        (family.context terminal).data :=
    proposition518Equation579RawAggregateCumulantRepresentation_of_representationNeutralConsumerView
      (inputs.mainEstimates terminal).proposition325
      (by simpa [terminal] using htruncation)
      (family.matchesOriginalFlow terminal)
      (family.matchesInitialLaw terminal)
  exact hclosed f0 f originalFlow solution epsilon hepsilon hepsilonBound
    family inputs htruncation (by simpa [terminal] using hraw) hrho
    s hs1 hslog t ht

/-- The initial spatial-density cap is derived from the paper solution and
global equation-(1.16) bound while the positive branch consumes the
AE-minimal eight-field analytic core. -/
theorem
    exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_terminalLayerZeroTruncationMatch_of_paperSolution_maxwellianEssSupBound_of_coreAnalyticInputs
    (d L : ℕ) (T : ℝ≥0) (beta maxwellianA Cstar14 : ℝ)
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
          Proposition325LayerZeroTruncationMatch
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
  let rho : ℝ≥0∞ :=
    ENNReal.ofReal maxwellianA * gaussianMass (2 * beta) d
  have htwoBeta : 0 < 2 * beta := mul_pos (by norm_num) hbeta
  have hrho_top : rho ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (gaussianMass_ne_top htwoBeta d)
  obtain ⟨epsilon0, hepsilon0, hterminal⟩ :=
    exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_terminalLayerZeroTruncationMatch_of_initialAESpatialDensityBound_of_coreAnalyticInputs
      d L T rho beta maxwellianA Cstar14 hd hT hL hTL hbeta hCstar14
      hrho_top
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro f0 f originalFlow solution hmax epsilon hepsilon hepsilonBound family
    inputs htruncation s hs1 hslog t ht
  exact hterminal f0 f originalFlow solution epsilon hepsilon hepsilonBound
    family inputs htruncation
      (aeSpatialDensityBound_initial_of_paperSolution_maxwellianEssSupBound
        (show (0 : ℝ) ≤ (T : ℝ) by positivity) f0 solution hmax)
    s hs1 hslog t ht

end

end Boltzmann.Main

#print axioms Boltzmann.Main.exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_terminalLayerZeroTruncationMatch_of_terminalRawAggregate_of_initialAESpatialDensityBound
#print axioms Boltzmann.Main.exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_terminalLayerZeroTruncationMatch_of_initialAESpatialDensityBound
#print axioms Boltzmann.Main.exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_terminalLayerZeroTruncationMatch_of_paperSolution_maxwellianEssSupBound
#print axioms Boltzmann.Main.exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_terminalLayerZeroTruncationMatch_of_terminalRawAggregate_of_initialAESpatialDensityBound_of_coreAnalyticInputs
#print axioms Boltzmann.Main.exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_terminalLayerZeroTruncationMatch_of_initialAESpatialDensityBound_of_coreAnalyticInputs
#print axioms Boltzmann.Main.exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_terminalLayerZeroTruncationMatch_of_paperSolution_maxwellianEssSupBound_of_coreAnalyticInputs
