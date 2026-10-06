module

public import Boltzmann.Basic.Definition16Sequences
public import Boltzmann.Estimates.PositiveTimeCommonContextFamily
public import Boltzmann.Kinetic.PaperSolution
public import Boltzmann.Main.StatementCandidate
public import Boltzmann.Main.ZeroTimeCorrelationBoundary
public import Boltzmann.Molecule.CumulantFormula
public import Boltzmann.Statistical.CorrelationError

/-!
# Representation-neutral raw closed-time context families

This module combines both the original and AE-minimal common positive-time
family theorems with an explicit `ZeroTimeCorrelationBound` and the printed
initial condition, supplied either through `PaperBoltzmannSolution` or as its
exact initial-value equality.  One threshold controls the raw equation-(1.18)
`correlationErrorL1` on the real interval `[0, T]`; its nonnegative-real time
argument is exactly `Real.toNNReal t`.

The direct map is Definition 1.3 and equations (1.7)--(1.8), together with
equation (1.11), on printed page 5; Definition 1.4 and equations (1.13),
(1.16), and (1.18) on printed page 6; Definition 1.6 and equation (1.30) on
printed page 13; equations (1.32) and (1.34) on printed page 14; Proposition
3.25 and equations (3.14)--(3.19) on printed pages 33--34; Proposition 5.16
on printed page 49; Proposition 5.18 on printed pages 54--56 as the still-
unconstructed source of the zero boundary; Propositions 6.1--6.3 and
equations (6.1)--(6.5) on printed page 61; and positive-time Steps 1--5 plus
the zero/positive-time split on printed page 62.  The family and closed-time
packaging are Lean-derived and are not verbatim paper statements.

The positive threshold precedes the initial density, solution, original flow,
paper-solution proof or exact initial equality, epsilon, zero boundary, common
family, and analytic inputs.  The original theorem retains its ten-field
package.  The first companion changes only that package to the committed
eight-field core: its positive branch still inherits the selected-time
equation-(1.16) input and obtains intrinsic `fA` measurability and only
almost-everywhere solution/product finiteness downstream, without changing a
representative or proving a pointwise statement.  The final companion also
replaces the paper-solution package by the exact equation-(1.13) initial-value
identity.  Its positive branch is unchanged; at zero it consumes only that
identity and the explicit zero boundary, not collision finiteness or the
characteristic differential equation.

The zero boundary remains explicit and is not inferred from an aggregate
identity.  The exact initial equality is not inferred from the family or its
initial-law compatibility fields.  None of the three theorems constructs any
later object or analytic proof,
chooses a hierarchy, proves the equation-(1.30) subdivision, recovers the two
deleted stronger fields, or introduces a legacy context, reverse
representation, Formulae reconstruction, or aggregate-to-termwise
implication.  They do not prove Proposition 5.18, `B0`, the actual
Maxwellian-amplitude identification, the allowed parameter dependencies, or
Theorem 1.  The downstream terminal/raw/canonical composition and the
independent initial spatial-density bridge still consume the full paper
solution and are not migrated here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Set Boltzmann.Kinetic Boltzmann.Molecule
open scoped ENNReal NNReal

noncomputable section

/-- One threshold controls the raw equation-(1.18) error on `[0, T]` once an
explicit zero boundary and every common positive-time input are supplied. -/
theorem exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_zeroBoundary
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
          ZeroTimeCorrelationBound epsilon hepsilon f0
            originalFlow.regularity originalFlow.dimension_at_least_two →
          ∀ (family : Boltzmann.Estimates.CommonPositiveTimeContextFamily
            d L T epsilon beta Cstar14 f0 f originalFlow),
          Boltzmann.Estimates.CommonPositiveTimeAnalyticInputs
              family maxwellianA →
          ∀ (s : ℕ), 1 ≤ s → (s : ℝ) ≤ |Real.log epsilon| →
            ∀ t : ℝ, t ∈ Icc (0 : ℝ) (T : ℝ) →
              Boltzmann.Statistical.correlationErrorL1 epsilon
                  (Boltzmann.Statistical.originalGrandCanonicalEvolution
                    originalFlow.regularity
                    originalFlow.dimension_at_least_two hepsilon f0)
                  s t.toNNReal (f t) ≤
                ENNReal.ofReal
                  (Real.rpow epsilon (paperThetaZero d / 2)) := by
  obtain ⟨epsilon0, hepsilon0, hpositive⟩ :=
    Boltzmann.Estimates.exists_pos_commonCorrelationErrorL1_positiveTime_le_paperTheta_of_contextFamily
      d L T beta maxwellianA Cstar14 hd hT hL hTL hbeta hCstar14
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro f0 f originalFlow solution epsilon hepsilon hepsilon_le hzero family
    inputs s hs1 hslog t ht
  by_cases ht_zero : t = 0
  · subst t
    have hbound := hzero s hs1 hslog
    simpa only [Real.toNNReal_zero, solution.initial_eq,
      Boltzmann.paperTheta_eq_paperThetaZero_div_two] using hbound
  · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht_zero)
    let tNN : ℝ≥0 := t.toNNReal
    have htNN_pos : (0 : ℝ≥0) < tNN := by
      exact Real.toNNReal_pos.mpr ht_pos
    have htNN_le : tNN ≤ T := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal t ht.1]
      exact ht.2
    let tPositive : Ioc (0 : ℝ≥0) T :=
      ⟨tNN, htNN_pos, htNN_le⟩
    have hbound :=
      hpositive f0 f originalFlow epsilon hepsilon hepsilon_le family inputs
        s hs1 hslog tPositive
    simpa [tPositive, tNN, Real.coe_toNNReal t ht.1] using hbound

/-- The same raw closed-time threshold with the positive branch consuming
the AE-minimal eight-field analytic core.  The zero boundary stays explicit. -/
theorem
    exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_zeroBoundary_of_coreAnalyticInputs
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
          ZeroTimeCorrelationBound epsilon hepsilon f0
            originalFlow.regularity originalFlow.dimension_at_least_two →
          ∀ (family : Boltzmann.Estimates.CommonPositiveTimeContextFamily
            d L T epsilon beta Cstar14 f0 f originalFlow),
          Boltzmann.Estimates.CommonPositiveTimeCoreAnalyticInputs
              family maxwellianA →
          ∀ (s : ℕ), 1 ≤ s → (s : ℝ) ≤ |Real.log epsilon| →
            ∀ t : ℝ, t ∈ Icc (0 : ℝ) (T : ℝ) →
              Boltzmann.Statistical.correlationErrorL1 epsilon
                  (Boltzmann.Statistical.originalGrandCanonicalEvolution
                    originalFlow.regularity
                    originalFlow.dimension_at_least_two hepsilon f0)
                  s t.toNNReal (f t) ≤
                ENNReal.ofReal
                  (Real.rpow epsilon (paperThetaZero d / 2)) := by
  obtain ⟨epsilon0, hepsilon0, hpositive⟩ :=
    Boltzmann.Estimates.exists_pos_commonCorrelationErrorL1_positiveTime_le_paperTheta_of_contextFamily_of_coreAnalyticInputs
      d L T beta maxwellianA Cstar14 hd hT hL hTL hbeta hCstar14
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro f0 f originalFlow solution epsilon hepsilon hepsilon_le hzero family
    inputs s hs1 hslog t ht
  by_cases ht_zero : t = 0
  · subst t
    have hbound := hzero s hs1 hslog
    simpa only [Real.toNNReal_zero, solution.initial_eq,
      Boltzmann.paperTheta_eq_paperThetaZero_div_two] using hbound
  · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht_zero)
    let tNN : ℝ≥0 := t.toNNReal
    have htNN_pos : (0 : ℝ≥0) < tNN := by
      exact Real.toNNReal_pos.mpr ht_pos
    have htNN_le : tNN ≤ T := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal t ht.1]
      exact ht.2
    let tPositive : Ioc (0 : ℝ≥0) T :=
      ⟨tNN, htNN_pos, htNN_le⟩
    have hbound :=
      hpositive f0 f originalFlow epsilon hepsilon hepsilon_le family inputs
        s hs1 hslog tPositive
    simpa [tPositive, tNN, Real.coe_toNNReal t ht.1] using hbound

/-- The AE-minimal raw closed-time threshold needs only the exact initial-value
identity from the paper-solution package.  The zero boundary stays explicit. -/
theorem
    exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_zeroBoundary_of_initial_eq_of_coreAnalyticInputs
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
          ZeroTimeCorrelationBound epsilon hepsilon f0
            originalFlow.regularity originalFlow.dimension_at_least_two →
          ∀ (family : Boltzmann.Estimates.CommonPositiveTimeContextFamily
            d L T epsilon beta Cstar14 f0 f originalFlow),
          Boltzmann.Estimates.CommonPositiveTimeCoreAnalyticInputs
              family maxwellianA →
          ∀ (s : ℕ), 1 ≤ s → (s : ℝ) ≤ |Real.log epsilon| →
            ∀ t : ℝ, t ∈ Icc (0 : ℝ) (T : ℝ) →
              Boltzmann.Statistical.correlationErrorL1 epsilon
                  (Boltzmann.Statistical.originalGrandCanonicalEvolution
                    originalFlow.regularity
                    originalFlow.dimension_at_least_two hepsilon f0)
                  s t.toNNReal (f t) ≤
                ENNReal.ofReal
                  (Real.rpow epsilon (paperThetaZero d / 2)) := by
  obtain ⟨epsilon0, hepsilon0, hpositive⟩ :=
    Boltzmann.Estimates.exists_pos_commonCorrelationErrorL1_positiveTime_le_paperTheta_of_contextFamily_of_coreAnalyticInputs
      d L T beta maxwellianA Cstar14 hd hT hL hTL hbeta hCstar14
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro f0 f originalFlow hinitial epsilon hepsilon hepsilon_le hzero family
    inputs s hs1 hslog t ht
  by_cases ht_zero : t = 0
  · subst t
    have hbound := hzero s hs1 hslog
    simpa only [Real.toNNReal_zero, hinitial,
      Boltzmann.paperTheta_eq_paperThetaZero_div_two] using hbound
  · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht_zero)
    let tNN : ℝ≥0 := t.toNNReal
    have htNN_pos : (0 : ℝ≥0) < tNN := by
      exact Real.toNNReal_pos.mpr ht_pos
    have htNN_le : tNN ≤ T := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal t ht.1]
      exact ht.2
    let tPositive : Ioc (0 : ℝ≥0) T :=
      ⟨tNN, htNN_pos, htNN_le⟩
    have hbound :=
      hpositive f0 f originalFlow epsilon hepsilon hepsilon_le family inputs
        s hs1 hslog tPositive
    simpa [tPositive, tNN, Real.coe_toNNReal t ht.1] using hbound

end

end Boltzmann.Main

#print axioms Boltzmann.Main.exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_zeroBoundary
#print axioms Boltzmann.Main.exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_zeroBoundary_of_coreAnalyticInputs
#print axioms Boltzmann.Main.exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_zeroBoundary_of_initial_eq_of_coreAnalyticInputs
