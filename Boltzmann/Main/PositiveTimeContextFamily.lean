module

public import Boltzmann.Estimates.FinalTimeRepresentationBridge
public import Boltzmann.Main.FinalLayerPaperRateThresholdBridge

/-!
# Positive-time context families

This module packages the still-external context and analytic data needed to
apply the selected-final-time estimate at every supplied positive time.  The
capstone fixes a positive horizon `T` and a positive integer `L`, uses the
literal Definition-1.6 width `T / L` as the bounded-width threshold, and
transports each context's selected layer time back to its index `t`.

It does not choose `L`, construct any context or analytic field, prove the
family is consistent beyond the displayed equalities, or treat `t = 0`.  Its
time index is the nonnegative-real interval `(0, T]`, not a real closed
interval containing zero.

In particular, the module constructs no family, `MainEstimates`,
all-dimensional remainder estimate, Maxwellian estimate or sign condition on
`maxwellianA`, `B0`, gradient-bound premise, or Boltzmann solution premise.
The conclusion concerns the one generated original hard-sphere evolution
packaged by the family, not an arbitrary external evolution.  The allowed
dependencies of `L` and `Cstar14` remain unresolved, so this is not the
allowed-dependency conclusion of Theorem 1.
-/

@[expose] public section

namespace Boltzmann.Main

open Set MeasureTheory Boltzmann.Kinetic Boltzmann.Molecule
open scoped ENNReal NNReal

noncomputable section

private theorem originalGrandCanonicalEvolution_eq_of_epsilon_density_eq
    {d : ℕ}
    (regularity : Boltzmann.HardSphere.OriginalHardSphereRegularityInput)
    (hd : 2 ≤ d) {epsilon epsilon' : ℝ}
    (hepsilon : 0 < epsilon) (hepsilon' : 0 < epsilon')
    {f0 f0' : Boltzmann.Statistical.OneParticleProbabilityDensity d}
    (heq : epsilon = epsilon') (hf0 : f0 = f0') :
    Boltzmann.Statistical.originalGrandCanonicalEvolution
        regularity hd hepsilon f0 =
      Boltzmann.Statistical.originalGrandCanonicalEvolution
        regularity hd hepsilon' f0' := by
  subst epsilon'
  subst f0'
  rfl

/-- A family of compatible main-estimate contexts representing every supplied
positive time in `(0, T]` with the same theorem-facing data.  Its dependent
initial law matches both the fixed density and each context's Section-4--5
data, and the same original flow realizes every correlation family. -/
structure PositiveTimeContextFamily
    (d L : ℕ) (T : ℝ≥0) (epsilon beta Cstar14 : ℝ)
    (f0 : Boltzmann.Statistical.OneParticleProbabilityDensity d)
    (f : TimeDependentDensity d)
    (originalFlow : Proposition325OriginalFlowRealization d) where
  context : Ioc (0 : ℝ≥0) T → Boltzmann.Estimates.MainEstimateContext d
  layerCount_eq : ∀ t, (context t).layerCount = L
  tau_eq_div : ∀ t,
    (context t).parameters.tau.1 = t.1 / (L : ℝ≥0)
  epsilon_eq : ∀ t, (context t).parameters.epsilon = epsilon
  beta_eq : ∀ t, (context t).beta = beta
  Cstar14_eq : ∀ t, (context t).Cstar 14 = Cstar14
  solution_eq : ∀ t, (context t).solution = f
  initial : ∀ t, Proposition325InitialLaw d (context t).parameters
  initialDensity_eq : ∀ t, (initial t).oneParticleDensity = f0
  matchesInitialLaw : ∀ t,
    (context t).data.MatchesInitialLaw (initial t)
  matchesOriginalFlow : ∀ t,
    (context t).data.MatchesOriginalFlow (initial t) originalFlow

/-- The exact later analytic premises of the selected-final-time theorem,
uniformly packaged over the positive-time context family.  The fields that
depend on particle number are required only on the paper-admissible range
`1 <= s <= |log epsilon|`. -/
structure PositiveTimeAnalyticInputs
    {d L : ℕ} {T : ℝ≥0} {epsilon beta Cstar14 : ℝ}
    {f0 : Boltzmann.Statistical.OneParticleProbabilityDensity d}
    {f : TimeDependentDensity d}
    {originalFlow : Proposition325OriginalFlowRealization d}
    (family : PositiveTimeContextFamily d L T epsilon beta Cstar14
      f0 f originalFlow)
    (maxwellianA : ℝ) : Prop where
  mainEstimates : ∀ t,
    Boltzmann.Estimates.MainEstimates (family.context t)
  errorOne_aemeasurable : ∀ t (s : ℕ), 1 ≤ s →
    (s : ℝ) ≤ |Real.log epsilon| → ∀ ell,
      AEMeasurable
        (fun z : PaperConfiguration d s ↦
          ENNReal.ofReal
            |(family.context t).data.errorOne s
              ((family.context t).parameters.layerTime ell) z|) volume
  truncatedCorrelation_aemeasurable : ∀ t (s : ℕ), 1 ≤ s →
    (s : ℝ) ≤ |Real.log epsilon| →
      AEMeasurable
        ((family.context t).data.truncatedCorrelation s
          (family.context t).parameters.finalTime) volume
  fA_measurable : ∀ t,
    Measurable
      ((family.context t).data.fA
        ((family.context t).parameters.layerTime
          (family.context t).layerCount))
  cumulant_measurable : ∀ t (s : ℕ), 1 ≤ s →
    (s : ℝ) ≤ |Real.log epsilon| →
      ∀ H : PaperLabelSubset s, H.1.Nonempty →
        Measurable
          ((family.context t).data.cumulant H.1
            ((family.context t).parameters.layerTime
              (family.context t).layerCount))
  remainderL1 : ∀ t,
    Boltzmann.Estimates.Proposition61L1RemainderBoundAt
      (family.context t) (family.context t).layerCount
  solution_measurable : ∀ t,
    Measurable
      ((family.context t).solution
        ((family.context t).time (family.context t).layerCount))
  solution_ne_top : ∀ t z,
    (family.context t).solution
      ((family.context t).time (family.context t).layerCount) z ≠ ⊤
  solution_mass : ∀ t,
    (∫⁻ z : Boltzmann.PhasePoint d,
      (family.context t).solution
        ((family.context t).time (family.context t).layerCount) z ∂volume) = 1
  maxwellian_bound : ∀ t,
    essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight (2 * (family.context t).beta) z *
        (family.context t).solution
          ((family.context t).time (family.context t).layerCount) z) volume ≤
      ENNReal.ofReal maxwellianA

/-- A positive horizon strictly below the positive layer count makes `T / L`
a valid upper width.  One scalar threshold then gives the exact paper-rate
conclusion at every supplied positive time represented by the family.  The
common model, density, solution and original flow precede the later epsilon;
the epsilon-dependent context family and analytic inputs follow it. -/
theorem exists_pos_concreteMainStatementModel_correlationError_positiveTime_le_paperTheta_of_contextFamily
    (d L : ℕ) (T : ℝ≥0)
    (beta maxwellianA Cstar14 : ℝ)
    (hd : 2 ≤ d) (hT : 0 < T) (hL : 1 ≤ L)
    (hTL : (T : ℝ) < (L : ℝ))
    (hbeta : 0 < beta) (hCstar14 : 0 < Cstar14) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (gradientBound : ℝ → ℝ → NonnegativePhaseDensity d → Prop)
        (f0 : Boltzmann.Statistical.OneParticleProbabilityDensity d)
        (f : TimeDependentDensity d)
        (originalFlow : Proposition325OriginalFlowRealization d)
        (epsilon : ℝ) (hepsilon : 0 < epsilon), epsilon ≤ epsilon0 →
          ∀ (family : PositiveTimeContextFamily d L T epsilon beta Cstar14
            f0 f originalFlow),
          PositiveTimeAnalyticInputs family maxwellianA →
          ∀ (s : ℕ), 1 ≤ s → (s : ℝ) ≤ |Real.log epsilon| →
            ∀ t : Ioc (0 : ℝ≥0) T,
              (concreteMainStatementModel gradientBound).correlationError
                  (Boltzmann.Statistical.originalGrandCanonicalEvolution
                    originalFlow.regularity
                    originalFlow.dimension_at_least_two
                    hepsilon f0)
                  epsilon s (t.1 : ℝ) (fun z ↦ f0 z) f ≤
                Real.rpow epsilon (paperTheta d) := by
  have hLnn : (0 : ℝ≥0) < (L : ℝ≥0) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hL)
  let tauMax : PositiveLayerWidth := ⟨T / (L : ℝ≥0), div_pos hT hLnn⟩
  have htauMax_one : (((tauMax.1 : NNReal) : ℝ)) < 1 := by
    change (T : ℝ) / (L : ℝ) < 1
    exact (div_lt_one (by exact_mod_cast hLnn)).2 hTL
  obtain ⟨epsilon0, hepsilon0, hthreshold⟩ :=
    exists_pos_concreteMainStatementModel_correlationError_selectedFinalTime_le_paperTheta_boundedWidth_paperRates_of_remainderL1
      d L tauMax beta maxwellianA Cstar14 hd hL htauMax_one hbeta hCstar14
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro gradientBound f0 f originalFlow epsilon hepsilon hepsilon_le
    family inputs s hs1 hslog t
  let ctx := family.context t
  have hctxL : ctx.layerCount = L := family.layerCount_eq t
  have htau_nn : ctx.parameters.tau.1 ≤ tauMax.1 := by
    change ctx.parameters.tau.1 ≤ T / (L : ℝ≥0)
    rw [family.tau_eq_div t]
    exact (div_le_div_iff_of_pos_right hLnn).2 t.2.2
  have htau_real :
      (((ctx.parameters.tau.1 : NNReal) : ℝ)) ≤
        (((tauMax.1 : NNReal) : ℝ)) := by
    exact_mod_cast htau_nn
  have hepsilon_ctx : ctx.parameters.epsilon ≤ epsilon0 := by
    rw [family.epsilon_eq t]
    exact hepsilon_le
  have hslog_ctx :
      (s : ℝ) ≤ |Real.log ctx.parameters.epsilon| := by
    rw [family.epsilon_eq t]
    exact hslog
  have htau_ctx :
      ctx.parameters.tau.1 = t.1 / (ctx.layerCount : ℝ≥0) := by
    rw [family.tau_eq_div t, hctxL]
  have hselected : ctx.time ctx.layerCount = (t.1 : ℝ) :=
    ctx.selectedTime_eq_of_tau_eq_div t.1 htau_ctx
  have hepsilon_eq : ctx.parameters.epsilon = epsilon :=
    family.epsilon_eq t
  have hinitial_eq : (family.initial t).oneParticleDensity = f0 :=
    family.initialDensity_eq t
  have hsolution_eq : ctx.solution = f := family.solution_eq t
  have hevolution :
      Boltzmann.Statistical.originalGrandCanonicalEvolution
          originalFlow.regularity originalFlow.dimension_at_least_two
          ctx.parameters.epsilon_positive
          (family.initial t).oneParticleDensity =
        Boltzmann.Statistical.originalGrandCanonicalEvolution
          originalFlow.regularity originalFlow.dimension_at_least_two
          hepsilon f0 :=
    originalGrandCanonicalEvolution_eq_of_epsilon_density_eq
      originalFlow.regularity originalFlow.dimension_at_least_two
      ctx.parameters.epsilon_positive hepsilon hepsilon_eq hinitial_eq
  have hbound :=
    hthreshold ctx hctxL htau_real (family.beta_eq t)
      (family.Cstar14_eq t) hepsilon_ctx gradientBound
      (inputs.mainEstimates t) (family.initial t) originalFlow
      (family.matchesOriginalFlow t) s hs1 hslog_ctx
      (inputs.errorOne_aemeasurable t s hs1 hslog)
      (inputs.truncatedCorrelation_aemeasurable t s hs1 hslog)
      (inputs.fA_measurable t)
      (inputs.cumulant_measurable t s hs1 hslog)
      (inputs.remainderL1 t) (inputs.solution_measurable t)
      (inputs.solution_ne_top t) (inputs.solution_mass t)
      (inputs.maxwellian_bound t)
  rw [hevolution] at hbound
  simpa only [hepsilon_eq, hinitial_eq, hselected, hsolution_eq] using hbound

end

end Boltzmann.Main
