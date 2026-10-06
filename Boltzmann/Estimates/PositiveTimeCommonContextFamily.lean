module

public import Boltzmann.Basic.Definition16Sequences
public import Boltzmann.Estimates.FinalTimeCommonContextBridge
public import Boltzmann.Estimates.PageSixtyTwoCommonPaperRateConsumer
public import Boltzmann.Estimates.PageSixtyTwoCommonRemainderL1Boundary
public import Boltzmann.Estimates.Proposition325ExactRootFiberMainEstimateContextBoundary
public import Boltzmann.Estimates.Proposition325RepresentationNeutralMainEstimates
public import Boltzmann.Kinetic.BolNorm
public import Boltzmann.Molecule.AssociatedTransport
public import Boltzmann.Molecule.CumulantFormula
public import Boltzmann.Statistical.CorrelationError

/-!
# Representation-neutral positive-time context families

This module packages common contexts and both the original and AE-minimal
analytic premises of the selected-final-time consumer over the positive
interval `(0, T]`.  It uses only the common remainder boundary and
representation-neutral estimate bundle.  The family supplies, rather than
constructs, every context and analytic proof.  The width identity is exactly
equation (1.30) of Definition 1.6 on printed page 13.  Equation (1.30) also
displays the interval subdivision; these theorems transport only the supplied
`tau = t / L` identity to the selected terminal time and do not prove that
subdivision.
The inherited estimate has source map equations (1.16) and (1.18), printed
page 6; Definition 1.6 and equation (1.30), printed page 13; equations (1.32)
and (1.34), printed page 14; Proposition 3.25 and equations (3.14)--(3.19),
printed pages 33--34; Proposition 5.16, printed page 49; Propositions 6.1--6.3
and equations (6.1)--(6.5), printed page 61; and the positive-time Steps 1--5
on printed page 62.  The family structures and quantified common threshold
are Lean packaging and are not stated verbatim in the paper.

Both estimate theorems keep `2 <= d`, `1 <= L`, `0 < T`, and `T < L`
explicit.  They add neither an upper-dimensional nor a lattice-cover premise.
Every later particle number carries the exact paper range
`1 <= s <= |log epsilon|`.
The original analytic package and theorem remain unchanged and retain
explicit `fA` measurability and pointwise solution finiteness.  The appended
eight-field core deletes exactly those two stronger premises: the committed
minimal final assembly obtains `fA` measurability from its formal carrier and
solution finiteness only almost everywhere from the still-explicit solution
measurability and exact unit mass.  This Lean-derived reduction neither
changes a representative nor proves any new pointwise statement.  Every
other measurability, Maxwellian, common remainder, flow, and neutral-estimate
premise remains explicit.

Apart from the explicit forward projection from the supplied ten-field
package to the eight-field core, the declarations construct no context,
family, analytic proof, parameter hierarchy, width identity, or remainder
estimate.  The estimate theorem companions choose one `epsilon0` uniform over
every later supplied compatible family and `t ∈ (0, T]`, but cover neither
`t = 0` nor a closed interval containing zero.  They perform no reverse
legacy conversion or aggregate-to-termwise inference, reconstruct no
Formulae, and prove neither Proposition 5.18 nor Theorem 1.  The real
Maxwellian amplitude remains under `ENNReal.ofReal`, with no sign or actual-
bound identification.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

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

/-- A representation-neutral family of common contexts for all supplied
strictly positive times in `(0, T]`. -/
structure CommonPositiveTimeContextFamily
    (d L : ℕ) (T : ℝ≥0) (epsilon beta Cstar14 : ℝ)
    (f0 : Boltzmann.Statistical.OneParticleProbabilityDensity d)
    (f : TimeDependentDensity d)
    (originalFlow : Proposition325OriginalFlowRealization d) where
  context : Ioc (0 : ℝ≥0) T → MainEstimateCommonContext d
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

/-- The exact later analytic premises of the neutral selected-final-time
consumer, uniformly over a common positive-time context family. -/
structure CommonPositiveTimeAnalyticInputs
    {d L : ℕ} {T : ℝ≥0} {epsilon beta Cstar14 : ℝ}
    {f0 : Boltzmann.Statistical.OneParticleProbabilityDensity d}
    {f : TimeDependentDensity d}
    {originalFlow : Proposition325OriginalFlowRealization d}
    (family : CommonPositiveTimeContextFamily d L T epsilon beta Cstar14
      f0 f originalFlow)
    (maxwellianA : ℝ) : Prop where
  mainEstimates : ∀ t,
    RepresentationNeutralMainEstimates (family.context t)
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
    CommonProposition61L1RemainderBoundAt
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

/-- A horizon strictly below the positive layer count gives one threshold for
the exact equation-(1.18) bound at every represented positive time. -/
theorem exists_pos_commonCorrelationErrorL1_positiveTime_le_paperTheta_of_contextFamily
    (d L : ℕ) (T : ℝ≥0)
    (beta maxwellianA Cstar14 : ℝ)
    (hd : 2 ≤ d) (hT : 0 < T) (hL : 1 ≤ L)
    (hTL : (T : ℝ) < (L : ℝ))
    (hbeta : 0 < beta) (hCstar14 : 0 < Cstar14) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (f0 : Boltzmann.Statistical.OneParticleProbabilityDensity d)
        (f : TimeDependentDensity d)
        (originalFlow : Proposition325OriginalFlowRealization d)
        (epsilon : ℝ) (hepsilon : 0 < epsilon), epsilon ≤ epsilon0 →
          ∀ (family : CommonPositiveTimeContextFamily
            d L T epsilon beta Cstar14 f0 f originalFlow),
          CommonPositiveTimeAnalyticInputs family maxwellianA →
          ∀ (s : ℕ), 1 ≤ s → (s : ℝ) ≤ |Real.log epsilon| →
            ∀ t : Ioc (0 : ℝ≥0) T,
              Boltzmann.Statistical.correlationErrorL1 epsilon
                  (Boltzmann.Statistical.originalGrandCanonicalEvolution
                    originalFlow.regularity
                    originalFlow.dimension_at_least_two hepsilon f0)
                  s t.1 (f (t.1 : ℝ)) ≤
                ENNReal.ofReal
                  (Real.rpow epsilon (paperThetaZero d / 2)) := by
  have hLnn : (0 : ℝ≥0) < (L : ℝ≥0) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hL)
  let tauMax : PositiveLayerWidth := ⟨T / (L : ℝ≥0), div_pos hT hLnn⟩
  have htauMax_one : (((tauMax.1 : NNReal) : ℝ)) < 1 := by
    change (T : ℝ) / (L : ℝ) < 1
    exact (div_lt_one (by exact_mod_cast hLnn)).2 hTL
  obtain ⟨epsilon0, hepsilon0, hthreshold⟩ :=
    exists_pos_commonCorrelationErrorL1_selectedFinalTime_le_paperTheta_boundedWidth_of_remainderL1
      d L tauMax beta maxwellianA Cstar14 hd hL htauMax_one hbeta hCstar14
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro f0 f originalFlow epsilon hepsilon hepsilon_le family inputs s hs1
    hslog t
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
  have hfinal : ctx.parameters.finalTime = t.1 := by
    change (((ctx.parameters.finalTime : ℝ≥0) : ℝ)) = (t.1 : ℝ) at hselected
    exact_mod_cast hselected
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
      (family.Cstar14_eq t) hepsilon_ctx (inputs.mainEstimates t)
      (family.initial t) originalFlow (family.matchesOriginalFlow t) s hs1
      hslog_ctx (inputs.errorOne_aemeasurable t s hs1 hslog)
      (inputs.truncatedCorrelation_aemeasurable t s hs1 hslog)
      (inputs.fA_measurable t)
      (inputs.cumulant_measurable t s hs1 hslog)
      (inputs.remainderL1 t) (inputs.solution_measurable t)
      (inputs.solution_ne_top t) (inputs.solution_mass t)
      (inputs.maxwellian_bound t)
  rw [hevolution] at hbound
  simpa only [hepsilon_eq, hfinal, hsolution_eq, hselected] using hbound

/-- The eight fields needed by the AE-minimal selected-final-time consumer.
It omits only explicit `fA` measurability and pointwise solution finiteness. -/
structure CommonPositiveTimeCoreAnalyticInputs
    {d L : ℕ} {T : ℝ≥0} {epsilon beta Cstar14 : ℝ}
    {f0 : Boltzmann.Statistical.OneParticleProbabilityDensity d}
    {f : TimeDependentDensity d}
    {originalFlow : Proposition325OriginalFlowRealization d}
    (family : CommonPositiveTimeContextFamily d L T epsilon beta Cstar14
      f0 f originalFlow)
    (maxwellianA : ℝ) : Prop where
  mainEstimates : ∀ t,
    RepresentationNeutralMainEstimates (family.context t)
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
  cumulant_measurable : ∀ t (s : ℕ), 1 ≤ s →
    (s : ℝ) ≤ |Real.log epsilon| →
      ∀ H : PaperLabelSubset s, H.1.Nonempty →
        Measurable
          ((family.context t).data.cumulant H.1
            ((family.context t).parameters.layerTime
              (family.context t).layerCount))
  remainderL1 : ∀ t,
    CommonProposition61L1RemainderBoundAt
      (family.context t) (family.context t).layerCount
  solution_measurable : ∀ t,
    Measurable
      ((family.context t).solution
        ((family.context t).time (family.context t).layerCount))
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

/-- Forget the two stronger fields that the AE-minimal consumer no longer
needs.  This is a forward projection, not an equivalence. -/
theorem CommonPositiveTimeAnalyticInputs.toCore
    {d L : ℕ} {T : ℝ≥0} {epsilon beta Cstar14 maxwellianA : ℝ}
    {f0 : Boltzmann.Statistical.OneParticleProbabilityDensity d}
    {f : TimeDependentDensity d}
    {originalFlow : Proposition325OriginalFlowRealization d}
    {family : CommonPositiveTimeContextFamily d L T epsilon beta Cstar14
      f0 f originalFlow}
    (inputs : CommonPositiveTimeAnalyticInputs family maxwellianA) :
    CommonPositiveTimeCoreAnalyticInputs family maxwellianA where
  mainEstimates := inputs.mainEstimates
  errorOne_aemeasurable := inputs.errorOne_aemeasurable
  truncatedCorrelation_aemeasurable :=
    inputs.truncatedCorrelation_aemeasurable
  cumulant_measurable := inputs.cumulant_measurable
  remainderL1 := inputs.remainderL1
  solution_measurable := inputs.solution_measurable
  solution_mass := inputs.solution_mass
  maxwellian_bound := inputs.maxwellian_bound

/-- The positive-time theorem through the AE-minimal selected-final-time
consumer.  It deletes only explicit `fA` measurability and pointwise solution
finiteness from the former analytic-input package. -/
theorem exists_pos_commonCorrelationErrorL1_positiveTime_le_paperTheta_of_contextFamily_of_coreAnalyticInputs
    (d L : ℕ) (T : ℝ≥0)
    (beta maxwellianA Cstar14 : ℝ)
    (hd : 2 ≤ d) (hT : 0 < T) (hL : 1 ≤ L)
    (hTL : (T : ℝ) < (L : ℝ))
    (hbeta : 0 < beta) (hCstar14 : 0 < Cstar14) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (f0 : Boltzmann.Statistical.OneParticleProbabilityDensity d)
        (f : TimeDependentDensity d)
        (originalFlow : Proposition325OriginalFlowRealization d)
        (epsilon : ℝ) (hepsilon : 0 < epsilon), epsilon ≤ epsilon0 →
          ∀ (family : CommonPositiveTimeContextFamily
            d L T epsilon beta Cstar14 f0 f originalFlow),
          CommonPositiveTimeCoreAnalyticInputs family maxwellianA →
          ∀ (s : ℕ), 1 ≤ s → (s : ℝ) ≤ |Real.log epsilon| →
            ∀ t : Ioc (0 : ℝ≥0) T,
              Boltzmann.Statistical.correlationErrorL1 epsilon
                  (Boltzmann.Statistical.originalGrandCanonicalEvolution
                    originalFlow.regularity
                    originalFlow.dimension_at_least_two hepsilon f0)
                  s t.1 (f (t.1 : ℝ)) ≤
                ENNReal.ofReal
                  (Real.rpow epsilon (paperThetaZero d / 2)) := by
  have hLnn : (0 : ℝ≥0) < (L : ℝ≥0) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hL)
  let tauMax : PositiveLayerWidth := ⟨T / (L : ℝ≥0), div_pos hT hLnn⟩
  have htauMax_one : (((tauMax.1 : NNReal) : ℝ)) < 1 := by
    change (T : ℝ) / (L : ℝ) < 1
    exact (div_lt_one (by exact_mod_cast hLnn)).2 hTL
  obtain ⟨epsilon0, hepsilon0, hthreshold⟩ :=
    exists_pos_commonCorrelationErrorL1_selectedFinalTime_le_paperTheta_boundedWidth_of_remainderL1_core
      d L tauMax beta maxwellianA Cstar14 hd hL htauMax_one hbeta hCstar14
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro f0 f originalFlow epsilon hepsilon hepsilon_le family inputs s hs1
    hslog t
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
  have hfinal : ctx.parameters.finalTime = t.1 := by
    change (((ctx.parameters.finalTime : ℝ≥0) : ℝ)) = (t.1 : ℝ) at hselected
    exact_mod_cast hselected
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
      (family.Cstar14_eq t) hepsilon_ctx (inputs.mainEstimates t)
      (family.initial t) originalFlow (family.matchesOriginalFlow t) s hs1
      hslog_ctx (inputs.errorOne_aemeasurable t s hs1 hslog)
      (inputs.truncatedCorrelation_aemeasurable t s hs1 hslog)
      (inputs.cumulant_measurable t s hs1 hslog)
      (inputs.remainderL1 t) (inputs.solution_measurable t)
      (inputs.solution_mass t) (inputs.maxwellian_bound t)
  rw [hevolution] at hbound
  simpa only [hepsilon_eq, hfinal, hsolution_eq, hselected] using hbound

end

end Boltzmann.Estimates

#print axioms Boltzmann.Estimates.CommonPositiveTimeContextFamily
#print axioms Boltzmann.Estimates.CommonPositiveTimeAnalyticInputs
#print axioms Boltzmann.Estimates.exists_pos_commonCorrelationErrorL1_positiveTime_le_paperTheta_of_contextFamily
#print axioms Boltzmann.Estimates.CommonPositiveTimeCoreAnalyticInputs
#print axioms Boltzmann.Estimates.CommonPositiveTimeAnalyticInputs.toCore
#print axioms Boltzmann.Estimates.exists_pos_commonCorrelationErrorL1_positiveTime_le_paperTheta_of_contextFamily_of_coreAnalyticInputs
