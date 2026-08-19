import Boltzmann.Basic.Definition16Sequences
import Boltzmann.Estimates.FinalTimeCommonContextBridge
import Boltzmann.Estimates.PageSixtyTwoCommonRemainderL1Boundary
import Boltzmann.Estimates.PositiveTimeCommonContextFamily
import Boltzmann.Estimates.Proposition325ExactRootFiberMainEstimateContextBoundary
import Boltzmann.Estimates.Proposition325RepresentationNeutralMainEstimates
import Boltzmann.Kinetic.PaperSolution
import Boltzmann.Main.ConcreteModel
import Boltzmann.Main.Proposition518Equation570CanonicalLayerZeroClosedTimeContextFamily
import Boltzmann.Molecule.CumulantFormula
import Boltzmann.Statistical.CorrelationError

/-!
# Global Maxwellian reduction for common positive-time inputs

The global equation-(1.16) essential-supremum premise on the real interval
`[0, T]` already implies the selected positive-time Maxwellian field once a
common family supplies its beta, solution, layer-count, and width equalities.
This module removes exactly that redundant field from the analytic input
bundle and applies the resulting bundle to the common canonical layer-zero
closed-time theorem.

The direct new source map is equation (1.16), printed page 6, specialized at
each selected real time, together with Definition 1.6 and equation (1.30),
printed page 13, which identify that time from `tau = t / L`.  This module
transports the supplied width identity and does not prove the interval
subdivision also displayed in equation (1.30).  The wrapper inherits
Definition 1.3 and equations (1.7)--(1.8), (1.11), page 5; Definition 1.4 and
equations (1.13), (1.16), (1.18), page 6; equations (1.32), (1.34), page 14;
the positive branch of Proposition 3.25 and equations (3.14)--(3.19), pages
33--34; equation (5.23), page 43; Proposition 5.16, page 49; equation (5.70),
page 54; equations (5.74)--(5.80), page 55; the corrected route toward
equations (5.81)--(5.82), page 56; Propositions 6.1--6.3 and equations
(6.1)--(6.5), page 61; and Steps 1--5, page 62.  The inherited canonical zero
route uses equation (3.15), the initial-value clause of equation (3.16), and
the zero-layer clause of equation (3.18); it does not use equation (3.17).
The reduced bundle and specialization are Lean-derived, not verbatim paper
statements.

This reduction constructs no common family and none of the nine remaining
analytic fields: representation-neutral main estimates, the four
measurability families, the common remainder, solution measurability,
pointwise finiteness, and unit mass all remain explicit.  It does not infer
the global bound from selected-time data, strengthen an essential-supremum
bound to a pointwise bound, impose a sign on the Maxwellian amplitude,
reconstruct Formulae or an enumeration payload, reverse a representation, or
infer termwise information from an aggregate statement.  It proves neither
printed equation (5.81), complete equation (5.82), Proposition 5.18, `B0`,
nor Theorem 1.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Set MeasureTheory Boltzmann.Estimates Boltzmann.Kinetic Boltzmann.Molecule
open scoped ENNReal NNReal

noncomputable section

/-- All fields of `CommonPositiveTimeAnalyticInputs` except the selected-time
Maxwellian bound, which follows from the independent global paper bound. -/
structure CommonPositiveTimeAnalyticInputsWithoutMaxwellian
    {d L : ℕ} {T : ℝ≥0} {epsilon beta Cstar14 : ℝ}
    {f0 : Boltzmann.Statistical.OneParticleProbabilityDensity d}
    {f : TimeDependentDensity d}
    {originalFlow : Proposition325OriginalFlowRealization d}
    (family : CommonPositiveTimeContextFamily
      d L T epsilon beta Cstar14 f0 f originalFlow) : Prop where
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

/-- Specialize the global equation-(1.16) bound to each selected family time
and restore the full analytic-input record. -/
theorem
    CommonPositiveTimeAnalyticInputsWithoutMaxwellian.toCommonPositiveTimeAnalyticInputs_of_maxwellianEssSupBound
    {d L : ℕ} {T : ℝ≥0} {epsilon beta Cstar14 maxwellianA : ℝ}
    {f0 : Boltzmann.Statistical.OneParticleProbabilityDensity d}
    {f : TimeDependentDensity d}
    {originalFlow : Proposition325OriginalFlowRealization d}
    {family : CommonPositiveTimeContextFamily
      d L T epsilon beta Cstar14 f0 f originalFlow}
    (inputs : CommonPositiveTimeAnalyticInputsWithoutMaxwellian family)
    (hmax : maxwellianEssSupBound beta maxwellianA f (T : ℝ)) :
    CommonPositiveTimeAnalyticInputs family maxwellianA where
  mainEstimates := inputs.mainEstimates
  errorOne_aemeasurable := inputs.errorOne_aemeasurable
  truncatedCorrelation_aemeasurable :=
    inputs.truncatedCorrelation_aemeasurable
  fA_measurable := inputs.fA_measurable
  cumulant_measurable := inputs.cumulant_measurable
  remainderL1 := inputs.remainderL1
  solution_measurable := inputs.solution_measurable
  solution_ne_top := inputs.solution_ne_top
  solution_mass := inputs.solution_mass
  maxwellian_bound t := by
    have htau_ctx :
        (family.context t).parameters.tau.1 =
          t.1 / ((family.context t).layerCount : ℝ≥0) := by
      rw [family.tau_eq_div t, family.layerCount_eq t]
    have hselected :
        (family.context t).time (family.context t).layerCount =
          (t.1 : ℝ) :=
      (family.context t).selectedTime_eq_of_tau_eq_div t.1 htau_ctx
    rw [family.beta_eq t, family.solution_eq t, hselected]
    exact hmax (t.1 : ℝ)
      ⟨by exact_mod_cast t.2.1.le, by exact_mod_cast t.2.2⟩

/-- The common canonical override needs no separately supplied selected-time
Maxwellian field when the global paper bound is already present. -/
theorem
    exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_canonicalLayerZeroOverride_of_paperSolution_maxwellianEssSupBound_of_analyticInputsWithoutMaxwellian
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
          CommonPositiveTimeAnalyticInputsWithoutMaxwellian family →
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
    exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_canonicalLayerZeroOverride_of_paperSolution_maxwellianEssSupBound
      d L T beta maxwellianA Cstar14 hd hT hL hTL hbeta hCstar14
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro f0 f originalFlow solution hmax epsilon hepsilon hepsilon_le family
    inputs s hs1 hslog t ht
  exact hclosed f0 f originalFlow solution hmax epsilon hepsilon hepsilon_le
    family (inputs.toCommonPositiveTimeAnalyticInputs_of_maxwellianEssSupBound
      hmax)
    s hs1 hslog t ht

end

end Boltzmann.Main

#print axioms Boltzmann.Main.CommonPositiveTimeAnalyticInputsWithoutMaxwellian
#print axioms Boltzmann.Main.CommonPositiveTimeAnalyticInputsWithoutMaxwellian.toCommonPositiveTimeAnalyticInputs_of_maxwellianEssSupBound
#print axioms Boltzmann.Main.exists_pos_commonCorrelationErrorL1_closedTime_le_paperTheta_of_contextFamily_of_canonicalLayerZeroOverride_of_paperSolution_maxwellianEssSupBound_of_analyticInputsWithoutMaxwellian
