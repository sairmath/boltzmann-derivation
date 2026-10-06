module

public import Boltzmann.Estimates.PageSixtyTwoCommonFinalRateClosure
public import Boltzmann.Estimates.PageSixtyTwoFinalAssembly
public import Boltzmann.Estimates.PageSixtyTwoRemainderL1LegacyCommonBridge
public import Boltzmann.Estimates.Proposition325ExactRootFiberMainEstimateContextBoundary
public import Boltzmann.Estimates.Proposition325RepresentationNeutralMainEstimates

/-!
# The scalar closure boundary for the final page-62 budget

The exact equation-(3.19)-based final-layer assembly has already been named by
`finalLayerExplicitBudget`.  This module records the one scalar comparison that
would turn that complete budget into a specified power of `epsilon`, and shows
how the existing equation-(1.18) estimate consumes it.

The source map is equation (1.18) on printed page 6, equations
(3.14)--(3.19) on printed pages 33--34, Proposition 5.16 on printed page 49,
Propositions 6.1--6.3 on printed page 61, and Steps 1--5 on printed page 62.
The inherited layer product retains the factor `2` from equation (3.19),
despite its omission from the page-62 shorthand.

The comparison and the all-dimensional Step-3 remainder boundary remain
explicit premises.  No epsilon-smallness threshold or high-dimensional
remainder estimate is constructed, none of the paper's qualitative
negligibility declarations is promoted to an unconditional inequality, the
independent Step-5 estimate is unchanged, and no context or uniform-time
conclusion of Theorem 1 is asserted here.

The remainder-based legacy theorem delegates to the representation-neutral
endpoint by projecting only a supplied legacy estimate package, remainder
proof, and scalar closure proof forward to their common forms.  The bridge
between closure predicates is literal `Iff.rfl`.  No common or
exact-root-fiber context is extended to legacy enumeration data, no consumer
view is promoted to Formulae, and no aggregate budget inequality is inverted
into bounds for individual terms.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open MeasureTheory Boltzmann.Molecule Boltzmann.Kinetic
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- The complete named final-layer budget is bounded by the requested power.
This is the scalar closure left implicit by the paper's qualitative parameter
choices, not a theorem that those choices supply it. -/
def FinalLayerExplicitBudgetClosureAtRate
    (ctx : MainEstimateContext d) (s : ℕ) (A rho : ℝ) : Prop :=
  finalLayerExplicitBudget ctx s A ≤
    ENNReal.ofReal (Real.rpow ctx.parameters.epsilon rho)

/-- The legacy and common scalar closure predicates are definitionally equal
under the lossless common projection of a supplied legacy context.  This is a
forward compatibility bridge, not a construction of legacy enumeration data
from an arbitrary common context. -/
theorem finalLayerExplicitBudgetClosureAtRate_legacy_iff_common
    (ctx : MainEstimateContext d) (s : ℕ) (A rho : ℝ) :
    FinalLayerExplicitBudgetClosureAtRate ctx s A rho ↔
      CommonFinalLayerExplicitBudgetClosureAtRate
        (mainEstimateContextEquivCommonLegacy d ctx).1 s A rho :=
  Iff.rfl

/-- The exact final-layer equation-(1.18) estimate reaches the requested power
once the complete named-budget scalar closure is supplied.  Every analytic and
representation premise of the explicit assembly remains visible. -/
theorem finalLayerCorrelationErrorL1_le_epsilonPower_of_explicitBudgetClosure_of_remainderL1
    {ctx : MainEstimateContext d}
    (estimates : MainEstimates ctx)
    {initial : Proposition325InitialLaw d ctx.parameters}
    {originalFlow : Proposition325OriginalFlowRealization d}
    (hflow : ctx.data.MatchesOriginalFlow initial originalFlow)
    {s : ℕ} (hs1 : 1 ≤ s)
    (hsA : s ≤ ctx.parameters.A ctx.layerCount)
    (hmeasErrorOne : ∀ ell : ℕ,
      AEMeasurable (fun z : PaperConfiguration d s ↦
        ENNReal.ofReal
          |ctx.data.errorOne s (ctx.parameters.layerTime ell) z|) volume)
    (hmeasTruncated : AEMeasurable
      (ctx.data.truncatedCorrelation s ctx.parameters.finalTime) volume)
    (hmeasFA : Measurable
      (ctx.data.fA (ctx.parameters.layerTime ctx.layerCount)))
    (hmeasCumulant : ∀ H : PaperLabelSubset s, H.1.Nonempty →
      Measurable
        (ctx.data.cumulant H.1
          (ctx.parameters.layerTime ctx.layerCount)))
    (hremainder : Proposition61L1RemainderBoundAt ctx ctx.layerCount)
    (hmeasSolution : Measurable
      (ctx.solution (ctx.time ctx.layerCount)))
    (hfiniteSolution : ∀ z : Boltzmann.PhasePoint d,
      ctx.solution (ctx.time ctx.layerCount) z ≠ ⊤)
    (hmassSolution : (∫⁻ z : Boltzmann.PhasePoint d,
      ctx.solution (ctx.time ctx.layerCount) z ∂volume) = 1)
    {A rho : ℝ}
    (hmaxwellian : essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight (2 * ctx.beta) z *
        ctx.solution (ctx.time ctx.layerCount) z) volume ≤ ENNReal.ofReal A)
    (hclosure : FinalLayerExplicitBudgetClosureAtRate ctx s A rho) :
    Boltzmann.Statistical.correlationErrorL1 ctx.parameters.epsilon
        (Boltzmann.Statistical.originalGrandCanonicalEvolution
          originalFlow.regularity originalFlow.dimension_at_least_two
          ctx.parameters.epsilon_positive initial.oneParticleDensity)
        s ctx.parameters.finalTime
        (ctx.solution (ctx.time ctx.layerCount)) ≤
      ENNReal.ofReal (Real.rpow ctx.parameters.epsilon rho) := by
  exact RepresentationNeutralMainEstimates.finalLayerCorrelationErrorL1_le_epsilonPower_of_explicitBudgetClosure_of_remainderL1
    estimates.toRepresentationNeutral hflow hs1 hsA hmeasErrorOne
    hmeasTruncated hmeasFA hmeasCumulant
    ((proposition61L1RemainderBoundAt_legacy_iff_common
      ctx ctx.layerCount).1 hremainder)
    hmeasSolution hfiniteSolution hmassSolution hmaxwellian
    ((finalLayerExplicitBudgetClosureAtRate_legacy_iff_common
      ctx s A rho).1 hclosure)

/-- The original lattice-cover interface to the final rate closure.  Its cover
premise constructs the exact final-layer Proposition-6.1 `L1` remainder
boundary used by the generalized theorem. -/
theorem finalLayerCorrelationErrorL1_le_epsilonPower_of_explicitBudgetClosure
    {ctx : MainEstimateContext d}
    (estimates : MainEstimates ctx)
    {initial : Proposition325InitialLaw d ctx.parameters}
    {originalFlow : Proposition325OriginalFlowRealization d}
    (hflow : ctx.data.MatchesOriginalFlow initial originalFlow)
    {s : ℕ} (hs1 : 1 ≤ s)
    (hsA : s ≤ ctx.parameters.A ctx.layerCount)
    (hmeasErrorOne : ∀ ell : ℕ,
      AEMeasurable (fun z : PaperConfiguration d s ↦
        ENNReal.ofReal
          |ctx.data.errorOne s (ctx.parameters.layerTime ell) z|) volume)
    (hmeasTruncated : AEMeasurable
      (ctx.data.truncatedCorrelation s ctx.parameters.finalTime) volume)
    (hmeasFA : Measurable
      (ctx.data.fA (ctx.parameters.layerTime ctx.layerCount)))
    (hmeasCumulant : ∀ H : PaperLabelSubset s, H.1.Nonempty →
      Measurable
        (ctx.data.cumulant H.1
          (ctx.parameters.layerTime ctx.layerCount)))
    (hcov : LatticeBallsCover d)
    (hmeasSolution : Measurable
      (ctx.solution (ctx.time ctx.layerCount)))
    (hfiniteSolution : ∀ z : Boltzmann.PhasePoint d,
      ctx.solution (ctx.time ctx.layerCount) z ≠ ⊤)
    (hmassSolution : (∫⁻ z : Boltzmann.PhasePoint d,
      ctx.solution (ctx.time ctx.layerCount) z ∂volume) = 1)
    {A rho : ℝ}
    (hmaxwellian : essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight (2 * ctx.beta) z *
        ctx.solution (ctx.time ctx.layerCount) z) volume ≤ ENNReal.ofReal A)
    (hclosure : FinalLayerExplicitBudgetClosureAtRate ctx s A rho) :
    Boltzmann.Statistical.correlationErrorL1 ctx.parameters.epsilon
        (Boltzmann.Statistical.originalGrandCanonicalEvolution
          originalFlow.regularity originalFlow.dimension_at_least_two
          ctx.parameters.epsilon_positive initial.oneParticleDensity)
        s ctx.parameters.finalTime
        (ctx.solution (ctx.time ctx.layerCount)) ≤
      ENNReal.ofReal (Real.rpow ctx.parameters.epsilon rho) := by
  have h61Final : Proposition61At ctx ctx.layerCount :=
    estimates.proposition61 ctx.layerCount le_rfl
  exact
    finalLayerCorrelationErrorL1_le_epsilonPower_of_explicitBudgetClosure_of_remainderL1
      estimates hflow hs1 hsA hmeasErrorOne hmeasTruncated hmeasFA
      hmeasCumulant
      (proposition61L1RemainderBoundAt_of_latticeBallsCover hcov h61Final)
      hmeasSolution hfiniteSolution hmassSolution hmaxwellian hclosure

end

end Boltzmann.Estimates
