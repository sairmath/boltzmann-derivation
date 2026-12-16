module

public import Boltzmann.Estimates.PageSixtyTwoCommonFinalAssembly
public import Boltzmann.Estimates.PageSixtyTwoCommonRemainderL1Boundary
public import Boltzmann.Estimates.Proposition325ExactRootFiberMainEstimateContextBoundary
public import Boltzmann.Estimates.Proposition325RepresentationNeutralMainEstimates
public import Boltzmann.Kinetic.BolNorm
public import Boltzmann.Molecule.CumulantFormula
public import Boltzmann.Statistical.CorrelationError

/-!
# Representation-neutral scalar closure for the final page-62 budget

The equation-(1.18) correlation error on printed page 6 is already bounded by
the five explicit terms assembled from equations (3.14)--(3.19) on printed
pages 33--34, Proposition 5.16 on printed page 49, Propositions 6.1--6.3 and
equations (6.1)--(6.5) on printed page 61, and Steps 1--5 on printed page 62.
This module records the one scalar comparison that makes that common-context
budget no larger than a requested power of `epsilon`.

The comparison is an explicit premise.  In particular, the module proves no
epsilon-smallness threshold, budget finiteness, rate allocation, absorption
of the five terms, or high-dimensional remainder estimate.  The exact
all-dimensional remainder `L1` boundary and every substantive error-one,
truncated-correlation, cumulant, solution-measurability, mass, and Maxwellian
premise of the common final assembly remain visible.  The minimal core drops
only explicit `f^A` measurability and pointwise solution finiteness: the final
assembly obtains the former from its Definition-3.23 carrier and the latter
only almost everywhere from solution measurability and exact unit mass.  This
Lean measure-theoretic reduction neither strengthens a representative
pointwise nor derives the still-explicit mass premise.  The former public
signature remains unchanged as a forward compatibility wrapper.  The factor
`2` in the equation-(3.19) layer amplification is inherited unchanged from
that assembly despite its omission in the page-62 shorthand.

No legacy enumeration, complete Formulae package, common-to-legacy extension,
reverse representation map, aggregate-to-termwise inference, uniform-time
context family, analytic-input-record or closed-time-capstone migration,
Proposition 5.18, or Theorem 1 conclusion is constructed.  Compatibility with
a supplied legacy context belongs in the later legacy layer as an explicit
`Iff.rfl` bridge, so this neutral module has neither a legacy dependency nor a
dependency cycle.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open MeasureTheory Boltzmann.Molecule Boltzmann.Kinetic
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- The common five-term final-layer budget is bounded by the requested
power.  This is the scalar closure left implicit by the qualitative parameter
choices on printed page 62, not a construction of those choices. -/
def CommonFinalLayerExplicitBudgetClosureAtRate
    (ctx : MainEstimateCommonContext d) (s : ℕ) (A rho : ℝ) : Prop :=
  commonFinalLayerExplicitBudget ctx s A ≤
    ENNReal.ofReal (Real.rpow ctx.parameters.epsilon rho)

/-- The representation-neutral equation-(1.18) estimate reaches the requested
power once the exact common named-budget closure is supplied.  Every analytic
and representation-independent premise of the final assembly is preserved. -/
theorem RepresentationNeutralMainEstimates.finalLayerCorrelationErrorL1_le_epsilonPower_of_explicitBudgetClosure_of_remainderL1
    {ctx : MainEstimateCommonContext d}
    (estimates : RepresentationNeutralMainEstimates ctx)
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
    (hremainder : CommonProposition61L1RemainderBoundAt
      ctx ctx.layerCount)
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
    (hclosure : CommonFinalLayerExplicitBudgetClosureAtRate ctx s A rho) :
    Boltzmann.Statistical.correlationErrorL1 ctx.parameters.epsilon
        (Boltzmann.Statistical.originalGrandCanonicalEvolution
          originalFlow.regularity originalFlow.dimension_at_least_two
          ctx.parameters.epsilon_positive initial.oneParticleDensity)
        s ctx.parameters.finalTime
        (ctx.solution (ctx.time ctx.layerCount)) ≤
      ENNReal.ofReal (Real.rpow ctx.parameters.epsilon rho) := by
  exact
    (estimates.finalLayerCorrelationErrorL1_le_explicitBudget_of_remainderL1
      hflow hs1 hsA hmeasErrorOne hmeasTruncated hmeasFA
      hmeasCumulant hremainder hmeasSolution hfiniteSolution hmassSolution
      hmaxwellian).trans hclosure

/-- The minimal scalar closure delegates to the minimal final assembly, which
derives measurability of `f^A` from its Definition-3.23 carrier and solution
finiteness almost everywhere from measurability and exact unit mass. -/
theorem RepresentationNeutralMainEstimates.finalLayerCorrelationErrorL1_le_epsilonPower_of_explicitBudgetClosure_of_remainderL1_core
    {ctx : MainEstimateCommonContext d}
    (estimates : RepresentationNeutralMainEstimates ctx)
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
    (hmeasCumulant : ∀ H : PaperLabelSubset s, H.1.Nonempty →
      Measurable
        (ctx.data.cumulant H.1
          (ctx.parameters.layerTime ctx.layerCount)))
    (hremainder : CommonProposition61L1RemainderBoundAt
      ctx ctx.layerCount)
    (hmeasSolution : Measurable
      (ctx.solution (ctx.time ctx.layerCount)))
    (hmassSolution : (∫⁻ z : Boltzmann.PhasePoint d,
      ctx.solution (ctx.time ctx.layerCount) z ∂volume) = 1)
    {A rho : ℝ}
    (hmaxwellian : essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight (2 * ctx.beta) z *
        ctx.solution (ctx.time ctx.layerCount) z) volume ≤ ENNReal.ofReal A)
    (hclosure : CommonFinalLayerExplicitBudgetClosureAtRate ctx s A rho) :
    Boltzmann.Statistical.correlationErrorL1 ctx.parameters.epsilon
        (Boltzmann.Statistical.originalGrandCanonicalEvolution
          originalFlow.regularity originalFlow.dimension_at_least_two
          ctx.parameters.epsilon_positive initial.oneParticleDensity)
        s ctx.parameters.finalTime
        (ctx.solution (ctx.time ctx.layerCount)) ≤
      ENNReal.ofReal (Real.rpow ctx.parameters.epsilon rho) := by
  exact
    (estimates.finalLayerCorrelationErrorL1_le_explicitBudget_of_remainderL1_core
      hflow hs1 hsA hmeasErrorOne hmeasTruncated hmeasCumulant hremainder
      hmeasSolution hmassSolution hmaxwellian).trans hclosure

end

end Boltzmann.Estimates

#print axioms Boltzmann.Estimates.CommonFinalLayerExplicitBudgetClosureAtRate
#print axioms Boltzmann.Estimates.RepresentationNeutralMainEstimates.finalLayerCorrelationErrorL1_le_epsilonPower_of_explicitBudgetClosure_of_remainderL1
#print axioms Boltzmann.Estimates.RepresentationNeutralMainEstimates.finalLayerCorrelationErrorL1_le_epsilonPower_of_explicitBudgetClosure_of_remainderL1_core
