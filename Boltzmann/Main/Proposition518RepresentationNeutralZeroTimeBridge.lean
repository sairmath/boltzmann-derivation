module

public import Boltzmann.Estimates.PageSixtyTwoCorrelationError
public import Boltzmann.Main.Proposition325LayerZeroCumulantExpansionBoundary
public import Boltzmann.Molecule.CumulantFormula
public import Boltzmann.Molecule.Proposition325InitialDensityBridge
public import Boltzmann.Molecule.Proposition325RepresentationNeutralConsumerView
public import Boltzmann.Statistical.CorrelationError

/-!
# Representation-neutral zero-time structural bridge

## Source map

Definition 1.3 and equations (1.7)--(1.8) and (1.11), printed on page 5,
supply the inherited grand-canonical initial-series representation.
Definition 1.4 and equation (1.13), printed on page 6, are the inherited
paper-facing source for comparison with `f_0` at time zero; the structural
theorems below take the normalized initial density directly and neither assume
nor prove a solution initial condition.  Equation (1.18) on that page is the
generated correlation-error quantity specialized below to time zero.
Proposition 3.25, equations (3.15), (3.16), and the zero-layer clause of
(3.18), printed on page 34, identify the complete layer-zero cumulant aggregate
and its empty-subset tensor with the initial one-particle density.  Proposition
5.18, printed on pages 54--56, motivates the still-separate analytic bound on
that aggregate.  Step 5 on printed page 62 later bounds the retained hard-core
complement integral.

The core consumes exactly equation (3.15), the initial-value clause of
equation (3.16), and the zero-layer clause of equation (3.18).  Its convenience
wrapper obtains those three clauses from the representation-neutral
Proposition-3.25 consumer view.  The old full equation-(3.16)/(3.18) payloads
are neither assumed nor reconstructed.

The result is structural: it leaves the full aggregate-gap norm and one
excluded-overlap integral literal.  It proves no aggregate estimate, extracts
no individual cumulant or fixed-subset fact from the aggregate, constructs no
formula package, and establishes neither Proposition 5.18 nor Theorem 1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Boltzmann.Estimates Boltzmann.Kinetic Boltzmann.Molecule
  Boltzmann.Statistical MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

/-- The exact three representation-neutral initial clauses bound the
generated zero-time error by the complete aggregate gap plus the literal
hard-core complement mass. -/
theorem
    correlationErrorL1_zero_le_layerZeroCumulantExpansionGapL1_add_excludedOverlap_of_initialClauses
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {initial : Proposition325InitialLaw d parameters}
    {originalFlow : Proposition325OriginalFlowRealization d}
    (hinitial : data.MatchesInitialLaw initial)
    (hflow : data.MatchesOriginalFlow initial originalFlow)
    (h315 : Proposition325Equation315 data)
    (hinitialApproximation : Proposition325InitialApproximation data)
    (hinitialTotalErrorZero : Proposition325InitialTotalErrorZero data)
    (hzero : Proposition325LayerZeroTruncationMatch data)
    (hs1 : 1 ≤ s) (hsA : s ≤ parameters.A 0) :
    correlationErrorL1 parameters.epsilon
        (originalGrandCanonicalEvolution originalFlow.regularity
          originalFlow.dimension_at_least_two
          parameters.epsilon_positive initial.oneParticleDensity)
        s 0 initial.oneParticleDensity ≤
      paperConfigurationL1Norm (fun z : PaperConfiguration d s ↦
          proposition325LayerZeroCumulantExpansion data s z -
            oneParticleTensorComplement (data.fA 0) ∅ z) +
        ∫⁻ z in (Boltzmann.nonoverlapSet d s parameters.epsilon)ᶜ,
          productDensity initial.oneParticleDensity z ∂volume := by
  have hcorrelation : data.correlation s 0 =ᵐ[volume]
      proposition325LayerZeroCumulantExpansion data s := by
    filter_upwards [hzero s hs1 hsA] with z hz
    rw [hz]
    exact
      truncatedCorrelation_zero_eq_proposition325LayerZeroCumulantExpansion_of_initialTotalErrorZero
        h315 hinitialTotalErrorZero hs1 hsA z
  have hinitialReal :
      (fun w : Boltzmann.PhasePoint d ↦
        (initial.oneParticleDensity w).toReal) = data.fA 0 := by
    funext w
    rw [← hinitial.1]
    exact
      initialOneParticleDensity_toReal_eq_fA_zero_of_initialApproximation
        hinitialApproximation w
  have hgap :
      paperConfigurationL1Norm (fun z : PaperConfiguration d s ↦
        data.correlation s 0 z -
          oneParticleTensorComplement
            (fun w ↦ (initial.oneParticleDensity w).toReal) ∅ z) =
        paperConfigurationL1Norm (fun z : PaperConfiguration d s ↦
          proposition325LayerZeroCumulantExpansion data s z -
            oneParticleTensorComplement (data.fA 0) ∅ z) := by
    unfold paperConfigurationL1Norm
    apply lintegral_congr_ae
    filter_upwards [hcorrelation] with z hz
    rw [hz, hinitialReal]
  have hproductFinite :
      ∀ᵐ z : Boltzmann.Configuration d s ∂volume,
        productDensity initial.oneParticleDensity z ≠ ⊤ :=
    Filter.Eventually.of_forall fun z ↦ by
      unfold productDensity
      exact ENNReal.prod_ne_top fun i _ ↦ by
        rw [initial.oneParticleDensity_eq_ofReal]
        exact ENNReal.ofReal_ne_top
  have hbridge :=
    correlationErrorL1_le_paperCorrelationTensorGap_add_excludedOverlap
      hflow s 0 initial.oneParticleDensity
        initial.oneParticleDensity.measurable_toFun hproductFinite
  calc
    correlationErrorL1 parameters.epsilon
        (originalGrandCanonicalEvolution originalFlow.regularity
          originalFlow.dimension_at_least_two
          parameters.epsilon_positive initial.oneParticleDensity)
        s 0 initial.oneParticleDensity ≤
      paperConfigurationL1Norm (fun z : PaperConfiguration d s ↦
          data.correlation s 0 z -
            oneParticleTensorComplement
              (fun w ↦ (initial.oneParticleDensity w).toReal) ∅ z) +
        ∫⁻ z in (Boltzmann.nonoverlapSet d s parameters.epsilon)ᶜ,
          productDensity initial.oneParticleDensity z ∂volume := hbridge
    _ = _ := by rw [hgap]

/-- The representation-neutral Proposition-3.25 consumer view supplies the
three exact initial clauses used by the structural core. -/
theorem
    correlationErrorL1_zero_le_layerZeroCumulantExpansionGapL1_add_excludedOverlap_of_representationNeutralConsumerView
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {initial : Proposition325InitialLaw d parameters}
    {originalFlow : Proposition325OriginalFlowRealization d}
    (hinitial : data.MatchesInitialLaw initial)
    (hflow : data.MatchesOriginalFlow initial originalFlow)
    (formulae : Proposition325RepresentationNeutralConsumerView data)
    (hzero : Proposition325LayerZeroTruncationMatch data)
    (hs1 : 1 ≤ s) (hsA : s ≤ parameters.A 0) :
    correlationErrorL1 parameters.epsilon
        (originalGrandCanonicalEvolution originalFlow.regularity
          originalFlow.dimension_at_least_two
          parameters.epsilon_positive initial.oneParticleDensity)
        s 0 initial.oneParticleDensity ≤
      paperConfigurationL1Norm (fun z : PaperConfiguration d s ↦
          proposition325LayerZeroCumulantExpansion data s z -
            oneParticleTensorComplement (data.fA 0) ∅ z) +
        ∫⁻ z in (Boltzmann.nonoverlapSet d s parameters.epsilon)ᶜ,
          productDensity initial.oneParticleDensity z ∂volume :=
  correlationErrorL1_zero_le_layerZeroCumulantExpansionGapL1_add_excludedOverlap_of_initialClauses
    hinitial hflow formulae.equation315 formulae.initialApproximation
      formulae.initialTotalErrorZero hzero hs1 hsA

end

end Boltzmann.Main

#print axioms Boltzmann.Main.correlationErrorL1_zero_le_layerZeroCumulantExpansionGapL1_add_excludedOverlap_of_initialClauses
#print axioms Boltzmann.Main.correlationErrorL1_zero_le_layerZeroCumulantExpansionGapL1_add_excludedOverlap_of_representationNeutralConsumerView
