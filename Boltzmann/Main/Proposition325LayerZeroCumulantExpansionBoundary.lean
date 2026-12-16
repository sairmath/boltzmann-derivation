module

public import Boltzmann.Estimates.Proposition518InitialCapRange
public import Boltzmann.Main.ZeroTimeCorrelationBoundary
public import Boltzmann.Main.ZeroTimeInitialSeriesBoundary
public import Boltzmann.Molecule.Proposition325RepresentationNeutralConsumerView

/-!
# Proposition 3.25 layer-zero cumulant expansion boundary

Definition 1.3, equations (1.7)--(1.8) on printed page 5, defines the
grand-canonical initial sectors and their partition normalization.  Equation
(1.11) forms the exact rescaled correlation from the complete factorial tail,
and Theorem 1 asks for the corresponding `L1` bound in (1.18).  Proposition
3.25, equation (3.15) on printed page 34, instead decomposes the truncated
correlation into a finite sum of tensor factors and cumulants plus an error.
Its zero-layer clause in (3.18) states that this error is zero.

This module freezes the representation seam between those two descriptions.
The finite layer-zero cumulant aggregate is defined literally from (3.15),
and the equation-(3.15)/(3.18) interfaces identify it pointwise with the
truncated correlation for `1 <= s <= A 0`.  The separate predicate
`Proposition325LayerZeroTruncationMatch` keeps the still-missing
almost-everywhere identification of the exact and truncated correlations at
time zero visible.  Under that premise and the existing initial-law and
original-flow representation records, the complete aggregate is almost
everywhere the literal equation-(1.11) initial-sector series.

The representation-neutral cores below consume exactly equation (3.15) and
the zero-layer clause of equation (3.18).  The established legacy signatures
remain unchanged and delegate through `h318.1`.  A single consumer-view
convenience theorem exposes the generated zero-time boundary equivalence used
by downstream common-context assembly without reconstructing either complete
Proposition-3.25 implementation package.

The final equivalence preserves the source range `1 <= s <= |log epsilon|`.
Dimension compatibility and the positive dimension supplied by the original
flow turn that logarithmic range into `s <= A 0` through the exact terminal
floor specification and the equation-(1.32) cap recurrence.  The same
epsilon, initial density, factorials, rescaling, comparison product,
`absoluteDifference`, measure, and exponent occur on both sides.

This is a conditional aggregate representation, not Proposition 5.18.  It
does not prove the layer-zero truncation match, equations (3.15) or (3.18),
the initial-law or flow representations, or the analytic aggregate bound
sourced from Proposition 5.18 and equations (5.70)--(5.82) on printed pages
54--56.  It does not identify any individual cumulant with a signed
equation-(5.79) summand,
infer termwise identities from an aggregate equality, choose the paper's
`H`, `H0`, `H1`, or `L2` carriers, resolve the contact convention pointwise,
or construct the `B0` cumulant estimate.  No smallness threshold,
all-dimensional cover, arbitrary external evolution, closed-time endpoint,
or Theorem 1 conclusion follows.  The initial infinite series remains in
`ENNReal` with its existing infinity and `absoluteDifference` conventions;
no separate summability or finiteness premise is inserted.  The standalone
real aggregate is embedded by `ENNReal.ofReal`, which may clip a negative
value.  This clipping is harmless only under the conditional almost-everywhere
bridge that identifies it with the nonnegative initial series.
-/

@[expose] public section

namespace Boltzmann.Main

open Boltzmann.Estimates Boltzmann.Kinetic Boltzmann.Molecule
  Boltzmann.Statistical MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false
set_option warningAsError true

/-- The explicit almost-everywhere layer-zero boundary sufficient to compare
the exact and truncated correlations in the later `L1` consumer. -/
def Proposition325LayerZeroTruncationMatch
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters) : Prop :=
  ∀ (s : ℕ), 1 ≤ s → s ≤ parameters.A 0 →
    data.correlation s 0 =ᵐ[volume] data.truncatedCorrelation s 0

/-- The literal finite layer-zero cumulant sum in equation (3.15). -/
noncomputable def proposition325LayerZeroCumulantExpansion
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (s : ℕ) (z : PaperConfiguration d s) : ℝ :=
  ∑ H : PaperLabelSubset s,
    oneParticleTensorComplement (data.fA 0) H.1 z *
      data.cumulant H.1 0 (restrictPaperConfiguration H z)

/-- The minimal representation-neutral clauses of equations (3.15) and
(3.18) identify the zero-layer truncated correlation with the literal
cumulant sum. -/
theorem
    truncatedCorrelation_zero_eq_proposition325LayerZeroCumulantExpansion_of_initialTotalErrorZero
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    (h315 : Proposition325Equation315 data)
    (h318zero : Proposition325InitialTotalErrorZero data)
    {s : ℕ} (hs1 : 1 ≤ s) (hsA : s ≤ parameters.A 0)
    (z : PaperConfiguration d s) :
    data.truncatedCorrelation s 0 z =
      proposition325LayerZeroCumulantExpansion data s z := by
  have hzero : data.totalError s 0 z = 0 := h318zero s hs1 hsA z
  have h315zero := h315 ⟨0, by simp⟩ s hs1 hsA z
  simpa [Proposition325Parameters.layerTime,
    proposition325LayerZeroCumulantExpansion, hzero] using h315zero

/-- Equations (3.15) and the zero-layer clause of (3.18) identify the
zero-layer truncated correlation with the literal cumulant sum. -/
theorem truncatedCorrelation_zero_eq_proposition325LayerZeroCumulantExpansion
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h315 : Proposition325Equation315 data)
    (h318 : Proposition325Equation318 data classes integrals)
    {s : ℕ} (hs1 : 1 ≤ s) (hsA : s ≤ parameters.A 0)
    (z : PaperConfiguration d s) :
    data.truncatedCorrelation s 0 z =
      proposition325LayerZeroCumulantExpansion data s z := by
  exact
    truncatedCorrelation_zero_eq_proposition325LayerZeroCumulantExpansion_of_initialTotalErrorZero
      h315 h318.1 hs1 hsA z

/-- Under the explicit layer-zero match, the complete cumulant aggregate is
almost everywhere the literal equation-(1.11) initial series.  The structural
input is exactly equation (3.15) and the layer-zero clause of (3.18). -/
theorem
    ofReal_proposition325LayerZeroCumulantExpansion_symm_ae_eq_initialSeries_of_initialTotalErrorZero
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {initial : Proposition325InitialLaw d parameters}
    {originalFlow : Proposition325OriginalFlowRealization d}
    (hinitial : data.MatchesInitialLaw initial)
    (hflow : data.MatchesOriginalFlow initial originalFlow)
    (h315 : Proposition325Equation315 data)
    (h318zero : Proposition325InitialTotalErrorZero data)
    (hzero : Proposition325LayerZeroTruncationMatch data)
    {s : ℕ} (hs1 : 1 ≤ s) (hsA : s ≤ parameters.A 0) :
    (fun z : Boltzmann.Configuration d s ↦
      ENNReal.ofReal
        (proposition325LayerZeroCumulantExpansion data s
          ((paperConfigurationMeasurableEquiv d s).symm z))) =ᵐ[volume]
      fun z : Boltzmann.Configuration d s ↦
        correlationRescaling d parameters.epsilon s *
          ∑' n : ℕ, inverseFactorial n *
            ∫⁻ zTail : Boltzmann.Configuration d n,
              initialSectorDensity parameters.epsilon
                data.initialOneParticleDensity
                (appendConfiguration z zTail) ∂volume := by
  have hseries :=
    rescaledCorrelation_originalGrandCanonicalEvolution_zero_ae_eq_initialSeries
      originalFlow.regularity originalFlow.dimension_at_least_two
      parameters.epsilon_positive initial.oneParticleDensity s
  have hzeroSymm :=
    ((measurePreserving_paperConfigurationToConfiguration d s).symm)
      |>.quasiMeasurePreserving.ae_eq_comp (hzero s hs1 hsA)
  filter_upwards [hseries, hzeroSymm] with z hz hzeroz
  have hcorrelation :
      proposition325LayerZeroCumulantExpansion data s
          ((paperConfigurationMeasurableEquiv d s).symm z) =
        (rescaledCorrelation parameters.epsilon
          (originalGrandCanonicalEvolution originalFlow.regularity
            originalFlow.dimension_at_least_two parameters.epsilon_positive
            initial.oneParticleDensity) s 0 z).toReal := by
    calc
      proposition325LayerZeroCumulantExpansion data s
          ((paperConfigurationMeasurableEquiv d s).symm z) =
          data.truncatedCorrelation s 0
            ((paperConfigurationMeasurableEquiv d s).symm z) :=
        (truncatedCorrelation_zero_eq_proposition325LayerZeroCumulantExpansion_of_initialTotalErrorZero
          h315 h318zero hs1 hsA _).symm
      _ = data.correlation s 0
            ((paperConfigurationMeasurableEquiv d s).symm z) :=
        hzeroz.symm
      _ = _ := hflow.correlation_symm_apply s 0 z
  rw [hcorrelation,
    ENNReal.ofReal_toReal
      (hflow.rescaledCorrelation_ne_top s 0 z), hz, ← hinitial.1]

/-- Under the explicit layer-zero match, the Proposition-3.25 cumulant
aggregate is almost everywhere the literal equation-(1.11) initial series.
No equality of individual cumulants is inferred from this aggregate result. -/
theorem
    ofReal_proposition325LayerZeroCumulantExpansion_symm_ae_eq_initialSeries
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    {initial : Proposition325InitialLaw d parameters}
    {originalFlow : Proposition325OriginalFlowRealization d}
    (hinitial : data.MatchesInitialLaw initial)
    (hflow : data.MatchesOriginalFlow initial originalFlow)
    (h315 : Proposition325Equation315 data)
    (h318 : Proposition325Equation318 data classes integrals)
    (hzero : Proposition325LayerZeroTruncationMatch data)
    {s : ℕ} (hs1 : 1 ≤ s) (hsA : s ≤ parameters.A 0) :
    (fun z : Boltzmann.Configuration d s ↦
      ENNReal.ofReal
        (proposition325LayerZeroCumulantExpansion data s
          ((paperConfigurationMeasurableEquiv d s).symm z))) =ᵐ[volume]
      fun z : Boltzmann.Configuration d s ↦
        correlationRescaling d parameters.epsilon s *
          ∑' n : ℕ, inverseFactorial n *
            ∫⁻ zTail : Boltzmann.Configuration d n,
              initialSectorDensity parameters.epsilon
                data.initialOneParticleDensity
                (appendConfiguration z zTail) ∂volume := by
  exact
    ofReal_proposition325LayerZeroCumulantExpansion_symm_ae_eq_initialSeries_of_initialTotalErrorZero
      hinitial hflow h315 h318.1 hzero hs1 hsA

/-- The equation-(1.18) zero-time bound stated on the exact layer-zero
Proposition-3.25 cumulant aggregate.  This is still a bound on the complete
finite subset sum; it does not assert a formula for an individual cumulant. -/
def Proposition325LayerZeroCumulantExpansionBound
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters) : Prop :=
  ∀ s : ℕ, 1 ≤ s → (s : ℝ) ≤ |Real.log parameters.epsilon| →
    (∫⁻ z : Boltzmann.Configuration d s,
      absoluteDifference
        (ENNReal.ofReal
          (proposition325LayerZeroCumulantExpansion data s
            ((paperConfigurationMeasurableEquiv d s).symm z)))
        (boltzmannProductComparison parameters.epsilon s
          (fun w ↦ data.initialOneParticleDensity w) z) ∂volume) ≤
      ENNReal.ofReal (Real.rpow parameters.epsilon (paperTheta d))

/-- The literal initial-series boundary is exactly the complete layer-zero
aggregate boundary under only equation (3.15), the zero-layer clause of
equation (3.18), and the explicit representation seams. -/
theorem
    initialSeriesZeroTimeCorrelationBound_iff_proposition325LayerZeroCumulantExpansionBound_of_initialTotalErrorZero
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {initial : Proposition325InitialLaw d parameters}
    {originalFlow : Proposition325OriginalFlowRealization d}
    (hdimension : parameters.DimensionCompatible d)
    (hinitial : data.MatchesInitialLaw initial)
    (hflow : data.MatchesOriginalFlow initial originalFlow)
    (h315 : Proposition325Equation315 data)
    (h318zero : Proposition325InitialTotalErrorZero data)
    (hzero : Proposition325LayerZeroTruncationMatch data) :
    InitialSeriesZeroTimeCorrelationBound parameters.epsilon
        data.initialOneParticleDensity ↔
      Proposition325LayerZeroCumulantExpansionBound data := by
  have hdpos : 1 ≤ d := le_trans (by decide) originalFlow.dimension_at_least_two
  constructor
  · intro hinitialSeries s hs1 hslog
    have hsA : s ≤ parameters.A 0 :=
      ((parameters.A_terminal_spec s).2 hslog).trans
        (A_terminal_le_A_zero parameters hdimension hdpos)
    have hae :=
      ofReal_proposition325LayerZeroCumulantExpansion_symm_ae_eq_initialSeries_of_initialTotalErrorZero
        hinitial hflow h315 h318zero hzero hs1 hsA
    have herror :
        (fun z : Boltzmann.Configuration d s ↦
          absoluteDifference
            (correlationRescaling d parameters.epsilon s *
              ∑' n : ℕ, inverseFactorial n *
                ∫⁻ zTail : Boltzmann.Configuration d n,
                  initialSectorDensity parameters.epsilon
                    data.initialOneParticleDensity
                    (appendConfiguration z zTail) ∂volume)
            (boltzmannProductComparison parameters.epsilon s
              (fun w ↦ data.initialOneParticleDensity w) z)) =ᵐ[volume]
          fun z : Boltzmann.Configuration d s ↦
            absoluteDifference
              (ENNReal.ofReal
                (proposition325LayerZeroCumulantExpansion data s
                  ((paperConfigurationMeasurableEquiv d s).symm z)))
              (boltzmannProductComparison parameters.epsilon s
                (fun w ↦ data.initialOneParticleDensity w) z) := by
      filter_upwards [hae] with z hz
      rw [hz]
    rw [← lintegral_congr_ae herror]
    exact hinitialSeries s hs1 hslog
  · intro hcumulant s hs1 hslog
    have hsA : s ≤ parameters.A 0 :=
      ((parameters.A_terminal_spec s).2 hslog).trans
        (A_terminal_le_A_zero parameters hdimension hdpos)
    have hae :=
      ofReal_proposition325LayerZeroCumulantExpansion_symm_ae_eq_initialSeries_of_initialTotalErrorZero
        hinitial hflow h315 h318zero hzero hs1 hsA
    have herror :
        (fun z : Boltzmann.Configuration d s ↦
          absoluteDifference
            (correlationRescaling d parameters.epsilon s *
              ∑' n : ℕ, inverseFactorial n *
                ∫⁻ zTail : Boltzmann.Configuration d n,
                  initialSectorDensity parameters.epsilon
                    data.initialOneParticleDensity
                    (appendConfiguration z zTail) ∂volume)
            (boltzmannProductComparison parameters.epsilon s
              (fun w ↦ data.initialOneParticleDensity w) z)) =ᵐ[volume]
          fun z : Boltzmann.Configuration d s ↦
            absoluteDifference
              (ENNReal.ofReal
                (proposition325LayerZeroCumulantExpansion data s
                  ((paperConfigurationMeasurableEquiv d s).symm z)))
              (boltzmannProductComparison parameters.epsilon s
                (fun w ↦ data.initialOneParticleDensity w) z) := by
      filter_upwards [hae] with z hz
      rw [hz]
    rw [lintegral_congr_ae herror]
    exact hcumulant s hs1 hslog

/-- The literal initial-series zero-time boundary is exactly the boundary on
the complete Proposition-3.25 layer-zero cumulant aggregate, conditional on
the explicit missing correlation/truncation match. -/
theorem
    initialSeriesZeroTimeCorrelationBound_iff_proposition325LayerZeroCumulantExpansionBound
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    {initial : Proposition325InitialLaw d parameters}
    {originalFlow : Proposition325OriginalFlowRealization d}
    (hdimension : parameters.DimensionCompatible d)
    (hinitial : data.MatchesInitialLaw initial)
    (hflow : data.MatchesOriginalFlow initial originalFlow)
    (h315 : Proposition325Equation315 data)
    (h318 : Proposition325Equation318 data classes integrals)
    (hzero : Proposition325LayerZeroTruncationMatch data) :
    InitialSeriesZeroTimeCorrelationBound parameters.epsilon
        data.initialOneParticleDensity ↔
      Proposition325LayerZeroCumulantExpansionBound data := by
  exact
    initialSeriesZeroTimeCorrelationBound_iff_proposition325LayerZeroCumulantExpansionBound_of_initialTotalErrorZero
      hdimension hinitial hflow h315 h318.1 hzero

/-- The generated original-flow zero-time boundary is exactly the complete
layer-zero aggregate bound under the representation-neutral consumer view.
This convenience is the sole bundled entry point needed by a terminal common
context; the lower declarations retain their minimal individual predicates. -/
theorem
    zeroTimeCorrelationBound_iff_proposition325LayerZeroCumulantExpansionBound_of_representationNeutralConsumerView
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {initial : Proposition325InitialLaw d parameters}
    {originalFlow : Proposition325OriginalFlowRealization d}
    (hdimension : parameters.DimensionCompatible d)
    (hinitial : data.MatchesInitialLaw initial)
    (hflow : data.MatchesOriginalFlow initial originalFlow)
    (formulae : Proposition325RepresentationNeutralConsumerView data)
    (hzero : Proposition325LayerZeroTruncationMatch data) :
    ZeroTimeCorrelationBound parameters.epsilon parameters.epsilon_positive
        initial.oneParticleDensity originalFlow.regularity
        originalFlow.dimension_at_least_two ↔
      Proposition325LayerZeroCumulantExpansionBound data := by
  rw [zeroTimeCorrelationBound_iff_initialSeriesZeroTimeCorrelationBound]
  rw [← hinitial.1]
  exact
    initialSeriesZeroTimeCorrelationBound_iff_proposition325LayerZeroCumulantExpansionBound_of_initialTotalErrorZero
      hdimension hinitial hflow formulae.equation315
        formulae.initialTotalErrorZero hzero

end

end Boltzmann.Main

#print axioms Boltzmann.Main.truncatedCorrelation_zero_eq_proposition325LayerZeroCumulantExpansion_of_initialTotalErrorZero
#print axioms Boltzmann.Main.truncatedCorrelation_zero_eq_proposition325LayerZeroCumulantExpansion
#print axioms Boltzmann.Main.ofReal_proposition325LayerZeroCumulantExpansion_symm_ae_eq_initialSeries_of_initialTotalErrorZero
#print axioms Boltzmann.Main.ofReal_proposition325LayerZeroCumulantExpansion_symm_ae_eq_initialSeries
#print axioms Boltzmann.Main.initialSeriesZeroTimeCorrelationBound_iff_proposition325LayerZeroCumulantExpansionBound_of_initialTotalErrorZero
#print axioms Boltzmann.Main.initialSeriesZeroTimeCorrelationBound_iff_proposition325LayerZeroCumulantExpansionBound
#print axioms Boltzmann.Main.zeroTimeCorrelationBound_iff_proposition325LayerZeroCumulantExpansionBound_of_representationNeutralConsumerView
