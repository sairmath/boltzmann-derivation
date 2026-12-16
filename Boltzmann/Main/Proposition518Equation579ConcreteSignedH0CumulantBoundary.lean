module

public import Boltzmann.Estimates.Proposition518Equation579UnorderedPenroseH0FilteredSignedSum
public import Boltzmann.Main.Proposition325LayerZeroCumulantExpansionBoundary

/-!
# Concrete signed equation-(5.79) layer-zero cumulant boundary

Printed page 55, equations (5.78)--(5.79), regroups the signed `H1`/forest
sum by the carrier `H0 = H1 union p(L2)`.  Equation (3.15) on printed page 34
places every resulting individual cumulant in a finite `H0` sum, while the
zero-layer clause of (3.18) removes the corresponding truncation error.
Equation (1.11) on printed page 5 is the exact initial series, while equation
(1.18) on printed page 6 is its zero-time correlation bound.  This module
isolates the exact consumer seam from the concrete canonical-`H0` Penrose sum
to the layer-zero aggregate and
then to the existing initial-series boundary.

The representation premise is genuinely termwise: for every `H0`, the actual
cumulant is almost everywhere the concrete
`equation579UnorderedPenroseH0FilteredFixedMultiplierSum`.  There is no free
function standing for a signed equation-(5.79) expression.  The same single
`parameters.epsilon` is used in every term, and the remaining real coefficient
is exposed with all of its `s`, `H0`, `H1`, certified-output, and ambient
configuration dependencies.  Full ambient `z` dependence is retained because
the printed expression has not been proved to factor through `z_H0`.

The almost-everywhere qualifier is essential: the upstream fixed Boolean
multiplier agrees with the printed selected-close/allowed-far physical factors
only away from exact contact.  The finite aggregate theorem consumes the
individual identities in their stated direction.  It does not infer any
termwise fact from an aggregate equality.

The coefficient is not constructed or identified with the retained tensor,
external factors, tail integrand, sector normalization, real partition
normalization, or a cumulant.  This module does not choose the paper's tensor
carrier `H` or identify it with `H0` or `H1`; prove factorization through
restriction; construct the infinite particle-number sum; establish
measurability, integrability, or summability; or prove an individual cumulant
identity.  It inherits the concrete unordered Penrose representation and does
not assert that its selection range is the type of all paper forests.  It
constructs no `L1`, no `L1 union L2`, and no no-isolated-vertices forest on
`H0`.

The final theorem is only a conditional equivalence with
`InitialSeriesZeroTimeCorrelationBound`.  It assumes equations (3.15), (3.18),
the initial-law and flow realizations, the layer-zero truncation match, and the
concrete termwise representation.  It proves neither any of those premises,
Proposition 5.18 or its estimate (5.71), the missing `B0` estimate, the
zero-time bound itself, nor Theorem 1.  As in the upstream aggregate boundary,
`ENNReal.ofReal` can clip a negative real sum; the conditional exact bridge is
what relates that sum to the nonnegative initial series.
-/

@[expose] public section

namespace Boltzmann.Main

open Boltzmann.Combinatorics Boltzmann.Estimates Boltzmann.Kinetic
  Boltzmann.Molecule Boltzmann.Statistical MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false
set_option warningAsError true

/-- The missing per-`H0` representation by the concrete canonical-filtered
signed Penrose sum.  The right side is fixed definitionally rather than being
an arbitrary supplied signed function. -/
def Proposition518Equation579ConcreteSignedCumulantRepresentation
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (coefficient : ∀ (s : ℕ) (_H0 H1 : PaperLabelSubset s),
      {output : Equation579UnorderedPenroseForest H1 //
        output ∈ (equation579UnorderedPenroseSpecification H1).range
          (equation579UnorderedPenrosePossibleEdges H1)} →
        PaperConfiguration d s → ℝ) : Prop :=
  ∀ (s : ℕ), 1 ≤ s → s ≤ parameters.A 0 →
    ∀ H0 : PaperLabelSubset s,
      (fun z : PaperConfiguration d s ↦
        data.cumulant H0.1 0 (restrictPaperConfiguration H0 z)) =ᵐ[volume]
        equation579UnorderedPenroseH0FilteredFixedMultiplierSum
          H0 parameters.epsilon (coefficient s H0)

/-- The literal equation-(3.15) finite `H0` aggregate after replacing every
individual cumulant by its concrete canonical-filtered signed Penrose sum. -/
noncomputable def proposition518LayerZeroConcreteSignedEquation579Expansion
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (coefficient : ∀ (s : ℕ) (_H0 H1 : PaperLabelSubset s),
      {output : Equation579UnorderedPenroseForest H1 //
        output ∈ (equation579UnorderedPenroseSpecification H1).range
          (equation579UnorderedPenrosePossibleEdges H1)} →
        PaperConfiguration d s → ℝ)
    (s : ℕ) (z : PaperConfiguration d s) : ℝ :=
  ∑ H0 : PaperLabelSubset s,
    oneParticleTensorComplement (data.fA 0) H0.1 z *
      equation579UnorderedPenroseH0FilteredFixedMultiplierSum
        H0 parameters.epsilon (coefficient s H0) z

/-- The termwise concrete representation lifts through the finite `H0` sum to
the exact layer-zero cumulant aggregate.  Only the supplied termwise-to-
aggregate direction is used. -/
theorem
    proposition518LayerZeroConcreteSignedEquation579Expansion_ae_eq_cumulantExpansion
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {coefficient : ∀ (s : ℕ) (_H0 H1 : PaperLabelSubset s),
      {output : Equation579UnorderedPenroseForest H1 //
        output ∈ (equation579UnorderedPenroseSpecification H1).range
          (equation579UnorderedPenrosePossibleEdges H1)} →
        PaperConfiguration d s → ℝ}
    (hrepresentation :
      Proposition518Equation579ConcreteSignedCumulantRepresentation
        data coefficient)
    {s : ℕ} (hs1 : 1 ≤ s) (hsA : s ≤ parameters.A 0) :
    proposition518LayerZeroConcreteSignedEquation579Expansion
        data coefficient s =ᵐ[volume]
      proposition325LayerZeroCumulantExpansion data s := by
  classical
  have hall :
      ∀ᵐ z : PaperConfiguration d s ∂volume,
        ∀ H0 ∈ (Finset.univ : Finset (PaperLabelSubset s)),
          equation579UnorderedPenroseH0FilteredFixedMultiplierSum
              H0 parameters.epsilon (coefficient s H0) z =
            data.cumulant H0.1 0 (restrictPaperConfiguration H0 z) := by
    apply (Finset.eventually_all
      (Finset.univ : Finset (PaperLabelSubset s))).2
    intro H0 _
    exact (hrepresentation s hs1 hsA H0).symm
  filter_upwards [hall] with z hz
  unfold proposition518LayerZeroConcreteSignedEquation579Expansion
    proposition325LayerZeroCumulantExpansion
  apply Finset.sum_congr rfl
  intro H0 hH0
  rw [hz H0 hH0]

/-- The paper-rate zero-time bound stated on the complete finite concrete
signed equation-(5.79) layer-zero aggregate. -/
def Proposition518LayerZeroConcreteSignedEquation579ExpansionBound
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (coefficient : ∀ (s : ℕ) (_H0 H1 : PaperLabelSubset s),
      {output : Equation579UnorderedPenroseForest H1 //
        output ∈ (equation579UnorderedPenroseSpecification H1).range
          (equation579UnorderedPenrosePossibleEdges H1)} →
        PaperConfiguration d s → ℝ) : Prop :=
  ∀ s : ℕ, 1 ≤ s → (s : ℝ) ≤ |Real.log parameters.epsilon| →
    (∫⁻ z : Boltzmann.Configuration d s,
      absoluteDifference
        (ENNReal.ofReal
          (proposition518LayerZeroConcreteSignedEquation579Expansion
            data coefficient s
              ((paperConfigurationMeasurableEquiv d s).symm z)))
        (boltzmannProductComparison parameters.epsilon s
          (fun w ↦ data.initialOneParticleDensity w) z) ∂volume) ≤
      ENNReal.ofReal (Real.rpow parameters.epsilon (paperTheta d))

/-- Conditional on the genuine per-`H0` concrete signed representation, the
literal initial-series zero-time boundary is exactly the bound on the
canonical-filtered signed equation-(5.79) aggregate. -/
theorem
    initialSeriesZeroTimeCorrelationBound_iff_proposition518LayerZeroConcreteSignedEquation579ExpansionBound
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    {initial : Proposition325InitialLaw d parameters}
    {originalFlow : Proposition325OriginalFlowRealization d}
    {coefficient : ∀ (s : ℕ) (_H0 H1 : PaperLabelSubset s),
      {output : Equation579UnorderedPenroseForest H1 //
        output ∈ (equation579UnorderedPenroseSpecification H1).range
          (equation579UnorderedPenrosePossibleEdges H1)} →
        PaperConfiguration d s → ℝ}
    (hdimension : parameters.DimensionCompatible d)
    (hinitial : data.MatchesInitialLaw initial)
    (hflow : data.MatchesOriginalFlow initial originalFlow)
    (h315 : Proposition325Equation315 data)
    (h318 : Proposition325Equation318 data classes integrals)
    (hzero : Proposition325LayerZeroTruncationMatch data)
    (hrepresentation :
      Proposition518Equation579ConcreteSignedCumulantRepresentation
        data coefficient) :
    InitialSeriesZeroTimeCorrelationBound parameters.epsilon
        data.initialOneParticleDensity ↔
      Proposition518LayerZeroConcreteSignedEquation579ExpansionBound
        data coefficient := by
  rw [initialSeriesZeroTimeCorrelationBound_iff_proposition325LayerZeroCumulantExpansionBound
    hdimension hinitial hflow h315 h318 hzero]
  have hdpos : 1 ≤ d := le_trans (by decide) originalFlow.dimension_at_least_two
  constructor
  · intro hcumulant s hs1 hslog
    have hsA : s ≤ parameters.A 0 :=
      ((parameters.A_terminal_spec s).2 hslog).trans
        (A_terminal_le_A_zero parameters hdimension hdpos)
    have hexpansionPaper :=
      proposition518LayerZeroConcreteSignedEquation579Expansion_ae_eq_cumulantExpansion
        hrepresentation hs1 hsA
    have hexpansionSymm :=
      ((measurePreserving_paperConfigurationToConfiguration d s).symm)
        |>.quasiMeasurePreserving.ae_eq_comp hexpansionPaper
    have hintegral :
        (∫⁻ z : Boltzmann.Configuration d s,
          absoluteDifference
            (ENNReal.ofReal
              (proposition518LayerZeroConcreteSignedEquation579Expansion
                data coefficient s
                  ((paperConfigurationMeasurableEquiv d s).symm z)))
            (boltzmannProductComparison parameters.epsilon s
              (fun w ↦ data.initialOneParticleDensity w) z) ∂volume) =
          ∫⁻ z : Boltzmann.Configuration d s,
            absoluteDifference
              (ENNReal.ofReal
                (proposition325LayerZeroCumulantExpansion data s
                  ((paperConfigurationMeasurableEquiv d s).symm z)))
              (boltzmannProductComparison parameters.epsilon s
                (fun w ↦ data.initialOneParticleDensity w) z) ∂volume := by
      apply lintegral_congr_ae
      filter_upwards [hexpansionSymm] with z hz
      change proposition518LayerZeroConcreteSignedEquation579Expansion
          data coefficient s ((paperConfigurationMeasurableEquiv d s).symm z) =
        proposition325LayerZeroCumulantExpansion data s
          ((paperConfigurationMeasurableEquiv d s).symm z) at hz
      rw [hz]
    rw [hintegral]
    exact hcumulant s hs1 hslog
  · intro hsigned s hs1 hslog
    have hsA : s ≤ parameters.A 0 :=
      ((parameters.A_terminal_spec s).2 hslog).trans
        (A_terminal_le_A_zero parameters hdimension hdpos)
    have hexpansionPaper :=
      proposition518LayerZeroConcreteSignedEquation579Expansion_ae_eq_cumulantExpansion
        hrepresentation hs1 hsA
    have hexpansionSymm :=
      ((measurePreserving_paperConfigurationToConfiguration d s).symm)
        |>.quasiMeasurePreserving.ae_eq_comp hexpansionPaper
    have hintegral :
        (∫⁻ z : Boltzmann.Configuration d s,
          absoluteDifference
            (ENNReal.ofReal
              (proposition518LayerZeroConcreteSignedEquation579Expansion
                data coefficient s
                  ((paperConfigurationMeasurableEquiv d s).symm z)))
            (boltzmannProductComparison parameters.epsilon s
              (fun w ↦ data.initialOneParticleDensity w) z) ∂volume) =
          ∫⁻ z : Boltzmann.Configuration d s,
            absoluteDifference
              (ENNReal.ofReal
                (proposition325LayerZeroCumulantExpansion data s
                  ((paperConfigurationMeasurableEquiv d s).symm z)))
              (boltzmannProductComparison parameters.epsilon s
                (fun w ↦ data.initialOneParticleDensity w) z) ∂volume := by
      apply lintegral_congr_ae
      filter_upwards [hexpansionSymm] with z hz
      change proposition518LayerZeroConcreteSignedEquation579Expansion
          data coefficient s ((paperConfigurationMeasurableEquiv d s).symm z) =
        proposition325LayerZeroCumulantExpansion data s
          ((paperConfigurationMeasurableEquiv d s).symm z) at hz
      rw [hz]
    rw [← hintegral]
    exact hsigned s hs1 hslog

end

end Boltzmann.Main
