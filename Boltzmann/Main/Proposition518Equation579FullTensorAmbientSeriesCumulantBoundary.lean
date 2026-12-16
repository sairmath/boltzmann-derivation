module

public import Boltzmann.Estimates.Proposition518Equation579H0FilteredAmbientIntegralTsum
public import Boltzmann.Main.Proposition518Equation579ConcreteSignedH0CumulantBoundary

/-!
# Full-tensor ambient-series equation-(5.79) cumulant boundary

## Paper source and explicit carrier choice

Equation (3.15) on printed page 34 writes the layer-zero initial series as a
finite sum of tensor complements times individual cumulants.  The zero-layer
clause of (3.18) removes the truncation error.  On printed page 55, equations
(5.74)--(5.79) expand the particle-number series, retained subsets, and
Penrose factors.  Equation (1.11) on printed page 5 is the initial series, and
equation (1.18) on printed page 6 is its zero-time correlation bound.

This module makes one visible implementation choice: the independent tensor
carrier in `equation579AmbientSeriesRealCoefficient` is the full literal
particle-label set `[s]`.  Equation (5.79) prints an unsubscripted `H`; the
paper does not identify it there with `[s]`, `H0`, or `H1`.  The full carrier
below is therefore a conditional Lean specialization, not a repaired reading
or an identification attributed to the paper.

## Representation boundary

The representation premise remains strong and genuinely termwise.  For every
admissible `s` and every target `H0`, it assumes that the actual initial
cumulant is almost everywhere the exact canonical-`H0` finite sum with the
ambient-series coefficient and the full tensor carrier.  The coefficient is
independent of the target `H0` and certified output `F`; those variables still
control the canonical filter and concrete Penrose multiplier.  The same
single `parameters.epsilon` is used by the coefficient series and multiplier.

The cumulant on the left factors through `restrictPaperConfiguration H0`,
whereas the concrete right side still sees the full ambient configuration.
No theorem here proves the resulting factor-through property or the supplied
individual-cumulant identity.  The finite aggregate theorem transports only
from the termwise premise to the aggregate equality; it never infers a
termwise identity from an aggregate statement.

Under equation (3.16), the full-carrier ambient integration theorems show that
the exact fixed-`n` integral sequence has the actual cumulant integral as its
`HasSum` limit, conditional on the same representation premise.  This does
not create a printed fixed-`n` series or a pointwise contact identity.

## Main boundary and nonclaims

The final equivalence retains the initial-law, flow, equations-(3.15)/(3.18),
layer-zero truncation, dimension, and termwise representation premises of the
existing Main boundary.  Its right side is the zero-time paper-rate bound for
the explicitly specialized finite aggregate.  It proves an equivalence of
conditional boundaries, not either bound.

The concrete certified output range is not identified with all paper forests,
and no paper `L1`, complete `L1 union L2`, support equality, or no-isolated
forest is constructed.  There is no identification `H = H0` or `H = H1`, no
factorization through `z_H0`, no outer analytic sum over `H0`, and no
aggregate-to-termwise inference.  This module does not prove the individual
cumulant representation, all of signed (5.79), estimate (5.71), Proposition
5.18, the zero-time bound, or Theorem 1.  The existing `ENNReal.ofReal`
clipping caveat for a negative real aggregate is unchanged.
-/

@[expose] public section

namespace Boltzmann.Main

open Boltzmann.Combinatorics Boltzmann.Estimates Boltzmann.Kinetic
  Boltzmann.Molecule Boltzmann.Statistical MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false
set_option warningAsError true

private def fullPaperLabelSubset (s : ℕ) : PaperLabelSubset s :=
  ⟨paperParticleLabelSet s, Finset.mem_powerset.mpr (by simp)⟩

private noncomputable def fullTensorAmbientSeriesCoefficient
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (s : ℕ) (_H0 H1 : PaperLabelSubset s)
    (_F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)})
    (z : PaperConfiguration d s) : ℝ :=
  equation579AmbientSeriesRealCoefficient data (fullPaperLabelSubset s) H1 z

/-- The supplied per-`H0` cumulant representation with the actual ambient
series coefficient and an explicitly chosen full tensor carrier. -/
def Proposition518Equation579FullTensorAmbientSeriesCumulantRepresentation
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters) : Prop :=
  ∀ (s : ℕ), 1 ≤ s → s ≤ parameters.A 0 →
    ∀ H0 : PaperLabelSubset s,
      (fun z : PaperConfiguration d s ↦
        data.cumulant H0.1 0 (restrictPaperConfiguration H0 z)) =ᵐ[volume]
        equation579H0FilteredAmbientSeriesSum
          data (fullPaperLabelSubset s) H0

private theorem fullTensorAmbientSeriesRepresentation_to_concrete
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    (hrepresentation :
      Proposition518Equation579FullTensorAmbientSeriesCumulantRepresentation
        data) :
    Proposition518Equation579ConcreteSignedCumulantRepresentation data
      (fullTensorAmbientSeriesCoefficient data) := by
  change Proposition518Equation579ConcreteSignedCumulantRepresentation data
    (fun s _H0 H1 _F z ↦
      equation579AmbientSeriesRealCoefficient
        data (fullPaperLabelSubset s) H1 z)
  intro s hs1 hsA H0
  change (fun z : PaperConfiguration d s ↦
      data.cumulant H0.1 0 (restrictPaperConfiguration H0 z)) =ᵐ[volume]
    equation579H0FilteredAmbientSeriesSum
      data (fullPaperLabelSubset s) H0
  exact hrepresentation s hs1 hsA H0

/-- The literal layer-zero finite `H0` aggregate after choosing the full
tensor carrier and the actual ambient-series coefficient. -/
noncomputable def proposition518LayerZeroFullTensorAmbientSeriesExpansion
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (s : ℕ) (z : PaperConfiguration d s) : ℝ :=
  ∑ H0 : PaperLabelSubset s,
    oneParticleTensorComplement (data.fA 0) H0.1 z *
      equation579H0FilteredAmbientSeriesSum
        data (fullPaperLabelSubset s) H0 z

/-- The supplied specialized representation transports through the finite
`H0` aggregate in the termwise-to-aggregate direction. -/
theorem
    proposition518LayerZeroFullTensorAmbientSeriesExpansion_ae_eq_cumulantExpansion
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    (hrepresentation :
      Proposition518Equation579FullTensorAmbientSeriesCumulantRepresentation
        data)
    {s : ℕ} (hs1 : 1 ≤ s) (hsA : s ≤ parameters.A 0) :
    proposition518LayerZeroFullTensorAmbientSeriesExpansion data s =ᵐ[volume]
      proposition325LayerZeroCumulantExpansion data s := by
  have h :=
    proposition518LayerZeroConcreteSignedEquation579Expansion_ae_eq_cumulantExpansion
      (fullTensorAmbientSeriesRepresentation_to_concrete hrepresentation)
        hs1 hsA
  change proposition518LayerZeroFullTensorAmbientSeriesExpansion data s =ᵐ[volume]
    proposition325LayerZeroCumulantExpansion data s at h
  exact h

/-- Under the same supplied representation, the exact fixed-`n` ambient
integrals converge to the integral of the actual `H0` cumulant. -/
theorem hasSum_integral_fixedNFullTensorCoefficient_eq_cumulant
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (hrepresentation :
      Proposition518Equation579FullTensorAmbientSeriesCumulantRepresentation
        data)
    (hs1 : 1 ≤ s) (hsA : s ≤ parameters.A 0)
    (H0 : PaperLabelSubset s) :
    HasSum (fun n : ℕ ↦
      ∫ z : PaperConfiguration d s,
        equation579H0FilteredFixedNRealCoefficientSum
          data (fullPaperLabelSubset s) H0 n z ∂volume)
      (∫ z : PaperConfiguration d s,
        data.cumulant H0.1 0 (restrictPaperConfiguration H0 z) ∂volume) := by
  have h :=
    hasSum_integral_equation579H0FilteredFixedNRealCoefficientSum_eq_ambientSeriesSum_of_full
      h316 (fullPaperLabelSubset s) H0 rfl
  have heq :
      (∫ z : PaperConfiguration d s,
        equation579H0FilteredAmbientSeriesSum
          data (fullPaperLabelSubset s) H0 z ∂volume) =
      ∫ z : PaperConfiguration d s,
        data.cumulant H0.1 0 (restrictPaperConfiguration H0 z) ∂volume :=
    integral_congr_ae (hrepresentation s hs1 hsA H0).symm
  rw [heq] at h
  exact h

/-- The zero-time paper-rate bound for the finite aggregate with the explicit
full tensor carrier and actual ambient-series coefficient. -/
def Proposition518LayerZeroFullTensorAmbientSeriesExpansionBound
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters) : Prop :=
  ∀ s : ℕ, 1 ≤ s → (s : ℝ) ≤ |Real.log parameters.epsilon| →
    (∫⁻ z : Boltzmann.Configuration d s,
      absoluteDifference
        (ENNReal.ofReal
          (proposition518LayerZeroFullTensorAmbientSeriesExpansion data s
            ((paperConfigurationMeasurableEquiv d s).symm z)))
        (boltzmannProductComparison parameters.epsilon s
          (fun w ↦ data.initialOneParticleDensity w) z) ∂volume) ≤
      ENNReal.ofReal (Real.rpow parameters.epsilon (paperTheta d))

/-- The existing Main zero-time boundary specialized to the actual ambient
series coefficient with the explicitly chosen full tensor carrier. -/
theorem
    initialSeriesZeroTimeCorrelationBound_iff_fullTensorAmbientSeriesExpansionBound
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
    (hzero : Proposition325LayerZeroTruncationMatch data)
    (hrepresentation :
      Proposition518Equation579FullTensorAmbientSeriesCumulantRepresentation
        data) :
    InitialSeriesZeroTimeCorrelationBound parameters.epsilon
        data.initialOneParticleDensity ↔
      Proposition518LayerZeroFullTensorAmbientSeriesExpansionBound data := by
  have h :=
    initialSeriesZeroTimeCorrelationBound_iff_proposition518LayerZeroConcreteSignedEquation579ExpansionBound
      hdimension hinitial hflow h315 h318 hzero
        (fullTensorAmbientSeriesRepresentation_to_concrete hrepresentation)
  change InitialSeriesZeroTimeCorrelationBound parameters.epsilon
      data.initialOneParticleDensity ↔
    Proposition518LayerZeroFullTensorAmbientSeriesExpansionBound data at h
  exact h

#print axioms Proposition518Equation579FullTensorAmbientSeriesCumulantRepresentation
#print axioms proposition518LayerZeroFullTensorAmbientSeriesExpansion
#print axioms proposition518LayerZeroFullTensorAmbientSeriesExpansion_ae_eq_cumulantExpansion
#print axioms hasSum_integral_fixedNFullTensorCoefficient_eq_cumulant
#print axioms Proposition518LayerZeroFullTensorAmbientSeriesExpansionBound
#print axioms initialSeriesZeroTimeCorrelationBound_iff_fullTensorAmbientSeriesExpansionBound

end

end Boltzmann.Main
