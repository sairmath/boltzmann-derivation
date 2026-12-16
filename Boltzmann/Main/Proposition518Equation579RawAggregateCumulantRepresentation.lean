module

public import Boltzmann.Main.Proposition325LayerZeroCumulantExpansionBoundary
public import Boltzmann.Main.Proposition518Equation570CanonicalFiniteTruncatedCorrelationTarget
public import Boltzmann.Main.Proposition518Equation579AggregateInitialSeries
public import Boltzmann.Main.Proposition518Equation579AggregateInitialSeriesBoundary
public import Boltzmann.Main.Proposition518Equation579LayerZeroAggregateFiniteAlgebra
public import Boltzmann.Molecule.Proposition325RepresentationNeutralConsumerView

/-!
# Raw aggregate cumulant representation for equation (5.79)

## Source map

Equation (3.15), the initial-value clause of equation (3.16), and the
zero-layer clause of equation (3.18), all printed page 34, respectively fix
the complete finite cumulant expansion, normalized initial one-particle
factor, and zero-layer error.  Equation (5.23), printed page 43, supplies the
finite Penrose identity.  Equation (5.70), printed page 54, uses the complete
layer-zero aggregate as the zero-time target.

Equations (5.74)--(5.79), printed page 55, expand the same target into the
initial factorial series, apply retained-subset inclusion-exclusion and the
Penrose fiber expansion, and regroup the result by the literal retained
carrier `H0`.  The imported neutral source theorem constructs the complete
aggregate initial-series identity from the initial approximation and an
explicit one-particle-density equality.

The two new theorems perform only the forward composition.  The clauses
constructor keeps equation (3.15), the initial approximation, the zero-layer
error, the independent truncation match, original-flow match, and initial
density equality explicit.  Its ConsumerView wrapper projects exactly the
first three clauses and still requires the truncation, flow, and initial-law
matches separately.  Neither theorem constructs a ConsumerView.  The old
`_of_initialLaw` theorem remains byte-identical and continues its pre-existing
forward `.mp` composition from the legacy packages.

The six lexical imports directly own the layer-zero target bridge, canonical
truncated target, neutral aggregate initial-series source, its predicate and
legacy boundary, the neutral finite aggregate equality, and the ConsumerView
premise type.

## Scope and nonclaims

Every conclusion is aggregate-only.  It contains the finite sum over every
literal `H0`, including the empty carrier, but it neither extracts nor proves
an equality for any individual summand.  The new proof uses no reverse
implication and no aggregate equality is reversed termwise.  It constructs no
legacy class/integral package, `RepresentationAt`, factor-through property,
locality statement, cross-sector coherence, permutation equivariance, raw
Penrose lift, or separate empty-cumulant normalization.

This module does not construct its initial approximation, zero-layer error,
truncation match, flow match, density equality, or ConsumerView.  It does not
prove the termwise form of full equation (5.79), equations (5.81) or (5.82),
Proposition 5.18, a zero-time bound or rate, the missing `B0` estimate, a
positive-time estimate, or Theorem 1.  The neutral constructors are derived
and are not printed verbatim.
-/

@[expose] public section

namespace Boltzmann.Main

open Boltzmann.Estimates Boltzmann.Molecule Boltzmann.Statistical
  MeasureTheory

noncomputable section

set_option autoImplicit false
set_option warningAsError true

/-- The constructed aggregate initial-series identity and its exact boundary
equivalence give the complete raw Penrose aggregate representation.  No
individual retained-carrier identity is inferred. -/
theorem proposition518Equation579RawAggregateCumulantRepresentation_of_initialLaw
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    {initial : Proposition325InitialLaw d parameters}
    {originalFlow : Proposition325OriginalFlowRealization d}
    (h315 : Proposition325Equation315 data)
    (h316 : Proposition325Equation316 data classes integrals)
    (h318 : Proposition325Equation318 data classes integrals)
    (hzero : Proposition325LayerZeroTruncationMatch data)
    (hflow : data.MatchesOriginalFlow initial originalFlow)
    (hinitial : data.MatchesInitialLaw initial) :
    Proposition518Equation579RawAggregateCumulantRepresentation data := by
  exact
    (proposition518Equation579AggregateInitialSeriesIdentity_iff_rawAggregateCumulantRepresentation
      h315 h316 h318 hzero hflow).mp
        (proposition518Equation579AggregateInitialSeriesIdentity h316 hinitial)

private theorem
    equation570CanonicalTruncatedCorrelationTarget_zeroTargetCompatible_of_initialTotalErrorZero
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    (h315 : Proposition325Equation315 data)
    (hinitialTotalErrorZero : Proposition325InitialTotalErrorZero data) :
    ∀ (s : ℕ), 1 ≤ s → s ≤ parameters.A 0 →
      ∀ z : PaperConfiguration d s,
        equation570CanonicalTruncatedCorrelationTarget data
            (paperParticleLabelSet s) z =
          proposition325LayerZeroCumulantExpansion data s z := by
  intro s hs1 hsA z
  rw [equation570CanonicalTruncatedCorrelationTarget_paperParticleLabelSet]
  exact
    truncatedCorrelation_zero_eq_proposition325LayerZeroCumulantExpansion_of_initialTotalErrorZero
      h315 hinitialTotalErrorZero hs1 hsA z

private theorem
    equation570CanonicalTruncatedCorrelationTarget_paper_ae_eq_initialSeriesReal
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {initial : Proposition325InitialLaw d parameters}
    {originalFlow : Proposition325OriginalFlowRealization d}
    (hzero : Proposition325LayerZeroTruncationMatch data)
    (hflow : data.MatchesOriginalFlow initial originalFlow)
    (hs1 : 1 ≤ s) (hsA : s ≤ parameters.A 0) :
    (fun z : Boltzmann.Configuration d s ↦
      equation570CanonicalTruncatedCorrelationTarget data
        (paperParticleLabelSet s)
        ((paperConfigurationMeasurableEquiv d s).symm z)) =ᵐ[volume]
      equation579ZeroTimeInitialSeriesRealAggregate parameters initial := by
  have hseries :=
    ofReal_equation570CanonicalTruncatedCorrelationTarget_paper_ae_eq_initialSeries
      hzero hflow s hs1 hsA
  have hzeroSymm :=
    ((measurePreserving_paperConfigurationToConfiguration d s).symm)
      |>.quasiMeasurePreserving.ae_eq_comp (hzero s hs1 hsA)
  filter_upwards [hseries, hzeroSymm] with z hz hzeroz
  have hnonnegative : 0 ≤
      equation570CanonicalTruncatedCorrelationTarget data
        (paperParticleLabelSet s)
        ((paperConfigurationMeasurableEquiv d s).symm z) := by
    rw [equation570CanonicalTruncatedCorrelationTarget_paperParticleLabelSet]
    have hzeroz' :
        data.correlation s 0
            ((paperConfigurationMeasurableEquiv d s).symm z) =
          data.truncatedCorrelation s 0
            ((paperConfigurationMeasurableEquiv d s).symm z) := by
      simpa only [Function.comp_apply] using hzeroz
    rw [← hzeroz', hflow.correlation_symm_apply]
    exact ENNReal.toReal_nonneg
  have htoReal := congrArg ENNReal.toReal hz
  simpa only [ENNReal.toReal_ofReal hnonnegative,
    equation579ZeroTimeInitialSeriesRealAggregate] using htoReal

private theorem
    proposition518Equation579AggregateInitialSeriesIdentity_to_rawAggregateCumulantRepresentation
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {initial : Proposition325InitialLaw d parameters}
    {originalFlow : Proposition325OriginalFlowRealization d}
    (h315 : Proposition325Equation315 data)
    (hinitialApprox : Proposition325InitialApproximation data)
    (hinitialTotalErrorZero : Proposition325InitialTotalErrorZero data)
    (hzero : Proposition325LayerZeroTruncationMatch data)
    (hflow : data.MatchesOriginalFlow initial originalFlow)
    (hsource :
      Proposition518Equation579AggregateInitialSeriesIdentity data initial) :
    Proposition518Equation579RawAggregateCumulantRepresentation data := by
  intro s hs1 hsA
  have htarget :=
    equation570CanonicalTruncatedCorrelationTarget_paper_ae_eq_initialSeriesReal
      hzero hflow hs1 hsA
  filter_upwards [hsource s hs1 hsA, htarget] with
    z hsourcez htargetz
  calc
    equation579LayerZeroRawPenroseAggregate data
          ((paperConfigurationMeasurableEquiv d s).symm z) =
        equation579LayerZeroSelfAmbientSeriesAggregate data
          ((paperConfigurationMeasurableEquiv d s).symm z) :=
      equation579LayerZeroRawPenroseAggregate_eq_selfAmbient data _
    _ = equation579LayerZeroUnfilteredPenroseAggregate data
          ((paperConfigurationMeasurableEquiv d s).symm z) :=
      equation579LayerZeroSelfAmbientSeriesAggregate_eq_unfiltered_of_initialApproximation
        hinitialApprox _
    _ = equation579LayerZeroInclusionExclusionAggregate data
          ((paperConfigurationMeasurableEquiv d s).symm z) :=
      equation579LayerZeroUnfilteredPenroseAggregate_eq_inclusionExclusion
        data _
    _ = equation579ZeroTimeInitialSeriesRealAggregate parameters initial z :=
      hsourcez
    _ = equation570CanonicalTruncatedCorrelationTarget data
          (paperParticleLabelSet s)
          ((paperConfigurationMeasurableEquiv d s).symm z) := htargetz.symm
    _ = proposition325LayerZeroCumulantExpansion data s
          ((paperConfigurationMeasurableEquiv d s).symm z) :=
      equation570CanonicalTruncatedCorrelationTarget_zeroTargetCompatible_of_initialTotalErrorZero
        h315 hinitialTotalErrorZero s hs1 hsA _

/-- Explicit neutral clauses construct the complete raw aggregate in the
forward direction.  The truncation and flow matches remain independent. -/
theorem
    proposition518Equation579RawAggregateCumulantRepresentation_of_representationNeutralClauses
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {initial : Proposition325InitialLaw d parameters}
    {originalFlow : Proposition325OriginalFlowRealization d}
    (h315 : Proposition325Equation315 data)
    (hinitialApprox : Proposition325InitialApproximation data)
    (hinitialTotalErrorZero : Proposition325InitialTotalErrorZero data)
    (hzero : Proposition325LayerZeroTruncationMatch data)
    (hflow : data.MatchesOriginalFlow initial originalFlow)
    (hinitialDensity :
      data.initialOneParticleDensity = initial.oneParticleDensity) :
    Proposition518Equation579RawAggregateCumulantRepresentation data := by
  exact
    proposition518Equation579AggregateInitialSeriesIdentity_to_rawAggregateCumulantRepresentation
      h315 hinitialApprox hinitialTotalErrorZero hzero hflow
        (proposition518Equation579AggregateInitialSeriesIdentity_of_initialApproximation
          hinitialApprox hinitialDensity)

/-- The neutral ConsumerView supplies exactly equations (3.15), the
initial-value clause of (3.16), and the zero-layer clause of (3.18).  The
independent truncation, flow, and initial-law matches remain explicit. -/
theorem
    proposition518Equation579RawAggregateCumulantRepresentation_of_representationNeutralConsumerView
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {initial : Proposition325InitialLaw d parameters}
    {originalFlow : Proposition325OriginalFlowRealization d}
    (view : Proposition325RepresentationNeutralConsumerView data)
    (hzero : Proposition325LayerZeroTruncationMatch data)
    (hflow : data.MatchesOriginalFlow initial originalFlow)
    (hinitial : data.MatchesInitialLaw initial) :
    Proposition518Equation579RawAggregateCumulantRepresentation data :=
  proposition518Equation579RawAggregateCumulantRepresentation_of_representationNeutralClauses
    view.equation315 view.initialApproximation view.initialTotalErrorZero
      hzero hflow hinitial.1

end

end Boltzmann.Main
