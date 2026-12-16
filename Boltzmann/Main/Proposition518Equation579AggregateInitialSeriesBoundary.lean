module

public import Boltzmann.Main.Proposition518Equation570CanonicalFiniteTruncatedCorrelationTarget
public import Boltzmann.Main.Proposition518Equation579LayerZeroAggregateFiniteAlgebra

/-!
# Aggregate initial-series boundary for equation (5.79)

## Source map

Equation (3.15) on printed page 34 is the complete finite subset expansion
of the correlation in cumulants.  Equation (3.16) identifies `f^A(0)` with
the normalized initial one-particle density, while the zero-layer clause of
equation (3.18) identifies the truncated correlation with the complete
layer-zero cumulant aggregate.  Equation (5.70) on printed page 54 asks for
a finite-subset cumulant family with the zero-time correlation as target.

On printed page 55, equations (5.74)--(5.75) write that target as the initial
factorial series.  Equations (5.76)--(5.79) then apply retained-subset
inclusion-exclusion, the Penrose expansion, and regrouping by `H0`.  The
preceding finite-algebra module proves the exact regrouping through the
remaining `H1` inclusion-exclusion aggregate, including every `H0`, every
`H1`, every certified output, and the empty `H0` term.  This module isolates
the one source equality still needed to connect that exact aggregate to the
initial factorial series.

The source predicate is deliberately aggregate-only.  On every literal
paper carrier `[s]` with `1 <= s <= parameters.A 0`, it asks almost
everywhere for equality of the complete `H1` inclusion-exclusion expression
with the real form of the initial series.  The representation predicate asks
for the complete raw Penrose aggregate to equal the layer-zero cumulant
aggregate on the same carriers.  Under equations (3.15), (3.16), and (3.18),
the layer-zero truncation match, and the original-flow match, these two
predicates are equivalent.

The almost-everywhere strength is essential.  The exact Boolean Penrose
multiplier uses the strict complement of a non-strict close event, whereas
the printed factors and `initialSectorDensity` use the closed nonoverlap
convention.  Contact sets are null, not pointwise empty.  The original-flow
finiteness also makes the displayed `ENNReal.toReal` faithful only on the
almost-everywhere bridge used below.

## Scope and nonclaims

The aggregate initial-series identity is a named missing premise, not a
consequence proved here.  Equations (3.15), (3.16), and (3.18) do not by
themselves reconstruct equation (5.76), commute its finite `H1` sum through
the tail integrals and particle-number series, or identify the dependency
package's initial density with the separately supplied initial law.  A
source proof must supply those steps and the contact-boundary transport.

No equality of an individual `H0` term is assumed, inferred, or concluded;
in particular, no aggregate equality is reversed termwise.  This module
proves no `RepresentationAt`, factor-through, locality, cross-sector
coherence, permutation equivariance, raw Penrose lift, or empty-cumulant
normalization.  The restriction `1 <= s` supplies no empty-carrier result.
It also proves neither the unconditional full equation (5.79), equations
(5.81) or (5.82), Proposition 5.18, a zero-time bound or rate, nor Theorem 1.
-/

@[expose] public section

namespace Boltzmann.Main

open Boltzmann.Estimates Boltzmann.Molecule Boltzmann.Statistical
  MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

set_option autoImplicit false
set_option warningAsError true

/-- The real form of the literal zero-time initial factorial series in
equations (5.74)--(5.75). -/
noncomputable def equation579ZeroTimeInitialSeriesRealAggregate
    {d s : ℕ} (parameters : Proposition325Parameters)
    (initial : Proposition325InitialLaw d parameters)
    (z : Boltzmann.Configuration d s) : ℝ :=
  (correlationRescaling d parameters.epsilon s *
    ∑' n : ℕ, inverseFactorial n *
      ∫⁻ zTail : Boltzmann.Configuration d n,
        initialSectorDensity parameters.epsilon
          initial.oneParticleDensity
          (appendConfiguration z zTail) ∂volume).toReal

/-- The missing aggregate source identity after all currently available
finite regrouping.  It quantifies over no individual `H0` representation. -/
def Proposition518Equation579AggregateInitialSeriesIdentity
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (initial : Proposition325InitialLaw d parameters) : Prop :=
  ∀ (s : ℕ), 1 ≤ s → s ≤ parameters.A 0 →
    (fun z : Boltzmann.Configuration d s ↦
      equation579LayerZeroInclusionExclusionAggregate data
        ((paperConfigurationMeasurableEquiv d s).symm z)) =ᵐ[volume]
      equation579ZeroTimeInitialSeriesRealAggregate parameters initial

/-- The desired aggregate-only raw representation on the capped canonical
paper carriers.  The predicate contains no summand-level assertion. -/
def Proposition518Equation579RawAggregateCumulantRepresentation
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters) : Prop :=
  ∀ (s : ℕ), 1 ≤ s → s ≤ parameters.A 0 →
    (fun z : Boltzmann.Configuration d s ↦
      equation579LayerZeroRawPenroseAggregate data
        ((paperConfigurationMeasurableEquiv d s).symm z)) =ᵐ[volume]
      fun z : Boltzmann.Configuration d s ↦
        proposition325LayerZeroCumulantExpansion data s
          ((paperConfigurationMeasurableEquiv d s).symm z)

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

/-- Under the explicit equation and flow premises, the one missing
aggregate initial-series source identity is exactly equivalent to the desired
aggregate raw Penrose representation.  Neither direction extracts any
individual subset term. -/
theorem
    proposition518Equation579AggregateInitialSeriesIdentity_iff_rawAggregateCumulantRepresentation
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
    (hflow : data.MatchesOriginalFlow initial originalFlow) :
    Proposition518Equation579AggregateInitialSeriesIdentity data initial ↔
      Proposition518Equation579RawAggregateCumulantRepresentation data := by
  constructor
  · intro hsource s hs1 hsA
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
        equation579LayerZeroSelfAmbientSeriesAggregate_eq_unfiltered h316 _
      _ = equation579LayerZeroInclusionExclusionAggregate data
            ((paperConfigurationMeasurableEquiv d s).symm z) :=
        equation579LayerZeroUnfilteredPenroseAggregate_eq_inclusionExclusion
          data _
      _ = equation579ZeroTimeInitialSeriesRealAggregate
            parameters initial z := hsourcez
      _ = equation570CanonicalTruncatedCorrelationTarget data
            (paperParticleLabelSet s)
            ((paperConfigurationMeasurableEquiv d s).symm z) := htargetz.symm
      _ = proposition325LayerZeroCumulantExpansion data s
            ((paperConfigurationMeasurableEquiv d s).symm z) :=
        equation570CanonicalTruncatedCorrelationTarget_zeroTargetCompatible
          h315 h318 s hs1 hsA _
  · intro hrepresentation s hs1 hsA
    have htarget :=
      equation570CanonicalTruncatedCorrelationTarget_paper_ae_eq_initialSeriesReal
        hzero hflow hs1 hsA
    filter_upwards [hrepresentation s hs1 hsA, htarget] with
      z hrepresentationz htargetz
    calc
      equation579LayerZeroInclusionExclusionAggregate data
          ((paperConfigurationMeasurableEquiv d s).symm z) =
          equation579LayerZeroUnfilteredPenroseAggregate data
            ((paperConfigurationMeasurableEquiv d s).symm z) :=
        (equation579LayerZeroUnfilteredPenroseAggregate_eq_inclusionExclusion
          data _).symm
      _ = equation579LayerZeroSelfAmbientSeriesAggregate data
            ((paperConfigurationMeasurableEquiv d s).symm z) :=
        (equation579LayerZeroSelfAmbientSeriesAggregate_eq_unfiltered
          h316 _).symm
      _ = equation579LayerZeroRawPenroseAggregate data
            ((paperConfigurationMeasurableEquiv d s).symm z) :=
        (equation579LayerZeroRawPenroseAggregate_eq_selfAmbient data _).symm
      _ = proposition325LayerZeroCumulantExpansion data s
            ((paperConfigurationMeasurableEquiv d s).symm z) :=
        hrepresentationz
      _ = equation570CanonicalTruncatedCorrelationTarget data
            (paperParticleLabelSet s)
            ((paperConfigurationMeasurableEquiv d s).symm z) :=
        (equation570CanonicalTruncatedCorrelationTarget_zeroTargetCompatible
          h315 h318 s hs1 hsA _).symm
      _ = equation579ZeroTimeInitialSeriesRealAggregate
            parameters initial z := htargetz

end

end Boltzmann.Main
