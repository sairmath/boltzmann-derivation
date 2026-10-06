module

public import Boltzmann.Main.Proposition518Equation570CanonicalFiniteCorrelationTarget

/-!
# Canonical finite-carrier truncated-correlation target for equation (5.70)

## Source map and construction

Equation (3.15) on printed page 34 expands the truncated correlation in
cumulants.  At layer zero, the zero-error clause of equation (3.18) identifies
that truncated correlation with the complete cumulant aggregate on each
literal paper carrier `[s]` satisfying `1 <= s <= parameters.A 0`.  Equation
(5.70) on printed page 54 instead uses a zero-time correlation as the target
of its triangular finite-subset expansion.  Equation (1.11) on printed page 5
and the initial factorial series in equations (5.74)--(5.75) on printed page
55 provide the existing zero-time source representation.

This module chooses the supplied real zero-time truncated correlation as a
canonical target on every finite natural-number carrier.  It does so by
changing only the `correlation` field of a private dependency package and
reusing the deterministic increasing-enumeration construction from
`Proposition518Equation570CanonicalFiniteCorrelationTarget`.  The resulting
definition is total for every finite carrier `Q`; it has no cardinality
premise.  The paper-facing compatibility theorem is deliberately narrower:
it concerns the same complete canonical carrier `paperParticleLabelSet s`
and only the range `1 <= s <= parameters.A 0` occurring at layer zero.

On that literal carrier the target is pointwise the supplied truncated
correlation.  Equations (3.15) and (3.18) then give the exact full-aggregate
compatibility required by the cumulant dependency override, and hence an
overridden package satisfying equation (3.15).  Under the separately
supplied layer-zero correlation/truncation match and original-flow match, the
same literal-carrier target has the existing initial factorial-series
representation.  That bridge remains almost everywhere; it does not choose
a pointwise representative.

## Scope and nonclaims

The full-carrier aggregate equality is not reversed into equality of any
individual cumulant.  The range `1 <= s` supplies no empty-carrier
normalization, and this module proves neither `target ∅ = 1` nor the empty
cumulant convention.  Increasing enumeration makes the total target
deterministic, but no permutation equivariance, arbitrary-carrier relabeling,
or identification between different carriers of the same cardinality is
proved.

No declaration constructs a raw Penrose family, proves its bounded
equation-(5.70) expansion, or supplies an ambient-to-local lift or locality
theorem.  No unconditional full equation (5.79), printed equation (5.81),
complete equation (5.82), Proposition 5.18, estimate, rate, zero-time bound,
or Theorem 1 follows.
-/

@[expose] public section

namespace Boltzmann.Main

open Boltzmann.Molecule Boltzmann.Statistical MeasureTheory
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option warningAsError true

private noncomputable def
    proposition325DependenciesWithTruncatedCorrelationAsCorrelation
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters) :
    Proposition325Dependencies d parameters :=
  { data with correlation := data.truncatedCorrelation }

/-- Pull the real zero-time truncated correlation back to every finite
natural-number carrier by deterministic increasing enumeration.  The
definition is total; the paper cardinality cap enters only later consumers. -/
noncomputable def equation570CanonicalTruncatedCorrelationTarget
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters) :
    Equation570CumulantFamily d :=
  equation570CanonicalCorrelationTarget
    (proposition325DependenciesWithTruncatedCorrelationAsCorrelation data)

/-- On the same literal paper carrier, the canonical target is exactly the
zero-time truncated correlation, pointwise and without a cardinality
premise. -/
theorem equation570CanonicalTruncatedCorrelationTarget_paperParticleLabelSet
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (s : ℕ) (z : PaperConfiguration d s) :
    equation570CanonicalTruncatedCorrelationTarget data
        (paperParticleLabelSet s) z =
      data.truncatedCorrelation s 0 z := by
  simpa [equation570CanonicalTruncatedCorrelationTarget,
    proposition325DependenciesWithTruncatedCorrelationAsCorrelation] using
    equation570CanonicalCorrelationTarget_paperParticleLabelSet
      (proposition325DependenciesWithTruncatedCorrelationAsCorrelation data)
        s z

/-- Equations (3.15) and (3.18) give exactly the complete canonical-carrier
compatibility required by the cumulant dependency override in the paper
range `1 <= s <= A 0`. -/
theorem equation570CanonicalTruncatedCorrelationTarget_zeroTargetCompatible
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h315 : Proposition325Equation315 data)
    (h318 : Proposition325Equation318 data classes integrals) :
    ∀ (s : ℕ), 1 ≤ s → s ≤ parameters.A 0 →
      ∀ z : PaperConfiguration d s,
        equation570CanonicalTruncatedCorrelationTarget data
            (paperParticleLabelSet s) z =
          proposition325LayerZeroCumulantExpansion data s z := by
  intro s hs1 hsA z
  rw [equation570CanonicalTruncatedCorrelationTarget_paperParticleLabelSet]
  exact truncatedCorrelation_zero_eq_proposition325LayerZeroCumulantExpansion
    h315 h318 hs1 hsA z

/-- Replacing the zero-time cumulants by the triangular family of the
canonical truncated-correlation target preserves equation (3.15), under the
original equations (3.15) and (3.18). -/
theorem
    proposition325DependenciesWithEquation570CanonicalTruncatedCorrelationTarget_equation315
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h315 : Proposition325Equation315 data)
    (h318 : Proposition325Equation318 data classes integrals) :
    Proposition325Equation315
      (proposition325DependenciesWithEquation570Cumulant data
        (equation570CanonicalTruncatedCorrelationTarget data)) :=
  (proposition325DependenciesWithEquation570Cumulant_equation315_iff_zeroTargetCompatible
    data (equation570CanonicalTruncatedCorrelationTarget data) h315).2
      (equation570CanonicalTruncatedCorrelationTarget_zeroTargetCompatible
        h315 h318)

/-- Under the explicit layer-zero match and original-flow realization, the
same literal-carrier target has the exact existing zero-time initial-series
representation, with its original almost-everywhere strength. -/
theorem
    ofReal_equation570CanonicalTruncatedCorrelationTarget_paper_ae_eq_initialSeries
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {initial : Proposition325InitialLaw d parameters}
    {originalFlow : Proposition325OriginalFlowRealization d}
    (hzero : Proposition325LayerZeroTruncationMatch data)
    (hflow : data.MatchesOriginalFlow initial originalFlow)
    (s : ℕ) (hs1 : 1 ≤ s) (hsA : s ≤ parameters.A 0) :
    (fun z : Boltzmann.Configuration d s =>
      ENNReal.ofReal
        (equation570CanonicalTruncatedCorrelationTarget data
          (paperParticleLabelSet s)
          ((paperConfigurationMeasurableEquiv d s).symm z))) =ᵐ[volume]
      fun z : Boltzmann.Configuration d s =>
        correlationRescaling d parameters.epsilon s *
          ∑' n : ℕ, inverseFactorial n *
            ∫⁻ zTail : Boltzmann.Configuration d n,
              initialSectorDensity parameters.epsilon
                initial.oneParticleDensity
                (appendConfiguration z zTail) ∂volume := by
  have hseries :=
    rescaledCorrelation_originalGrandCanonicalEvolution_zero_ae_eq_initialSeries
      originalFlow.regularity originalFlow.dimension_at_least_two
      parameters.epsilon_positive initial.oneParticleDensity s
  have hzeroSymm :=
    ((measurePreserving_paperConfigurationToConfiguration d s).symm)
      |>.quasiMeasurePreserving.ae_eq_comp (hzero s hs1 hsA)
  filter_upwards [hseries, hzeroSymm] with z hz hzeroz
  have hzeroz' :
      data.correlation s 0
          ((paperConfigurationMeasurableEquiv d s).symm z) =
        data.truncatedCorrelation s 0
          ((paperConfigurationMeasurableEquiv d s).symm z) := by
    simpa only [Function.comp_apply] using hzeroz
  rw [equation570CanonicalTruncatedCorrelationTarget_paperParticleLabelSet,
    ← hzeroz', hflow.correlation_symm_apply,
    ENNReal.ofReal_toReal (hflow.rescaledCorrelation_ne_top s 0 z), hz]

end

end Boltzmann.Main
