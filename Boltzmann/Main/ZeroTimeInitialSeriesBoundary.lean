module

public import Boltzmann.Main.ZeroTimeCorrelationBoundary
public import Boltzmann.Statistical.ZeroTimeCorrelationRepresentation

/-!
# Zero-time boundary on the literal initial-sector series

Definition 1.3, equations (1.7)--(1.8), fixes the initial grand-canonical
sector densities and their normalization.  Equation (1.11) forms the rescaled
correlation by the complete factorial tail series, and equation (1.18) asks
for its `L1` distance from the tensor power of the Boltzmann datum.  The
predicate below states that zero-time estimate directly on the literal,
unsimplified initial-sector series.

The second theorem uses the exact almost-everywhere and `ENNReal` transport in
`Statistical.ZeroTimeCorrelationRepresentation` to identify this predicate
with `ZeroTimeCorrelationBound` for the generated original grand-canonical
evolution.  It changes no quantifier, cutoff, normalization, factorial,
rescaling, comparison product, or exponent.  The outer particle number starts
at `1`, while the inner tail series still includes `n = 0`.

This is a conditional representation boundary, not a proof of the estimate.
It retains the existing `absoluteDifference` convention and permits the
unsimplified series to take the value `infinity`; no summability or finiteness
hypothesis is inserted.  The equivalence requires positive epsilon, the paper
dimension premise, and the regularity data used to construct the generated
evolution, whereas the series predicate itself mentions only epsilon and the
normalized one-particle density.

The module does not prove Proposition 5.18 or its equations (5.70)--(5.82),
construct the `B0` initial cumulant estimate, resolve the forest, contact, or
carrier issues in that argument, choose a smallness threshold or its allowed
dependencies, or establish a positive-time or full Theorem 1 conclusion.  It
applies only to the generated original evolution and makes no claim about an
arbitrary external hard-sphere evolution.
-/

@[expose] public section

namespace Boltzmann.Main

open MeasureTheory Boltzmann.Kinetic Boltzmann.Statistical
open scoped ENNReal NNReal

noncomputable section

set_option autoImplicit false

/-- The literal initial-sector factorial series satisfies the zero-time paper
rate for every admissible positive particle number. -/
def InitialSeriesZeroTimeCorrelationBound
    {d : ℕ} (epsilon : ℝ) (f₀ : OneParticleProbabilityDensity d) : Prop :=
  ∀ s : ℕ, 1 ≤ s → (s : ℝ) ≤ |Real.log epsilon| →
    (∫⁻ z : Boltzmann.Configuration d s,
      absoluteDifference
        (correlationRescaling d epsilon s *
          ∑' n : ℕ, inverseFactorial n *
            ∫⁻ zTail : Boltzmann.Configuration d n,
              initialSectorDensity epsilon f₀
                (appendConfiguration z zTail) ∂volume)
        (boltzmannProductComparison epsilon s (fun w ↦ f₀ w) z) ∂volume) ≤
      ENNReal.ofReal (Real.rpow epsilon (paperTheta d))

/-- For the generated original evolution, the zero-time correlation boundary
is exactly the boundary on the literal initial-sector factorial series. -/
theorem zeroTimeCorrelationBound_iff_initialSeriesZeroTimeCorrelationBound
    {d : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (f₀ : OneParticleProbabilityDensity d)
    (regularity : Boltzmann.HardSphere.OriginalHardSphereRegularityInput)
    (hd : 2 ≤ d) :
    ZeroTimeCorrelationBound epsilon hepsilon f₀ regularity hd ↔
      InitialSeriesZeroTimeCorrelationBound epsilon f₀ := by
  constructor
  · intro hzero s hs1 hslog
    rw [← correlationErrorL1_originalGrandCanonicalEvolution_zero_eq_initialSeries
      regularity hd hepsilon f₀ s (fun w ↦ f₀ w)]
    exact hzero s hs1 hslog
  · intro hinitial s hs1 hslog
    rw [correlationErrorL1_originalGrandCanonicalEvolution_zero_eq_initialSeries
      regularity hd hepsilon f₀ s (fun w ↦ f₀ w)]
    exact hinitial s hs1 hslog

end

end Boltzmann.Main
