module

public import Boltzmann.Estimates.Proposition518Equation581CandidateSeriesAssembly
public import Boltzmann.Estimates.Proposition518Equation582FixedCardinalityActivityTailThreshold
public import Boltzmann.Main.Proposition518Equation581CorrectedCandidateSpatialDensity

/-!
# All-dimensional nonempty corrected candidate threshold for equation (5.82)

The equation-(5.80) candidate on printed page 55 is the finite subset sum
isolated by the conservative support and integration boundaries in this
library.  The corrected auxiliary route around the false estimate printed in
(5.81) bounds every candidate by a cardinality sum whose selected coordinates
each carry `epsilon^(d-1/2)`.  The Estimates-layer series assembly reindexes
the resulting grand-canonical weighted aggregate into the literal expanded
outer-cardinality series used by the first equality in (5.82).  This module
combines the all-dimensional primitive-spatial-density version of that local
bound with the nonempty factorial-tail threshold.

For every outer particle number `n`, the corrected local theorem supplies one
complete aggregate cardinality inequality `hC`.  The assembly theorem
multiplies that inequality by nonnegative weights and sums it.  No aggregate
estimate is reversed into termwise estimates.  The outer `n = 0` sector is
retained exactly.

The dependency order is explicit.  The dimension `d`, layer count `L`, and
finite spatial-density constant `rho`, together with `2 <= d` and
`rho != top`, precede a single positive threshold obtained as the minimum of
the local-mass and factorial-tail thresholds.  A later compatible parameter
record supplies the same positive `parameters.epsilon` to both comparisons,
the candidate, activity, partition function, and final power.  The retained
subset, its `A 0` cap and nonemptiness, the paper configuration, probability
density, and explicit `AESpatialDensityBound` all follow the threshold.

This endpoint is all-dimensional only conditional on that fixed finite
primitive spatial-density boundary.  It does not derive `rho` or the boundary
from a `Bol`/`B0` estimate, a concrete Main initial-data package, a gradient
hypothesis, or `LatticeBallsCover`, and it does not remove the cover blocker
from other routes.  The nonempty assumption `1 <= H1.card` is essential for
the factorial-tail endpoint; this theorem does not treat `H1 = empty` or the
separate exact empty-candidate normalization.

The conclusion concerns only the corrected integrated equation-(5.80)
candidate.  It does not identify that candidate with the complete signed
expression in (5.79), repair printed (5.81), select `H`, `H0`, `H1`, `L1`, or
`L2`, construct a Penrose or molecule forest, transport an `f^A(0)` tensor,
or prove a cross-factor, sign, cancellation, pointwise-to-integral, or
individual-cumulant identity.  It does not construct any supplied parameter,
cap proof, configuration, density, or spatial-density premise; merge this
threshold with the remaining paper thresholds; prove Proposition 5.18 or a
zero-time correlation estimate; or establish Theorem 1.
-/

@[expose] public section

namespace Boltzmann.Main

open Boltzmann.Estimates Boltzmann.Kinetic Boltzmann.Molecule
  Boltzmann.Statistical MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false

/-- For fixed scales and a finite primitive spatial-density constant, one
positive threshold bounds every later nonempty grand-canonical weighted
equation-(5.80) candidate series by the corrected equation-(5.82) power. -/
theorem exists_pos_grandCanonicalWeightedEquation580PaperCandidateSeries_le_rpow_of_nonempty_of_aeSpatialDensityBound_fixedScales
    (d L : ℕ) (rho : ℝ≥0∞)
    (hd : 2 ≤ d) (hrho_top : rho ≠ ⊤) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters),
        parameters.DimensionCompatible d → parameters.L = L →
        parameters.epsilon ≤ epsilon0 →
        ∀ {s : ℕ} (H1 : PaperLabelSubset s),
          H1.1.card ≤ parameters.A 0 → 1 ≤ H1.1.card →
          ∀ (z : PaperConfiguration d s)
            (f0 : OneParticleProbabilityDensity d),
            AESpatialDensityBound (fun w ↦ f0 w) rho →
            (grandCanonicalPartitionFunction d parameters.epsilon f0)⁻¹ *
                (∑' n : ℕ,
                  inverseFactorial n *
                    (boltzmannGradActivity d parameters.epsilon ^ n *
                      equation580PaperCandidateIntegral
                        (n := n) H1 z parameters.epsilon
                          (fun w ↦ f0 w))) ≤
              ENNReal.ofReal
                (parameters.epsilon ^
                  (initialLinkUpsilon d * (H1.1.card : ℝ))) := by
  obtain ⟨epsilonLocal, hepsilonLocal, hlocal⟩ :=
    exists_pos_equation580PaperCandidateIntegral_le_correctedLocalFactorCardinalitySum_of_aeSpatialDensityBound_fixedScales
      d L rho hd hrho_top
  have hd1 : 1 ≤ d := by omega
  obtain ⟨epsilonTail, hepsilonTail, htail⟩ :=
    exists_pos_equation582FixedCardinalityActivityTail_le_of_nonempty d hd1
  refine ⟨min epsilonLocal epsilonTail, lt_min hepsilonLocal hepsilonTail, ?_⟩
  intro parameters hdimension hL hepsilon s H1 hH1 hH1nonempty z f0 hrho
  have hepsilonLocalLe : parameters.epsilon ≤ epsilonLocal :=
    hepsilon.trans (min_le_left _ _)
  have hepsilonTailLe : parameters.epsilon ≤ epsilonTail :=
    hepsilon.trans (min_le_right _ _)
  have hC : ∀ n : ℕ,
      equation580PaperCandidateIntegral
          (n := n) H1 z parameters.epsilon (fun w ↦ f0 w) ≤
        ∑ m ∈ (Finset.range (n + 1)).filter (fun m : ℕ ↦
            3 * initialLinkUpsilon d * (H1.1.card : ℝ) ≤ (m : ℝ)),
          (n.choose m : ℝ≥0∞) *
            (ENNReal.ofReal
                (Real.rpow parameters.epsilon
                  ((d : ℝ) - (1 / 2 : ℝ))) ^ m *
              ∫⁻ y : Boltzmann.Configuration d (n - m) in
                Boltzmann.nonoverlapSet d (n - m) parameters.epsilon,
                productDensity f0 y ∂volume) := by
    intro n
    exact hlocal parameters hdimension hL hepsilonLocalLe
      (n := n) H1 hH1 z f0 hrho
  calc
    (grandCanonicalPartitionFunction d parameters.epsilon f0)⁻¹ *
          (∑' n : ℕ,
            inverseFactorial n *
              (boltzmannGradActivity d parameters.epsilon ^ n *
                equation580PaperCandidateIntegral
                  (n := n) H1 z parameters.epsilon (fun w ↦ f0 w))) ≤
        ∑' m : {m : ℕ //
            3 * initialLinkUpsilon d * (H1.1.card : ℝ) ≤ (m : ℝ)},
          (grandCanonicalPartitionFunction d parameters.epsilon f0)⁻¹ *
            (∑' N : ℕ,
              inverseFactorial (m.1 + N) *
                ((m.1 + N).choose m.1 : ℝ≥0∞) *
                (boltzmannGradActivity d parameters.epsilon ^ (m.1 + N) *
                  ENNReal.ofReal
                      (Real.rpow parameters.epsilon
                        ((d : ℝ) - (1 / 2 : ℝ))) ^ m.1 *
                  ∫⁻ y : Boltzmann.Configuration d N in
                    Boltzmann.nonoverlapSet d N parameters.epsilon,
                    productDensity f0 y ∂volume)) :=
      grandCanonicalWeightedCandidateSeries_le_equation582Expanded_of_cardinalityMajorant
        d H1.1.card parameters.epsilon f0
          (fun n ↦ equation580PaperCandidateIntegral
            (n := n) H1 z parameters.epsilon (fun w ↦ f0 w)) hC
    _ ≤ ENNReal.ofReal
          (parameters.epsilon ^
            (initialLinkUpsilon d * (H1.1.card : ℝ))) :=
      htail parameters.epsilon_positive hepsilonTailLe hH1nonempty f0

end

end Boltzmann.Main
