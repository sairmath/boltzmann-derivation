module

public import Boltzmann.Estimates.Proposition518Equation581CandidateSeriesAssembly
public import Boltzmann.Estimates.Proposition518Equation582FixedCardinalityActivityTailThreshold
public import Boltzmann.Main.Proposition518Equation581CorrectedCandidate

/-!
# Corrected nonempty candidate-series threshold for equation (5.82)

The equation-(5.80) candidate on printed page 55 is the finite subset sum
isolated by the conservative support and integration boundaries in this
library.  On printed page 56, the corrected auxiliary route around (5.81)
bounds each cardinality slice by a power of the corrected local factor and a
residual nonoverlap-sector integral.  The Estimates-layer series assembly
then reindexes the grand-canonical weighted sum into the literal expanded
outer-cardinality series used by the first equality in (5.82).  This module
composes those two steps with the nonempty factorial-tail threshold.

For every outer particle number `n`, the corrected local theorem supplies one
complete aggregate cardinality bound `hC`.  The series assembly multiplies
that aggregate inequality by nonnegative weights and sums it; it never
reverses an aggregate estimate into termwise estimates.

The dependency order is explicit.  The fixed values `d`, `L`, `beta`, and
`B0`, and their side conditions, precede one positive `epsilon0`.  A later
compatible parameter record supplies the same positive `parameters.epsilon`
to the threshold comparison, candidate, corrected local factor, activity,
partition function, and final power.  The retained label subset, its
`A 0` cap and nonemptiness, the paper configuration, the abstract gradient
predicate, `LatticeBallsCover d`, the normalized one-particle density, and
the concrete initial-data premise all follow the threshold.  The threshold
is uniform over all of those later objects.

The outer `n = 0` sector remains in the grand-canonical series.  By contrast,
the nonempty retained-set hypothesis forces the cutoff index
`k = H1.card` to be positive, so this endpoint does not treat the separate
`H1 = empty` / `k = 0` remainder in (5.82).  The lattice cover is also an
explicit condition.  For the current Euclidean integer-lattice
representation it is available exactly through dimension four, so the
result is not an unconditional all-dimensional theorem.  Although the
full concrete initial-data conjunction is retained, the local-mass argument
consumes only its `Bol`-norm conjunct; it does not use the abstract gradient
conjunct.

This theorem concerns only the corrected integrated candidate.  It does not
assert that the candidate is the full integrand in (5.79) or `f_A(0)`, and it
does not repair the inequality printed in (5.81).  It constructs none of the
parameter record, cover, retained subset, configuration, density, or
initial-data premises.  It proves no missing cross-factor, Penrose, forest,
cumulant, sign, or pointwise-to-integral identity, and hence proves neither
Proposition 5.18 nor the zero-time correlation bound.  It does not select the
paper hierarchy, remove the dimension restriction, or establish the full
Theorem 1 conclusion.
-/

@[expose] public section

namespace Boltzmann.Main

open Boltzmann.Estimates Boltzmann.Kinetic Boltzmann.Molecule
  Boltzmann.Statistical MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false

/-- For fixed scalar data, one positive threshold bounds the grand-canonical
weighted nonempty equation-(5.80) candidate series by its corrected
equation-(5.82) power. -/
theorem exists_pos_grandCanonicalWeightedEquation580PaperCandidateSeries_le_rpow_of_nonempty_fixedScales
    (d L : ℕ) (beta B0 : ℝ)
    (hd : 2 ≤ d) (hbeta : 0 < beta) (hB0 : 0 ≤ B0) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters),
        parameters.DimensionCompatible d → parameters.L = L →
        parameters.epsilon ≤ epsilon0 →
        ∀ {s : ℕ} (H1 : PaperLabelSubset s),
          H1.1.card ≤ parameters.A 0 → 1 ≤ H1.1.card →
          ∀ (z : PaperConfiguration d s)
            (gradientBound : ℝ → ℝ → NonnegativePhaseDensity d → Prop)
            (_hcov : LatticeBallsCover d)
            (f0 : OneParticleProbabilityDensity d),
            (concreteMainStatementModel gradientBound)
                |>.initialDataAssumptions beta B0 (fun w ↦ f0 w) →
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
    exists_pos_equation580PaperCandidateIntegral_le_correctedLocalFactorCardinalitySum_fixedScales
      d L beta B0 hd hbeta hB0
  have hd1 : 1 ≤ d := by omega
  obtain ⟨epsilonTail, hepsilonTail, htail⟩ :=
    exists_pos_equation582FixedCardinalityActivityTail_le_of_nonempty d hd1
  refine ⟨min epsilonLocal epsilonTail, lt_min hepsilonLocal hepsilonTail, ?_⟩
  intro parameters hdimension hL hepsilon s H1 hH1 hH1nonempty z
    gradientBound hcov f0 hinitial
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
      (n := n) H1 hH1 z gradientBound hcov f0 hinitial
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
