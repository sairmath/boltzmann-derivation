module

public import Boltzmann.Estimates.Proposition518Equation579AmbientCoverage
public import Boltzmann.Main.Proposition518Equation582CorrectedCandidateAllSubsets

/-!
# Fixed-scale threshold for the ambient equation-(5.79) coverage boundary

The low-level ambient boundary keeps the two external zero-one factors
displayed around equation (5.79) on printed page 55 and the original
retained-to-tail coverage product inside every grand-canonical sector.  It
bounds that expression by the integrated equation-(5.80) candidate.  The
all-subsets corrected candidate theorem already supplies one fixed-scale
threshold for the latter expression.  This module composes the two results.

The quantifier order is unchanged.  Fixed `d`, `L`, `beta`, and `B0` and their
side conditions determine one positive `epsilon0`.  Only afterwards are the
compatible parameter record and its same epsilon, the `A 0`-capped retained
subset, full ambient configuration, gradient predicate, lattice cover,
normalized initial density, and concrete initial-data premise supplied.  The
empty retained subset is included through the exact partition-normalization
branch already built into the all-subsets candidate endpoint; no false
`k = 0` factorial-tail estimate is used.

This remains a conditional ambient candidate theorem.  The cross factor is
defined on all of `z_s`, not asserted to depend only on a later
`H0 = H1 union p(L2)` carrier.  The theorem does not identify the expression
with the full equation-(5.79) initial cumulant, construct a Penrose map or
forest, signs, `f^A(0)`, a retained tensor factor, parameters, cover, or
initial data.  The explicit lattice-cover premise remains available only
through dimension four in the current library.  No forest sum, cumulant
estimate, Proposition 5.18, zero-time correlation rate, or Theorem 1
conclusion is claimed.
-/

@[expose] public section

namespace Boltzmann.Main

open Boltzmann.Estimates Boltzmann.Kinetic Boltzmann.Molecule
  Boltzmann.Statistical MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false

/-- One fixed-scale threshold controls the ambient external-and-coverage
series for every retained subset below the `A 0` cap. -/
theorem exists_pos_grandCanonicalWeightedEquation579PaperExternalCoverageSeries_le_rpow_fixedScales
    (d L : ℕ) (beta B0 : ℝ)
    (hd : 2 ≤ d) (hbeta : 0 < beta) (hB0 : 0 ≤ B0) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters),
        parameters.DimensionCompatible d → parameters.L = L →
        parameters.epsilon ≤ epsilon0 →
        ∀ {s : ℕ} (H1 : PaperLabelSubset s),
          H1.1.card ≤ parameters.A 0 →
          ∀ (z : PaperConfiguration d s)
            (gradientBound : ℝ → ℝ → NonnegativePhaseDensity d → Prop)
            (_hcov : LatticeBallsCover d)
            (f0 : OneParticleProbabilityDensity d),
            (concreteMainStatementModel gradientBound)
                |>.initialDataAssumptions beta B0 (fun w ↦ f0 w) →
            grandCanonicalWeightedEquation579PaperExternalCoverageSeries
                H1 z parameters.epsilon f0 ≤
              ENNReal.ofReal
                (parameters.epsilon ^
                  (initialLinkUpsilon d * (H1.1.card : ℝ))) := by
  obtain ⟨epsilon0, hepsilon0, hcandidate⟩ :=
    exists_pos_grandCanonicalWeightedEquation580PaperCandidateSeries_le_rpow_fixedScales
      d L beta B0 hd hbeta hB0
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro parameters hdimension hL hepsilon s H1 hH1 z gradientBound hcov
    f0 hinitial
  exact
    (grandCanonicalWeightedEquation579PaperExternalCoverageSeries_le_equation580PaperCandidateSeries
      (by omega) H1 z parameters.epsilon_positive f0).trans
      (hcandidate parameters hdimension hL hepsilon H1 hH1 z
        gradientBound hcov f0 hinitial)

end

end Boltzmann.Main
