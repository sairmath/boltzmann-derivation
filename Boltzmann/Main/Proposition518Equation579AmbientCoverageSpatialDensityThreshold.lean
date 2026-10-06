module

public import Boltzmann.Estimates.Proposition518Equation579AmbientCoverage
public import Boltzmann.Main.Proposition518Equation582CorrectedCandidateSpatialDensityAllSubsets

/-!
# All-dimensional spatial-density threshold for ambient equation-(5.79) coverage

The ambient boundary keeps the two external zero-one factors displayed around
equation (5.79) on printed page 55 and the original retained-to-tail coverage
product inside every grand-canonical sector.  The cross factor continues to
depend on the full ambient configuration `z_s`; it is not silently restricted
to a later `H0 = H1 union p(L2)` carrier.  This module composes that exact
ambient boundary with the all-subsets spatial-density threshold for the
integrated equation-(5.80) candidate.

The dependency order is explicit.  Fixed `d`, `L`, and finite primitive
spatial-density constant `rho`, together with `2 <= d` and `rho != top`,
determine one positive `epsilon0`.  Only afterwards are the compatible
parameter record and its same epsilon, the retained subset and its `A 0` cap,
the full ambient configuration, normalized density, and concrete
`AESpatialDensityBound` supplied.  No lattice cover, `B0` estimate, gradient
premise, or initial-data package is used.

The retained subset may be empty.  That branch is inherited from the exact
empty-candidate normalization in the all-subsets endpoint, so no false
`k = 0` factorial-tail estimate is invoked, and the outer grand-canonical
`n = 0` sector remains present in the inherited normalization.  The external
factors are not dropped from the left-hand expression: only their proved
ambient inequality to the complete equation-(5.80) candidate is composed
with the threshold.

This is still an ambient candidate estimate.  It validates neither printed
equation (5.81) nor the full printed equation (5.82), and it does not repair
the contact convention.  It does not identify the expression with the
complete signed formula in equation (5.79), construct `H`, `H0`, `H1`, `L1`,
or `L2`, or prove a cumulant, sign, cancellation, Penrose, forest,
tensor-representation, or pointwise-to-correlation bridge.  It therefore
proves neither Proposition 5.18 nor the zero-time correlation estimate or
Theorem 1.
-/

@[expose] public section

namespace Boltzmann.Main

open Boltzmann.Estimates Boltzmann.Kinetic Boltzmann.Molecule
  Boltzmann.Statistical MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false

/-- For fixed scales and a finite primitive spatial-density constant, one
positive threshold bounds the ambient external-and-coverage series for every
retained subset below the `A 0` cap. -/
theorem exists_pos_grandCanonicalWeightedEquation579PaperExternalCoverageSeries_le_rpow_of_aeSpatialDensityBound_fixedScales
    (d L : ℕ) (rho : ℝ≥0∞)
    (hd : 2 ≤ d) (hrho_top : rho ≠ ⊤) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters),
        parameters.DimensionCompatible d → parameters.L = L →
        parameters.epsilon ≤ epsilon0 →
        ∀ {s : ℕ} (H1 : PaperLabelSubset s),
          H1.1.card ≤ parameters.A 0 →
          ∀ (z : PaperConfiguration d s)
            (f0 : OneParticleProbabilityDensity d),
            AESpatialDensityBound (fun w ↦ f0 w) rho →
            grandCanonicalWeightedEquation579PaperExternalCoverageSeries
                H1 z parameters.epsilon f0 ≤
              ENNReal.ofReal
                (parameters.epsilon ^
                  (initialLinkUpsilon d * (H1.1.card : ℝ))) := by
  obtain ⟨epsilon0, hepsilon0, hcandidate⟩ :=
    exists_pos_grandCanonicalWeightedEquation580PaperCandidateSeries_le_rpow_of_aeSpatialDensityBound_fixedScales
      d L rho hd hrho_top
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro parameters hdimension hL hepsilon s H1 hH1 z f0 hrho
  exact
    (grandCanonicalWeightedEquation579PaperExternalCoverageSeries_le_equation580PaperCandidateSeries
      (by omega) H1 z parameters.epsilon_positive f0).trans
      (hcandidate parameters hdimension hL hepsilon H1 hH1 z f0 hrho)

end

end Boltzmann.Main
