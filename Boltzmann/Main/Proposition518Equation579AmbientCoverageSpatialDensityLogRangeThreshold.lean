module

public import Boltzmann.Estimates.Proposition518InitialCapRange
public import Boltzmann.Main.Proposition518Equation579AmbientCoverageSpatialDensityThreshold

/-!
# Logarithmic-range spatial-density threshold for ambient equation-(5.79) coverage

Definition 1.6(3), equation (1.32) on printed page 14, fixes the terminal
particle cap by the real range `A_L = |log epsilon|`.  Proposition 5.18 on
printed page 54 uses the initial cap `A_0`.  The exact natural-carrier bridge
in `Proposition518InitialCapRange` shows that every literal subset of `[s]`
lies below `A_0` whenever `(s : Real) <= |log epsilon|` in positive compatible
dimension.

The all-dimensional ambient equation-(5.79) spatial-density threshold still
exposes `H1.card <= A 0`.  This module supplies the direct source-range
consumer: it replaces that premise by the upper logarithmic range for `s`,
derives the cap with the same parameter epsilon, and invokes the frozen
ambient theorem.  The bridge uses the exact terminal natural-cap
specification; it adds no floor or rounding convention.  Its positive epsilon
threshold is unchanged, and the existing cover/`B0` log-range boundary and
all downstream signatures remain unchanged.

The dependency order is preserved.  Fixed `d`, `L`, and finite primitive
spatial-density constant `rho`, together with `2 <= d` and `rho != top`,
determine one positive `epsilon0`.  Only afterwards are the compatible
parameter record, exact `L`, its same epsilon comparison, the upper
logarithmic particle range, retained subset, ambient configuration,
normalized density, and concrete `AESpatialDensityBound` supplied.  No lower
bound on `s`, lattice cover, `B0` estimate, gradient premise, or initial-data
package is needed.

The retained subset may be empty.  That branch and the outer
grand-canonical `n = 0` sector are inherited from the exact all-subsets
spatial-density endpoint, so no false `k = 0` factorial-tail estimate is
invoked.

This remains a conditional ambient candidate boundary.  It validates neither
printed equation (5.81) nor the full printed equation (5.82), and it does not
repair the contact convention.  It does not construct the parameter record,
particle number, logarithmic range, retained subset, density, or
spatial-density premise.  The external cross factor still depends on the full
ambient `z_s`; no `H0`, Penrose map, forest, sign, initial cumulant, or full
equation-(5.79) identity is produced.  Proposition 5.18, a zero-time
correlation estimate, and Theorem 1 remain outside this module.
-/

@[expose] public section

namespace Boltzmann.Main

open Boltzmann.Estimates Boltzmann.Kinetic Boltzmann.Molecule
  Boltzmann.Statistical MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false

/-- The upper source logarithmic range supplies the retained-set cap required
by the all-dimensional ambient spatial-density threshold. -/
theorem exists_pos_grandCanonicalWeightedEquation579PaperExternalCoverageSeries_le_rpow_of_aeSpatialDensityBound_of_cast_le_log_fixedScales
    (d L : ℕ) (rho : ℝ≥0∞)
    (hd : 2 ≤ d) (hrho_top : rho ≠ ⊤) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters),
        parameters.DimensionCompatible d → parameters.L = L →
        parameters.epsilon ≤ epsilon0 →
        ∀ {s : ℕ}, (s : ℝ) ≤ |Real.log parameters.epsilon| →
          ∀ (H1 : PaperLabelSubset s)
            (z : PaperConfiguration d s)
            (f0 : OneParticleProbabilityDensity d),
            AESpatialDensityBound (fun w ↦ f0 w) rho →
            grandCanonicalWeightedEquation579PaperExternalCoverageSeries
                H1 z parameters.epsilon f0 ≤
              ENNReal.ofReal
                (parameters.epsilon ^
                  (initialLinkUpsilon d * (H1.1.card : ℝ))) := by
  obtain ⟨epsilon0, hepsilon0, hambient⟩ :=
    exists_pos_grandCanonicalWeightedEquation579PaperExternalCoverageSeries_le_rpow_of_aeSpatialDensityBound_fixedScales
      d L rho hd hrho_top
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro parameters hdimension hL hepsilon s hslog H1 z f0 hrho
  exact hambient parameters hdimension hL hepsilon H1
    (paperLabelSubset_card_le_A_zero_of_cast_le_log parameters hdimension
      (by omega) H1 hslog)
    z f0 hrho

end

end Boltzmann.Main
