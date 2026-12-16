module

public import Boltzmann.Estimates.Proposition518Equation579H0SelectedForestMixedPowerRate
public import Boltzmann.Main.Proposition518Equation579H0SelectedForestPreAbsorptionThreshold

/-!
# Fixed-scale selected-forest epsilon rate before final equation (5.82)

## Source map and scope

The fixed-scale threshold for the retained branch integrals supplies the
actual finite sum of `lintegral` values bounded by the exact mixed-power sum.
The selected-forest mixed-power theorem then compresses that same sum to a
target epsilon power.  This module takes the minimum of those two positive
thresholds while preserving the same `parameters.epsilon` in both steps.

Equations (5.77)--(5.80), printed on page 55, motivate the retained label and
selected-forest powers.  The conclusion is a corrected selected-forest rate
step toward equations (5.81)--(5.82), printed on page 56.

The mixed-power rate leg inherits the page-62 Step-5 logarithmic-power
estimate and final finite-sum absorber.  Those scalar results provide the
analytic rate provenance without changing the retained carriers or filter.

The dimension `d`, scale `L`, finite density factor `rho`, dimension premise,
finiteness premise, target power, and both strict target inequalities are all
fixed before the existential threshold.  Parameters, dependencies, the
logarithmic particle range, the literal nonempty `H0`, and the supplied
almost-everywhere spatial-density bound occur after it.

## Nonclaims

The aggregate is still a finite sum of individual `lintegral` values; this
module proves no sum--integral interchange.  It does not construct the
supplied spatial-density bound, sum over outer `H0`, or prove a cumulant
representation.  The target is not asserted to be positive, so the conclusion
is called an epsilon-power rate rather than a decay estimate.  The theorem
does not prove printed equation (5.81), complete equation (5.82), Proposition
5.18, or Theorem 1.
-/

@[expose] public section

namespace Boltzmann.Main

open Boltzmann.Combinatorics Boltzmann.Estimates Boltzmann.Molecule
  Boltzmann.Statistical MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false
set_option warningAsError true

/-- The minimum of the fixed-scale integration threshold and the mixed-power
absorption threshold bounds the actual retained integral sum by the requested
epsilon power. -/
theorem
    exists_pos_equation579H0SelectedPreAbsorptionIntegralSum_le_epsilonPower_fixedScales
    (d L : ℕ) (rho : ℝ≥0∞)
    (hd : 2 ≤ d) (hrho_top : rho ≠ ⊤)
    (targetRate : ℝ)
    (htargetUpsilon : targetRate < initialLinkUpsilon d)
    (htargetDimension : targetRate < (d : ℝ)) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters),
        parameters.DimensionCompatible d → parameters.L = L →
        parameters.epsilon ≤ epsilon0 →
        ∀ (data : Proposition325Dependencies d parameters) {s : ℕ},
          (s : ℝ) ≤ |Real.log parameters.epsilon| →
          ∀ H0 : PaperLabelSubset s, H0.1.Nonempty →
            AESpatialDensityBound
                (fun w ↦ data.initialOneParticleDensity w) rho →
              equation579H0SelectedPreAbsorptionIntegralSum data H0 ≤
                ENNReal.ofReal (parameters.epsilon ^ targetRate) := by
  obtain ⟨epsilonIntegral, hepsilonIntegral, hintegral⟩ :=
    exists_pos_equation579H0SelectedPreAbsorptionIntegralSum_le_mixedPowerSum_fixedScales
      d L rho hd hrho_top
  obtain ⟨epsilonRate, hepsilonRate, hrate⟩ :=
    exists_pos_equation579H0SelectedPreAbsorptionMixedPowerSum_le_epsilonPower
      d rho (by omega) hrho_top targetRate htargetUpsilon htargetDimension
  refine ⟨min epsilonIntegral epsilonRate,
    lt_min hepsilonIntegral hepsilonRate, ?_⟩
  intro parameters hdimension hL hepsilon data s hs H0 hH0 hrho
  have hepsilonIntegralLe : parameters.epsilon ≤ epsilonIntegral :=
    hepsilon.trans (min_le_left _ _)
  have hepsilonRateLe : parameters.epsilon ≤ epsilonRate :=
    hepsilon.trans (min_le_right _ _)
  calc
    equation579H0SelectedPreAbsorptionIntegralSum data H0 ≤
        equation579H0SelectedPreAbsorptionMixedPowerSum data H0 rho :=
      hintegral parameters hdimension hL hepsilonIntegralLe data hs H0 hrho
    _ ≤ ENNReal.ofReal (parameters.epsilon ^ targetRate) :=
      hrate parameters hepsilonRateLe data hs H0 hH0

#print axioms
  exists_pos_equation579H0SelectedPreAbsorptionIntegralSum_le_epsilonPower_fixedScales

end

end Boltzmann.Main
