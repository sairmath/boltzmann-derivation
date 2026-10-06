module

public import Boltzmann.Molecule.InitialLinkFactor
public import Mathlib.Tactic.Linarith

/-!
# Explicit finite thresholds for the toy weighted estimate

These scalar implications make the large-size and small-component-ratio
comparisons following (11.2), (11.6), (11.9) and (11.17) explicit. The finite
lower bounds, including all their loss terms, are hypotheses here and are
proved separately for the same actual outputs. The numerical thresholds are
sufficient choices, not thresholds stated verbatim in the paper.

No molecule, count, or upsilon constant is defined in this file. These
implications do not supply the structural bound of Proposition 11.24.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

/-- A displayed finite loss gives a positive half-coefficient beyond an
explicit threshold. The full finite lower bound remains a separate input. -/
theorem toy_weighted_gain_of_threshold {score coefficient loss rho : ℝ}
    (hcoefficient : 0 < coefficient)
    (hfinite : coefficient * rho - loss ≤ score)
    (hlarge : 2 * loss / coefficient ≤ rho) :
    0 < coefficient / 2 ∧ (coefficient / 2) * rho ≤ score := by
  have hscaled := (div_le_iff₀ hcoefficient).mp hlarge
  refine ⟨div_pos hcoefficient (by norm_num), ?_⟩
  nlinarith

/-- A small component ratio and the original finite offset give a positive
weighted gain. The order `rho ≤ x` is used only with a proved positive margin. -/
theorem toy_weighted_gain_of_small_component_ratio
    {score u dimension rho x delta : ℝ}
    (hu : 0 < u) (hd : 0 ≤ dimension) (hrho : 4 ≤ rho) (hrx : rho ≤ x)
    (hdelta : delta ≤ u / (20 * (dimension + u / 2)))
    (hfinite : (u / 10 - (dimension + u / 2) * delta) * x - u / 10 ≤ score) :
    0 < u / 40 ∧ (u / 40) * rho ≤ score := by
  have hdenom : 0 < 20 * (dimension + u / 2) := by positivity
  have hscaled := (le_div_iff₀ hdenom).mp hdelta
  have hmargin : u / 20 ≤ u / 10 - (dimension + u / 2) * delta := by
    nlinarith
  have hx : 0 ≤ x := by linarith
  have hgain := mul_le_mul_of_nonneg_right hmargin hx
  have hcompare := mul_le_mul_of_nonneg_left hrx (show 0 ≤ u / 20 by positivity)
  have hsize := mul_le_mul_of_nonneg_left hrho (show 0 ≤ u / 40 by positivity)
  refine ⟨by positivity, ?_⟩
  nlinarith

end Boltzmann.Molecule
