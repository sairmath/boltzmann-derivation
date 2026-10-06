module

public import Boltzmann.Estimates.Prop1217ActualHalfNoneExceptionLoss

/-!
# Actual upper crossings on the corrected original selector

Apply the original later-boundary stopping rule at the selected physical
layer itself. Both threshold factors use the SAME original rho/2, so the
one-step crossing ratio is unchanged. In the absent branch, the actual
density and selector-existence hierarchy then pay this upper crossing
count at 2/C6 times rhoThird, without a legacy positive-only selector.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- The two corrected boundary thresholds give the unchanged adjacent
crossing ratio, including a selected H0 boundary. -/
theorem q1213_half_upper_crossing_le {M : LabeledMolecule} {R : M.data.layers.Refinement}
    {gamma : ℕ} {K : LayerSelectionConstants} (upper : q1213OriginalHalfUpper M R gamma K) :
    (layerSelectionCrossingCount M.data.layers upper.layerOne : ℝ) ≤
      K.cSeven⁻¹ * (upper.rhoPrime : ℝ) := by
  have adjacent := upper.adjacent
  have later := upper.crossing_lt (some upper.layerOne) (by
    change q1213BoundaryIndex upper.boundary < upper.layerOne.val
    omega)
  change (layerSelectionCrossingCount M.data.layers upper.layerOne : ℝ) <
    K.cSeven⁻¹ ^ upper.layerOne.val * ((M.definition71Rho : ℝ) / 2) at later
  rw [← adjacent] at later
  have scaled := mul_le_mul_of_nonneg_left upper.crossing_ge
    (LayerSelectionConstants.inv_nonneg_of_one_le K.one_le_cSeven)
  calc
    _ ≤ K.cSeven⁻¹ ^ (q1213BoundaryIndex upper.boundary + 1) * ((M.definition71Rho : ℝ) / 2) := by
      exact later.le
    _ = K.cSeven⁻¹ * (K.cSeven⁻¹ ^ q1213BoundaryIndex upper.boundary * ((M.definition71Rho : ℝ) / 2)) := by
      rw [pow_succ', mul_assoc]
    _ ≤ _ := scaled

/-- The SAME hierarchy used to construct the selector pays upper
crossings by twice the original reciprocal C6 times actual rhoThird. -/
theorem q1213_half_none_upper_crossing_bound {M : LabeledMolecule} {R : M.data.layers.Refinement}
    {gamma : ℕ} {K : LayerSelectionConstants} (upper : q1213OriginalHalfUpper M R gamma K)
    (lower : q1213OriginalHalfLower upper) (absent : lower.zetaD = none) (six : 2 ≤ K.cSix)
    (L : ℕ)
    (thin : K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ L ≤ K.cSix⁻¹ ^ (gamma + 2)) :
    (layerSelectionCrossingCount M.data.layers upper.layerOne : ℝ) ≤
      2 * K.cSix⁻¹ * (lower.rhoThird : ℝ) := by
  have sixPositive : 0 < K.cSix := zero_lt_one.trans_le K.one_le_cSix
  have invSeven := LayerSelectionConstants.inv_nonneg_of_one_le K.one_le_cSeven
  have nonnegative : 0 ≤ 4 * K.cTen⁻¹ * K.cSeven ^ L := by
    have invTen := LayerSelectionConstants.inv_nonneg_of_one_le K.one_le_cTen
    have seven := zero_le_one.trans K.one_le_cSeven
    positivity
  have scale : K.cSeven⁻¹ ≤ K.cSix⁻¹ ^ (gamma + 2) := by linarith
  have power := pow_le_pow_right₀ K.one_le_cSix upper.thinIndex_le
  have product := mul_le_mul scale power (pow_nonneg sixPositive.le _) (by positivity)
  have cancel : K.cSix⁻¹ ^ (gamma + 2) * K.cSix ^ (gamma + 1) = K.cSix⁻¹ := by
    change K.cSix⁻¹ ^ ((gamma + 1) + 1) * K.cSix ^ (gamma + 1) = _
    rw [pow_succ', mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ sixPositive.ne'), mul_one]
  rw [cancel] at product
  have density := (q1213_half_upper_density upper six).2.1
  have third : lower.rhoThird = upper.rhoSecond := by rw [q1213OriginalHalfLower.rhoThird, absent]
  calc
    _ ≤ K.cSeven⁻¹ * (upper.rhoPrime : ℝ) := q1213_half_upper_crossing_le upper
    _ ≤ K.cSeven⁻¹ * (2 * K.cSix ^ upper.thinIndex * (upper.rhoSecond : ℝ)) :=
      mul_le_mul_of_nonneg_left density invSeven
    _ = 2 * (K.cSeven⁻¹ * K.cSix ^ upper.thinIndex) * (lower.rhoThird : ℝ) := by rw [third]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left product zero_le_two) (Nat.cast_nonneg _)

end Boltzmann.HardSphere
