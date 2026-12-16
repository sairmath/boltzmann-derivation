module

public import Boltzmann.Estimates.Prop1213OriginalHalfDensity

/-!
# The actual none-branch losses follow from the original selection hierarchy

The actual upper stopping rule bounds next avoidance by 2/C6 times
rhoThird. Original Reduction 1 and the corrected full-rho density bound
recollisions by 1/C6 times rhoThird, using the very same thin hierarchy
already required to construct the original selector. Hence the actual
2 nextU + 4 R loss is at most 8/C6 times rhoThird. No loss bound is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- In the actual absent branch the original stopping rule bounds the
next avoidance count relative to the unchanged rhoThird. -/
theorem q1217_half_none_next_avoidance {M : LabeledMolecule} {R : M.data.layers.Refinement}
    {gamma : ℕ} {K : LayerSelectionConstants} (upper : q1213OriginalHalfUpper M R gamma K)
    (lower : q1213OriginalHalfLower upper) (absent : lower.zetaD = none) (six : 2 ≤ K.cSix) :
    (q1213BoundaryUShift M R upper.boundary upper.layerOne (upper.thinIndex + 1) : ℝ) ≤
      2 * K.cSix⁻¹ * (lower.rhoThird : ℝ) := by
  have positive : 0 < K.cSix := zero_lt_one.trans_le K.one_le_cSix
  have density := (q1213_half_upper_density upper six).2.1
  have cancel : K.cSix⁻¹ ^ upper.thinIndex * K.cSix ^ upper.thinIndex = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ positive.ne')]
  calc
    _ ≤ K.cSix⁻¹ ^ (upper.thinIndex + 1) * (upper.rhoPrime : ℝ) := upper.u_lt.le
    _ ≤ K.cSix⁻¹ ^ (upper.thinIndex + 1) *
        (2 * K.cSix ^ upper.thinIndex * (upper.rhoSecond : ℝ)) :=
      mul_le_mul_of_nonneg_left density (pow_nonneg (inv_nonneg.mpr positive.le) _)
    _ = 2 * K.cSix⁻¹ * (lower.rhoThird : ℝ) := by
      rw [q1213OriginalHalfLower.rhoThird, absent, pow_succ']
      calc
        _ = 2 * K.cSix⁻¹ * (K.cSix⁻¹ ^ upper.thinIndex * K.cSix ^ upper.thinIndex) *
            (upper.rhoSecond : ℝ) := by ring
        _ = _ := by rw [cancel, mul_one]

/-- Original full-rho Reduction 1 and the SAME selector-existence thin
hierarchy bound the actual recollision loss in the absent branch. -/
theorem q1217_half_none_recollision_bound {M : LabeledMolecule} {R : M.data.layers.Refinement}
    {gamma : ℕ} {K : LayerSelectionConstants} (upper : q1213OriginalHalfUpper M R gamma K)
    (lower : q1213OriginalHalfLower upper) (absent : lower.zetaD = none) (six : 2 ≤ K.cSix)
    (reduction : q1213OriginalReduction M K) (L : ℕ) (cap : M.data.layers.bounds.ellHi ≤ L)
    (thin : K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ L ≤ K.cSix⁻¹ ^ (gamma + 2)) :
    (layerSelectionTotalRecollisions M.data.layers M.wellFormed.bondOrientation : ℝ) ≤
      K.cSix⁻¹ * (lower.rhoThird : ℝ) := by
  have sixPositive : 0 < K.cSix := zero_lt_one.trans_le K.one_le_cSix
  have tenNonnegative : 0 ≤ K.cTen⁻¹ := LayerSelectionConstants.inv_nonneg_of_one_le K.one_le_cTen
  have sevenNonnegative : 0 ≤ K.cSeven := zero_le_one.trans K.one_le_cSeven
  have boundaryBound : q1213BoundaryIndex upper.boundary ≤ L := by
    have adjacent := upper.adjacent
    have high := AtomLayer.le_upper upper.layerOne
    omega
  have seven := pow_le_pow_right₀ K.one_le_cSeven boundaryBound
  have sixPower := pow_le_pow_right₀ K.one_le_cSix upper.thinIndex_le
  have compare : 4 * K.cTen⁻¹ * K.cSeven ^ q1213BoundaryIndex upper.boundary * K.cSix ^ upper.thinIndex ≤
      4 * K.cTen⁻¹ * K.cSeven ^ L * K.cSix ^ (gamma + 1) :=
    mul_le_mul (mul_le_mul_of_nonneg_left seven (mul_nonneg (by norm_num) tenNonnegative))
      sixPower (pow_nonneg sixPositive.le _) (by positivity)
  have thinReduced : 4 * K.cTen⁻¹ * K.cSeven ^ L ≤ K.cSix⁻¹ ^ (gamma + 2) := by
    have invSeven := LayerSelectionConstants.inv_nonneg_of_one_le K.one_le_cSeven
    linarith
  have scaled := mul_le_mul_of_nonneg_right thinReduced (pow_nonneg sixPositive.le (gamma + 1))
  have cancel : K.cSix⁻¹ ^ (gamma + 2) * K.cSix ^ (gamma + 1) = K.cSix⁻¹ := by
    change K.cSix⁻¹ ^ ((gamma + 1) + 1) * K.cSix ^ (gamma + 1) = _
    rw [pow_succ', mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ sixPositive.ne'), mul_one]
  rw [cancel] at scaled
  have density := q1213_half_original_density lower six
  simp only [q1213OriginalHalfLower.exponent, absent, Option.elim_none, pow_zero, mul_one] at density
  calc
    _ ≤ K.cTen⁻¹ * (M.definition71Rho : ℝ) := reduction.recollisions_le
    _ ≤ K.cTen⁻¹ * ((4 * K.cSeven ^ q1213BoundaryIndex upper.boundary * K.cSix ^ upper.thinIndex) *
        (lower.rhoThird : ℝ)) := mul_le_mul_of_nonneg_left density tenNonnegative
    _ = (4 * K.cTen⁻¹ * K.cSeven ^ q1213BoundaryIndex upper.boundary * K.cSix ^ upper.thinIndex) *
        (lower.rhoThird : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (compare.trans scaled) (Nat.cast_nonneg _)

/-- Derive the complete explicit exception loss from source data and
the original selector hierarchy, with no assumed final loss estimate. -/
theorem q1217_half_none_exception_loss {M : LabeledMolecule} {R : M.data.layers.Refinement}
    {gamma : ℕ} {K : LayerSelectionConstants} (upper : q1213OriginalHalfUpper M R gamma K)
    (lower : q1213OriginalHalfLower upper) (absent : lower.zetaD = none) (six : 2 ≤ K.cSix)
    (reduction : q1213OriginalReduction M K) (L : ℕ) (cap : M.data.layers.bounds.ellHi ≤ L)
    (thin : K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ L ≤ K.cSix⁻¹ ^ (gamma + 2)) :
    2 * (q1213BoundaryUShift M R upper.boundary upper.layerOne (upper.thinIndex + 1) : ℝ) +
      4 * (layerSelectionTotalRecollisions M.data.layers M.wellFormed.bondOrientation : ℝ) ≤
        (8 * K.cSix⁻¹) * (lower.rhoThird : ℝ) := by
  have avoidance := q1217_half_none_next_avoidance upper lower absent six
  have recollisions := q1217_half_none_recollision_bound upper lower absent six reduction L cap thin
  linarith

/-- The original sufficiently-large C6 absorbs all actual exceptions
within rhoThird/4. The full original rho is unchanged. -/
theorem q1217_half_none_exception_loss_quarter {M : LabeledMolecule} {R : M.data.layers.Refinement}
    {gamma : ℕ} {K : LayerSelectionConstants} (upper : q1213OriginalHalfUpper M R gamma K)
    (lower : q1213OriginalHalfLower upper) (absent : lower.zetaD = none) (six : 32 ≤ K.cSix)
    (reduction : q1213OriginalReduction M K) (L : ℕ) (cap : M.data.layers.bounds.ellHi ≤ L)
    (thin : K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ L ≤ K.cSix⁻¹ ^ (gamma + 2)) :
    2 * (q1213BoundaryUShift M R upper.boundary upper.layerOne (upper.thinIndex + 1) : ℝ) +
      4 * (layerSelectionTotalRecollisions M.data.layers M.wellFormed.bondOrientation : ℝ) ≤
        (lower.rhoThird : ℝ) / 4 := by
  have loss := q1217_half_none_exception_loss upper lower absent (by linarith) reduction L cap thin
  have invSix := inv_anti₀ (by norm_num : (0 : ℝ) < 32) six
  have coefficient : 8 * K.cSix⁻¹ ≤ (1 / 4 : ℝ) := by norm_num at invSix; linarith
  have scaled := mul_le_mul_of_nonneg_right coefficient (Nat.cast_nonneg lower.rhoThird)
  linarith

end Boltzmann.HardSphere
