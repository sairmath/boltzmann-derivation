module

public import Boltzmann.Estimates.Prop1213OriginalHalfLower

/-!
# Carry the corrected density through rhoPrime, rhoSecond and rhoThird

The actual selected-line cardinal and lower exception count determine
the densities. The upper thin threshold contributes its usual factor
two, in addition to the newly approved factor two in (12.23). Thus the
full scale is 4 C7^b C6^g C5^n. Transport back to the SAME pre-O source
uses its full original rho, including H0, and an explicit C8 comparison.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

variable {M : LabeledMolecule} {R : M.data.layers.Refinement} {gamma : ℕ} {K : LayerSelectionConstants}

/-- The original lower exponent is zero exactly for an absent choice;
the actual lowest physical fiber retains its count n((1,0))=1. -/
noncomputable def q1213OriginalHalfLower.exponent {upper : q1213OriginalHalfUpper M R gamma K}
    (sel : q1213OriginalHalfLower upper) : ℕ :=
  sel.zetaD.elim 0 (layerSelectionThinCount M.data.layers.bounds gamma)

/-- Actual thin counts give positive |S| and its precise relation to the
chosen boundary count, without an assumed density lower bound. -/
theorem q1213_half_upper_density (upper : q1213OriginalHalfUpper M R gamma K) (six : 2 ≤ K.cSix) :
    0 < upper.rhoSecond ∧
      (upper.rhoPrime : ℝ) ≤ 2 * K.cSix ^ upper.thinIndex * (upper.rhoSecond : ℝ) ∧
      upper.rhoSecond ≤ upper.rhoPrime := by
  have nonnegative : (0 : ℝ) ≤ K.cSix⁻¹ ^ upper.thinIndex * (upper.rhoPrime : ℝ) := by
    exact mul_nonneg (pow_nonneg (b1213_inv_pos K.cSix K.one_le_cSix).le _) (Nat.cast_nonneg _)
  have next : 2 * (q1213BoundaryUShift M R upper.boundary upper.layerOne (upper.thinIndex + 1) : ℝ) <
      (q1213BoundaryUShift M R upper.boundary upper.layerOne upper.thinIndex : ℝ) := by
    calc
      _ < 2 * (K.cSix⁻¹ ^ (upper.thinIndex + 1) * (upper.rhoPrime : ℝ)) :=
        mul_lt_mul_of_pos_left upper.u_lt two_pos
      _ = (2 * K.cSix⁻¹) * (K.cSix⁻¹ ^ upper.thinIndex * (upper.rhoPrime : ℝ)) := by
        rw [pow_succ']; ring
      _ ≤ 1 * (K.cSix⁻¹ ^ upper.thinIndex * (upper.rhoPrime : ℝ)) :=
        mul_le_mul_of_nonneg_right (b1213_two_mul_inv_le_one K.cSix six) nonnegative
      _ ≤ _ := by simpa only [one_mul, q1213OriginalHalfUpper.rhoPrime] using upper.u_ge
  have nextNat : 2 * q1213BoundaryUShift M R upper.boundary upper.layerOne (upper.thinIndex + 1) <
      q1213BoundaryUShift M R upper.boundary upper.layerOne upper.thinIndex := by exact_mod_cast next
  have split := q1213_boundary_lineSet_card_add M R upper.boundary upper.layerOne upper.thinIndex
  change upper.rhoSecond + q1213BoundaryUShift M R upper.boundary upper.layerOne (upper.thinIndex + 1) =
    q1213BoundaryUShift M R upper.boundary upper.layerOne upper.thinIndex at split
  have doubled : q1213BoundaryUShift M R upper.boundary upper.layerOne upper.thinIndex ≤
      2 * upper.rhoSecond := by omega
  have castDoubled : (q1213BoundaryUShift M R upper.boundary upper.layerOne upper.thinIndex : ℝ) ≤
      2 * (upper.rhoSecond : ℝ) := by exact_mod_cast doubled
  have scaled := mul_le_mul_of_nonneg_left (upper.u_ge.trans castDoubled)
    (pow_nonneg (zero_le_one.trans K.one_le_cSix) upper.thinIndex)
  rw [b1213_pow_inv_cancel K.cSix K.one_le_cSix] at scaled
  refine ⟨by omega, ?_, (q1213_boundary_lineSet_subset M R upper.boundary upper.layerOne upper.thinIndex).2⟩
  change (q1213BoundaryCount M upper.boundary : ℝ) ≤ _
  nlinarith only [scaled]

/-- The selected lower threshold propagates rhoSecond to its actual
rhoThird, including the exact absent branch and positivity. -/
theorem q1213_half_lower_density {upper : q1213OriginalHalfUpper M R gamma K}
    (sel : q1213OriginalHalfLower upper) (six : 2 ≤ K.cSix) :
    (upper.rhoSecond : ℝ) ≤ K.cFive ^ sel.exponent * (sel.rhoThird : ℝ) ∧
      0 < sel.rhoThird ∧ sel.rhoThird ≤ upper.rhoSecond := by
  classical
  have positive := (q1213_half_upper_density upper six).1
  cases choice : sel.zetaD with
  | none => simpa [q1213OriginalHalfLower.rhoThird, q1213OriginalHalfLower.exponent, choice] using
      (show (upper.rhoSecond : ℝ) ≤ (upper.rhoSecond : ℝ) ∧
        0 < upper.rhoSecond ∧ upper.rhoSecond ≤ upper.rhoSecond from ⟨le_rfl, positive, le_rfl⟩)
  | some z =>
      have threshold := sel.v_ge z choice
      have scaled := mul_le_mul_of_nonneg_left threshold
        (pow_nonneg (zero_le_one.trans K.one_le_cFive) (layerSelectionThinCount M.data.layers.bounds gamma z))
      rw [b1213_pow_inv_cancel K.cFive K.one_le_cFive] at scaled
      have countPositive : 0 < q1213HalfVStar upper z := by
        have secondPositive : (0 : ℝ) < (upper.rhoSecond : ℝ) := by exact_mod_cast positive
        have strict := (mul_pos (pow_pos (b1213_inv_pos K.cFive K.one_le_cFive) _) secondPositive).trans_le threshold
        exact_mod_cast strict
      have countBound : q1213HalfVStar upper z ≤ upper.rhoSecond := Finset.card_filter_le _ _
      simpa only [q1213OriginalHalfLower.exponent, q1213OriginalHalfLower.rhoThird, choice, Option.elim_some] using
        And.intro scaled (And.intro countPositive countBound)

/-- The full original rho-to-rhoThird scale carries both factors two;
no old positive-only rho or unchanged final exponent is substituted. -/
theorem q1213_half_original_density {upper : q1213OriginalHalfUpper M R gamma K}
    (sel : q1213OriginalHalfLower upper) (six : 2 ≤ K.cSix) :
    (M.definition71Rho : ℝ) ≤
      (4 * K.cSeven ^ q1213BoundaryIndex upper.boundary * K.cSix ^ upper.thinIndex *
        K.cFive ^ sel.exponent) * (sel.rhoThird : ℝ) := by
  have prime := q1213_half_threshold_rho_le M K upper.boundary upper.crossing_ge
  have second := (q1213_half_upper_density upper six).2.1
  have third := (q1213_half_lower_density sel six).1
  have sixNonnegative : 0 ≤ K.cSix ^ upper.thinIndex := pow_nonneg (zero_le_one.trans K.one_le_cSix) _
  have sevenNonnegative : 0 ≤ K.cSeven ^ q1213BoundaryIndex upper.boundary :=
    pow_nonneg (zero_le_one.trans K.one_le_cSeven) _
  calc
    _ ≤ 2 * K.cSeven ^ q1213BoundaryIndex upper.boundary * (upper.rhoPrime : ℝ) := prime
    _ ≤ 2 * K.cSeven ^ q1213BoundaryIndex upper.boundary *
        (2 * K.cSix ^ upper.thinIndex * (upper.rhoSecond : ℝ)) :=
      mul_le_mul_of_nonneg_left second (mul_nonneg zero_le_two sevenNonnegative)
    _ ≤ 2 * K.cSeven ^ q1213BoundaryIndex upper.boundary *
        (2 * K.cSix ^ upper.thinIndex * (K.cFive ^ sel.exponent * (sel.rhoThird : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left third (mul_nonneg zero_le_two sixNonnegative))
        (mul_nonneg zero_le_two sevenNonnegative)
    _ = _ := by ring

/-- The explicit corrected hierarchy yields the density for the SAME
original pre-O molecule, whose full rho transports exactly. -/
theorem q1213_actual_half_original_density
    {parameters : MoleculeData.Definition320Parameters} (original current : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters original)
    (trace : ODeletionPrefix original.data current.data) (refined : current.data.layers.Refinement)
    (constants : LayerSelectionConstants)
    (upper : q1213OriginalHalfUpper current refined parameters.recollisionCap constants)
    (sel : q1213OriginalHalfLower upper) (six : 2 ≤ constants.cSix) (cEight : ℝ)
    (hierarchy : 4 * constants.cSeven ^ q1213BoundaryIndex upper.boundary *
      constants.cSix ^ upper.thinIndex * constants.cFive ^ sel.exponent ≤ cEight) :
    cEight⁻¹ * (original.definition71Rho : ℝ) ≤ (sel.rhoThird : ℝ) := by
  have fivePositive : 0 < constants.cFive := zero_lt_one.trans_le constants.one_le_cFive
  have sixPositive : 0 < constants.cSix := zero_lt_one.trans_le constants.one_le_cSix
  have sevenPositive : 0 < constants.cSeven := zero_lt_one.trans_le constants.one_le_cSeven
  have scalePositive : 0 < 4 * constants.cSeven ^ q1213BoundaryIndex upper.boundary *
      constants.cSix ^ upper.thinIndex * constants.cFive ^ sel.exponent := by positivity
  have eightPositive : 0 < cEight := scalePositive.trans_le hierarchy
  have density := q1213_half_original_density sel six
  rw [q1213_actual_prefix_original_rho original current trace (fun layer => member.2.2.2.2.2.1.1 layer)] at density
  have enlarged := density.trans (mul_le_mul_of_nonneg_right hierarchy (Nat.cast_nonneg sel.rhoThird))
  calc
    _ ≤ cEight⁻¹ * (cEight * (sel.rhoThird : ℝ)) :=
      mul_le_mul_of_nonneg_left enlarged (inv_pos.mpr eightPositive).le
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ eightPositive.ne', one_mul]

end Boltzmann.HardSphere
