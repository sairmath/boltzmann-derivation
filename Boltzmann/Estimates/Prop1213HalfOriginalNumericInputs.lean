module

public import Boltzmann.Estimates.Prop1213HalfUpperCrossingLoss

/-!
# Original full-rho bookkeeping for every corrected half selector

The old scale with boundary index increased by one covers the two factors
of two in the approved half-rho rule, since C7 >= 2. Only numerical
constant relations are reused; no legacy selector or positive-only rho
is constructed. The same actual roots, recollisions, crossing and next
avoidance counts are bounded for both lower-choice branches.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- Five original source charges follow from the actual half selection
and full-rho Reduction 1, using only relations between original constants. -/
theorem q1213_half_original_numeric_inputs {M : LabeledMolecule} {R : M.data.layers.Refinement}
    {gamma : ℕ} {K : LayerSelectionConstants} (upper : q1213OriginalHalfUpper M R gamma K)
    (lower : q1213OriginalHalfLower upper) (reduction : q1213OriginalReduction M K)
    (seven : 2 ≤ K.cSeven)
    (constants : b1213ConstantRelations K (q1213BoundaryIndex upper.boundary + 1)
      upper.thinIndex lower.exponent gamma) :
    (M.data.layers.rootLines.card : ℝ) ≤ K.cFive⁻¹ * (lower.rhoThird : ℝ) ∧
    (((2 * gamma + 4) * layerSelectionTotalRecollisions M.data.layers M.wellFormed.bondOrientation : ℕ) : ℝ) ≤
      K.cFive⁻¹ * (lower.rhoThird : ℝ) ∧
    (((gamma + 2) * layerSelectionTotalRecollisions M.data.layers M.wellFormed.bondOrientation : ℕ) : ℝ) ≤
      K.cFive⁻¹ * (lower.rhoThird : ℝ) ∧
    (layerSelectionCrossingCount M.data.layers upper.layerOne : ℝ) ≤ K.cFive⁻¹ * (lower.rhoThird : ℝ) ∧
    (q1213BoundaryUShift M R upper.boundary upper.layerOne (upper.thinIndex + 1) : ℝ) ≤
      K.cFive⁻¹ * (lower.rhoThird : ℝ) := by
  have density := q1213_half_original_density lower constants.two_le_cSix
  have rhoScale : (M.definition71Rho : ℝ) ≤
      b1213Scale K (q1213BoundaryIndex upper.boundary + 1) upper.thinIndex lower.exponent *
        (lower.rhoThird : ℝ) := by
    have scaleNonnegative : 0 ≤ K.cSeven ^ q1213BoundaryIndex upper.boundary *
        K.cSix ^ upper.thinIndex * K.cFive ^ lower.exponent :=
      mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans K.one_le_cSeven) _)
        (pow_nonneg (zero_le_one.trans K.one_le_cSix) _))
        (pow_nonneg (zero_le_one.trans K.one_le_cFive) _)
    have weighted := mul_le_mul_of_nonneg_right seven scaleNonnegative
    have scaleBound : 4 * K.cSeven ^ q1213BoundaryIndex upper.boundary *
        K.cSix ^ upper.thinIndex * K.cFive ^ lower.exponent ≤
        b1213Scale K (q1213BoundaryIndex upper.boundary + 1) upper.thinIndex lower.exponent := by
      unfold b1213Scale b1213ScalePrime b1213ScaleSecond
      rw [pow_succ]
      nlinarith only [weighted]
    exact density.trans (mul_le_mul_of_nonneg_right scaleBound (Nat.cast_nonneg _))
  have paid {x k : ℝ} (nonnegative : 0 ≤ k)
      (coefficient : k * b1213Scale K (q1213BoundaryIndex upper.boundary + 1)
        upper.thinIndex lower.exponent ≤ K.cFive⁻¹)
      (bound : x ≤ k * (M.definition71Rho : ℝ)) : x ≤ K.cFive⁻¹ * (lower.rhoThird : ℝ) := by
    calc
      x ≤ k * (M.definition71Rho : ℝ) := bound
      _ ≤ k * (b1213Scale K (q1213BoundaryIndex upper.boundary + 1)
          upper.thinIndex lower.exponent * (lower.rhoThird : ℝ)) :=
        mul_le_mul_of_nonneg_left rhoScale nonnegative
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right coefficient (Nat.cast_nonneg _)
  have second := (q1213_half_lower_density lower constants.two_le_cSix).1
  have prime : (upper.rhoPrime : ℝ) ≤
      b1213ScalePrime K upper.thinIndex lower.exponent * (lower.rhoThird : ℝ) := by
    have prior := (q1213_half_upper_density upper constants.two_le_cSix).2.1
    have weighted := mul_le_mul_of_nonneg_left second
      (mul_nonneg zero_le_two (pow_nonneg (zero_le_one.trans K.one_le_cSix) upper.thinIndex))
    unfold b1213ScalePrime b1213ScaleSecond
    nlinarith only [prior, weighted]
  refine ⟨paid (LayerSelectionConstants.inv_nonneg_of_one_le K.one_le_cTwelve)
      constants.root_scale reduction.root_card_le, ?_, ?_, ?_, ?_⟩
  · apply paid (mul_nonneg (Nat.cast_nonneg _) (LayerSelectionConstants.inv_nonneg_of_one_le K.one_le_cTen))
      constants.recollision_scale
    rw [Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left reduction.recollisions_le (Nat.cast_nonneg _)
  · apply paid (mul_nonneg (Nat.cast_nonneg _) (LayerSelectionConstants.inv_nonneg_of_one_le K.one_le_cTen))
      constants.layerRecollision_scale
    rw [Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left reduction.recollisions_le (Nat.cast_nonneg _)
  · calc
      _ ≤ K.cSeven⁻¹ * (upper.rhoPrime : ℝ) := q1213_half_upper_crossing_le upper
      _ ≤ K.cSeven⁻¹ * (b1213ScalePrime K upper.thinIndex lower.exponent * (lower.rhoThird : ℝ)) :=
        mul_le_mul_of_nonneg_left prime (LayerSelectionConstants.inv_nonneg_of_one_le K.one_le_cSeven)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right constants.crossing_scale (Nat.cast_nonneg _)
  · have sixPositive : 0 < K.cSix := zero_lt_one.trans_le K.one_le_cSix
    have upperBound := (q1213_half_upper_density upper constants.two_le_cSix).2.1
    have cancel : K.cSix⁻¹ ^ (upper.thinIndex + 1) * K.cSix ^ upper.thinIndex = K.cSix⁻¹ := by
      rw [pow_succ', mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ sixPositive.ne'), mul_one]
    have weighted := mul_le_mul_of_nonneg_left upperBound
      (pow_nonneg (inv_nonneg.mpr sixPositive.le) (upper.thinIndex + 1))
    have next : (q1213BoundaryUShift M R upper.boundary upper.layerOne (upper.thinIndex + 1) : ℝ) ≤
        2 * K.cSix⁻¹ * (upper.rhoSecond : ℝ) := by
      calc
        _ ≤ K.cSix⁻¹ ^ (upper.thinIndex + 1) * (upper.rhoPrime : ℝ) := upper.u_lt.le
        _ ≤ K.cSix⁻¹ ^ (upper.thinIndex + 1) *
            (2 * K.cSix ^ upper.thinIndex * (upper.rhoSecond : ℝ)) := weighted
        _ = _ := by
          calc
            _ = 2 * (K.cSix⁻¹ ^ (upper.thinIndex + 1) * K.cSix ^ upper.thinIndex) *
                (upper.rhoSecond : ℝ) := by ring
            _ = _ := by rw [cancel]
    calc
      _ ≤ 2 * K.cSix⁻¹ * (upper.rhoSecond : ℝ) := next
      _ ≤ 2 * K.cSix⁻¹ * (K.cFive ^ lower.exponent * (lower.rhoThird : ℝ)) :=
        mul_le_mul_of_nonneg_left second (mul_nonneg zero_le_two (inv_nonneg.mpr sixPositive.le))
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right constants.ushift_scale (Nat.cast_nonneg _)

end Boltzmann.HardSphere
