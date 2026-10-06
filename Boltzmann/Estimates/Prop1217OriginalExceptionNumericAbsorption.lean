module

public import Boltzmann.Molecule.Cutting.Prop1217

/-!
# Numerical consumers for the actual primitive exception split

The local Choice1/Choice3 comparison consumes the actual family, selected,
good and Four counts. The dense-layer form retains the original factor L.
The small-exception comparison uses the original hundredth powers C11 and
C12. These are scalar consumers, not producers of a global Run, an
exception bound or a physical estimate for the whole original test.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- The actual Choice3 count and Four bound compete with the half-upsilon
reserve supplied by one actual marked Choice1 pair per selected component.
No global gain or upper bound on the exception count is assumed. -/
theorem q1217_choice13_local_gain_numeric
    (d gamma B k S F : ℕ)
    (count : B ≤ S + (2 * gamma + 2) * k) (four : F ≤ k) :
    let h := upsilon d * ((gamma : ℝ) + 1) + (d : ℝ)
    upsilon d ^ 2 / (8 * h) * (B : ℝ) ≤
      max (upsilon d / 2 * (k : ℝ)) (proposition1217Gain d S F) := by
  intro h
  have uPositive := upsilon_pos d
  have gammaNonnegative : (0 : ℝ) ≤ gamma := Nat.cast_nonneg _
  have dimensionNonnegative : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hBound : upsilon d ≤ h := by
    dsimp only [h]
    nlinarith [mul_nonneg uPositive.le gammaNonnegative]
  have hPositive : 0 < h := uPositive.trans_le hBound
  have denominator : 0 < 8 * h := by positivity
  have realCount : (B : ℝ) ≤ (S : ℝ) + (2 * (gamma : ℝ) + 2) * (k : ℝ) := by
    exact_mod_cast count
  have realFour : (F : ℝ) ≤ k := by exact_mod_cast four
  have cost := mul_le_mul_of_nonneg_left realFour dimensionNonnegative
  have weighted := mul_le_mul_of_nonneg_left realCount
    (show 0 ≤ upsilon d / 2 by positivity)
  have third : upsilon d / 2 * (B : ℝ) - h * (k : ℝ) ≤
      proposition1217Gain d S F := by
    dsimp only [h, proposition1217Gain] at *
    nlinarith
  have coefficient : upsilon d ^ 2 / (8 * h) ≤ upsilon d / 4 := by
    apply (div_le_iff₀ denominator).mpr
    nlinarith [mul_le_mul_of_nonneg_left hBound uPositive.le]
  rcases le_total (upsilon d * (B : ℝ) / 4) (h * (k : ℝ)) with large | small
  · have scaled := mul_le_mul_of_nonneg_left large uPositive.le
    have first : upsilon d ^ 2 / (8 * h) * (B : ℝ) ≤
        upsilon d / 2 * (k : ℝ) := by
      apply (mul_le_mul_iff_left₀ denominator).mp
      calc
        _ = (upsilon d ^ 2 / (8 * h) * (8 * h)) * (B : ℝ) := by ring
        _ = upsilon d ^ 2 * (B : ℝ) := by
          rw [div_mul_cancel₀ _ denominator.ne']
        _ ≤ _ := by nlinarith
    exact first.trans (le_max_left _ _)
  · have scaled := mul_le_mul_of_nonneg_right coefficient (Nat.cast_nonneg B)
    have second : upsilon d ^ 2 / (8 * h) * (B : ℝ) ≤
        proposition1217Gain d S F := by nlinarith
    exact second.trans (le_max_right _ _)

/-- The actual final bad-index family is concentrated on one original
layer with `bad ≤ L*B`; its local gain keeps the full Gamma/d/L coefficient. -/
theorem q1217_choice13_dense_layer_gain_numeric
    (d gamma L bad B k S F : ℕ) (layerPositive : 0 < L)
    (density : bad ≤ L * B)
    (count : B ≤ S + (2 * gamma + 2) * k) (four : F ≤ k) :
    let h := upsilon d * ((gamma : ℝ) + 1) + (d : ℝ)
    upsilon d ^ 2 / (8 * h * (L : ℝ)) * (bad : ℝ) ≤
      max (upsilon d / 2 * (k : ℝ)) (proposition1217Gain d S F) := by
  intro h
  have uPositive := upsilon_pos d
  have gammaNonnegative : (0 : ℝ) ≤ gamma := Nat.cast_nonneg _
  have dimensionNonnegative : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hBound : upsilon d ≤ h := by
    dsimp only [h]
    nlinarith [mul_nonneg uPositive.le gammaNonnegative]
  have hPositive : 0 < h := uPositive.trans_le hBound
  have realLayerPositive : (0 : ℝ) < L := Nat.cast_pos.mpr layerPositive
  have realDensity : (bad : ℝ) ≤ (L : ℝ) * (B : ℝ) := by exact_mod_cast density
  have divided : (bad : ℝ) / (L : ℝ) ≤ (B : ℝ) :=
    (div_le_iff₀ realLayerPositive).mpr (by simpa only [mul_comm] using realDensity)
  have scaled := mul_le_mul_of_nonneg_left divided
    (show 0 ≤ upsilon d ^ 2 / (8 * h) by positivity)
  have localGain := q1217_choice13_local_gain_numeric d gamma B k S F count four
  change upsilon d ^ 2 / (8 * h) * (B : ℝ) ≤ _ at localGain
  apply le_trans ?_ localGain
  calc
    _ = upsilon d ^ 2 / (8 * h) * ((bad : ℝ) / (L : ℝ)) := by ring
    _ ≤ _ := scaled

/-- The original C11/C12 powers leave room for the small primitive
exception loss in the original C4/C8 density coefficient. -/
theorem q1217_original_small_exception_constants
    (d : ℕ) (cFour cEight : ℝ)
    (fourOne : 1 ≤ cFour) (fourEight : cFour ≤ cEight) (eightTwo : 2 ≤ cEight) :
    let cEleven := ((cEight ^ 100) ^ 100) ^ 100
    let cTwelve := cEleven ^ 100
    cEleven⁻¹ + upsilon d / 2 * cTwelve⁻¹ ≤ cFour⁻¹ * cEight⁻¹ := by
  intro cEleven cTwelve
  have fourPositive : 0 < cFour := zero_lt_one.trans_le fourOne
  have eightPositive : 0 < cEight := by linarith
  have eightOne : 1 ≤ cEight := by linarith
  have nineOne : 1 ≤ cEight ^ 100 := one_le_pow₀ eightOne
  have tenOne : 1 ≤ (cEight ^ 100) ^ 100 := one_le_pow₀ nineOne
  have elevenOne : 1 ≤ cEleven := one_le_pow₀ tenOne
  have elevenPositive : 0 < cEleven := zero_lt_one.trans_le elevenOne
  have twelveOne : 1 ≤ cTwelve := one_le_pow₀ elevenOne
  have twelvePositive : 0 < cTwelve := zero_lt_one.trans_le twelveOne
  have cube : cEight ^ 3 ≤ cEleven :=
    (pow_le_pow_right₀ eightOne (by norm_num : 3 ≤ 100)).trans
      ((le_self_pow₀ nineOne (by norm_num : (100 : ℕ) ≠ 0)).trans
        (le_self_pow₀ tenOne (by norm_num : (100 : ℕ) ≠ 0)))
  have product : 2 * (cFour * cEight) ≤ cEleven := by
    have square := mul_le_mul_of_nonneg_right fourEight eightPositive.le
    have scaled := mul_le_mul_of_nonneg_right eightTwo (sq_nonneg cEight)
    nlinarith
  have inverse := inv_anti₀ (by positivity : 0 < 2 * (cFour * cEight)) product
  have first : cEleven⁻¹ ≤ (cFour⁻¹ * cEight⁻¹) / 2 := by
    calc
      _ ≤ (2 * (cFour * cEight))⁻¹ := inverse
      _ = _ := by field_simp [fourPositive.ne', eightPositive.ne']
  have twelveOrder : cEleven ≤ cTwelve :=
    le_self_pow₀ elevenOne (by norm_num : (100 : ℕ) ≠ 0)
  have inverseTwelve := inv_anti₀ elevenPositive twelveOrder
  have uSmall := upsilon_lt_one d
  have penalty : upsilon d / 2 * cTwelve⁻¹ ≤ (1 / 2 : ℝ) * cEleven⁻¹ := by
    calc
      _ ≤ (1 / 2 : ℝ) * cTwelve⁻¹ := mul_le_mul_of_nonneg_right
        (by linarith) (inv_nonneg.mpr twelvePositive.le)
      _ ≤ _ := mul_le_mul_of_nonneg_left inverseTwelve (by norm_num)
  nlinarith [inv_nonneg.mpr elevenPositive.le]

/-- Scalar consumer for the small side of the actual final-family split.
The caller supplies its selected density and the inequality obtained in
that side of the split; this theorem constructs neither of those facts. -/
theorem q1217_original_small_exception_absorption
    (d : ℕ) (cFour cEight rho rhoThird exceptions : ℝ)
    (fourOne : 1 ≤ cFour) (fourEight : cFour ≤ cEight) (eightTwo : 2 ≤ cEight)
    (rhoNonnegative : 0 ≤ rho) (density : cEight⁻¹ * rho ≤ rhoThird)
    (smallExceptions : exceptions ≤ ((((cEight ^ 100) ^ 100) ^ 100) ^ 100)⁻¹ * rho) :
    (((cEight ^ 100) ^ 100) ^ 100)⁻¹ * rho ≤
      cFour⁻¹ * rhoThird - upsilon d / 2 * exceptions := by
  have coefficient := q1217_original_small_exception_constants d cFour cEight
    fourOne fourEight eightTwo
  dsimp only at coefficient
  have scaled := mul_le_mul_of_nonneg_right coefficient rhoNonnegative
  have retained := mul_le_mul_of_nonneg_left density
    (inv_nonneg.mpr (zero_le_one.trans fourOne))
  have loss := mul_le_mul_of_nonneg_left smallExceptions
    (show 0 ≤ upsilon d / 2 by have := upsilon_pos d; positivity)
  nlinarith

end Boltzmann.HardSphere
