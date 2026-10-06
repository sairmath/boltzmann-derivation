module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.NormNum

/-!
# Definition 7.3: the finite positive radius-extraction scalar

This is an analytic implementation dependency for the radial constraint in
equations (7.3)--(7.4), arXiv:2408.07818v3, printed page 64. A radius-rescaled
test supported on the literal interval (1,2) produces the common scalar
integral of (rho/epsilon)^d against ordinary radius volume.

The interval has volume one. Pointwise lower and upper bounds therefore
prove that the actual scalar is positive and finite for every natural
dimension and positive epsilon. The scalar is not replaced by a chosen
constant or a normalized probability measure, and no closed-form integral
evaluation is required. Its exact cancellation law allows either compared
nonnegative quantity to be infinite.

These statements do not supply an aggregate spatial identity, extract a
fixed-radius disintegration, or prove a global associated Delta identity or
the complete Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The actual scalar from radius-rescaled tests on the ordinary-volume
interval (1,2), with no change to its dimension or radius dependence. -/
def definition73RadiusExtractionScalar (d : ℕ) (epsilon : ℝ) : ℝ≥0∞ :=
  ∫⁻ rho in Ioo (1 : ℝ) 2, ENNReal.ofReal ((rho / epsilon) ^ d)

/-- The exact scalar lies between the endpoint power bounds because the
literal interval (1,2) has ordinary Lebesgue volume one. -/
theorem definition73RadiusExtractionScalar_bounds (d : ℕ) {epsilon : ℝ}
    (he : 0 < epsilon) :
    ENNReal.ofReal ((1 / epsilon) ^ d) ≤ definition73RadiusExtractionScalar d epsilon ∧
      definition73RadiusExtractionScalar d epsilon ≤ ENNReal.ofReal ((2 / epsilon) ^ d) := by
  have hvolume : volume (Ioo (1 : ℝ) 2) = 1 := by
    norm_num [Real.volume_Ioo]
  constructor
  · calc
      ENNReal.ofReal ((1 / epsilon) ^ d) =
          ∫⁻ _ in Ioo (1 : ℝ) 2, ENNReal.ofReal ((1 / epsilon) ^ d) := by
        rw [setLIntegral_const, hvolume, mul_one]
      _ ≤ definition73RadiusExtractionScalar d epsilon := by
        apply setLIntegral_mono' measurableSet_Ioo
        intro rho hrho
        apply ENNReal.ofReal_le_ofReal
        exact pow_le_pow_left₀ (le_of_lt (one_div_pos.mpr he))
          (div_le_div_of_nonneg_right hrho.1.le he.le) d
  · calc
      definition73RadiusExtractionScalar d epsilon ≤
          ∫⁻ _ in Ioo (1 : ℝ) 2, ENNReal.ofReal ((2 / epsilon) ^ d) := by
        apply setLIntegral_mono' measurableSet_Ioo
        intro rho hrho
        apply ENNReal.ofReal_le_ofReal
        exact pow_le_pow_left₀
          (div_nonneg (lt_trans zero_lt_one hrho.1).le he.le)
          (div_le_div_of_nonneg_right hrho.2.le he.le) d
      _ = ENNReal.ofReal ((2 / epsilon) ^ d) := by
        rw [setLIntegral_const, hvolume, mul_one]

/-- The common scalar is genuinely positive and finite, including
dimension zero; positivity of the physical radius remains explicit. -/
theorem definition73RadiusExtractionScalar_pos_ne_top (d : ℕ) {epsilon : ℝ}
    (he : 0 < epsilon) :
    0 < definition73RadiusExtractionScalar d epsilon ∧
      definition73RadiusExtractionScalar d epsilon ≠ ⊤ := by
  have hbounds := definition73RadiusExtractionScalar_bounds d he
  exact ⟨lt_of_lt_of_le
    (ENNReal.ofReal_pos.mpr (pow_pos (one_div_pos.mpr he) d)) hbounds.1,
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbounds.2⟩

/-- Cancel the actual common scalar without assuming either nonnegative
quantity is finite. This is cancellation only, not a fixed-radius theorem. -/
theorem definition73RadiusExtractionScalar_mul_cancel (d : ℕ) {epsilon : ℝ}
    (he : 0 < epsilon) {A B : ℝ≥0∞}
    (h : definition73RadiusExtractionScalar d epsilon * A =
      definition73RadiusExtractionScalar d epsilon * B) : A = B := by
  have hc := definition73RadiusExtractionScalar_pos_ne_top d he
  have hcancel := congrArg
    (fun z : ℝ≥0∞ => (definition73RadiusExtractionScalar d epsilon)⁻¹ * z) h
  simpa only [ENNReal.inv_mul_cancel_left hc.1.ne' hc.2] using hcancel

end

end Boltzmann.Molecule
