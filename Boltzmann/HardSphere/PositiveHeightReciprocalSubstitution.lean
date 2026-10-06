module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Exact reciprocal substitution for positive native heights


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 2, printed page 81,
(9.39)--(9.40). This is the scalar reciprocal-height step in the
positive-offset homogenization route. The actual map a = R^(-1) sends
(1,infinity) bijectively onto (0,1), with absolute derivative R^(-2).
Consequently a^(-d) da becomes R^(d-2) dR with coefficient exactly one.

The complete arbitrary ENNReal test is unchanged apart from composition
with the reciprocal map; a native height-density factor may therefore
remain inside that test. The Jacobian theorem needs neither a finite
integral nor a measurability premise on this test. Every natural d is
allowed, including d = 0 and d = 1, since the exponents are real rather
than truncated natural subtraction. No prescribed-height conditional
law, source identity, or restriction of an ambient almost-everywhere
statement is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.PositiveHeightReciprocalSubstitution

open MeasureTheory Set
open scoped ENNReal

noncomputable section

private theorem reciprocal_image_Ioi_one :
    (fun R : ℝ => R⁻¹) '' Ioi 1 = Ioo 0 1 := by
  ext a
  constructor
  · rintro ⟨R, hR, rfl⟩
    exact ⟨inv_pos.mpr (zero_lt_one.trans hR), inv_lt_one_of_one_lt₀ hR⟩
  · intro ha
    exact ⟨a⁻¹, (one_lt_inv₀ ha.1).mpr ha.2, inv_inv a⟩

private theorem reciprocal_weight (d : ℕ) {R : ℝ} (hR : 0 < R) :
    |-(R ^ 2)⁻¹| * (R⁻¹) ^ (-(d : ℝ)) = R ^ ((d : ℝ) - 2) := by
  have inversePower : (R⁻¹) ^ (-(d : ℝ)) = R ^ (d : ℝ) := by
    rw [← Real.rpow_neg_eq_inv_rpow, neg_neg]
  have squarePower : (R ^ 2)⁻¹ = R ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hR.le, Real.rpow_two]
  rw [abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg R)), inversePower,
    squarePower, ← Real.rpow_add hR]
  congr 1
  ring

/-- The exact positive-height reciprocal substitution, with the full
arbitrary nonnegative test retained and no finiteness assumption. -/
theorem lintegral_height_eq_reciprocal_radius (d : ℕ) (H : ℝ → ℝ≥0∞) :
    (∫⁻ a : ℝ in Ioo 0 1, ENNReal.ofReal (a ^ (-(d : ℝ))) * H a) =
      ∫⁻ R : ℝ in Ioi 1, ENNReal.ofReal (R ^ ((d : ℝ) - 2)) * H (R⁻¹) := by
  have derivative : ∀ R ∈ Ioi (1 : ℝ),
      HasDerivWithinAt (fun R : ℝ => R⁻¹) (-(R ^ 2)⁻¹) (Ioi 1) R := by
    intro R hR
    exact (hasDerivAt_inv (zero_lt_one.trans hR).ne').hasDerivWithinAt
  have injection : InjOn (fun R : ℝ => R⁻¹) (Ioi 1) :=
    fun _ _ _ _ h => inv_injective h
  have substitution := lintegral_image_eq_lintegral_abs_deriv_mul
    measurableSet_Ioi derivative injection
    (fun a : ℝ => ENNReal.ofReal (a ^ (-(d : ℝ))) * H a)
  rw [reciprocal_image_Ioi_one] at substitution
  calc
    _ = ∫⁻ R : ℝ in Ioi 1,
        ENNReal.ofReal (|-(R ^ 2)⁻¹|) *
          (ENNReal.ofReal ((R⁻¹) ^ (-(d : ℝ))) * H (R⁻¹)) := substitution
    _ = _ := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro R hR
      dsimp only
      rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _),
        reciprocal_weight d (zero_lt_one.trans hR)]

end

end Boltzmann.HardSphere.PositiveHeightReciprocalSubstitution
