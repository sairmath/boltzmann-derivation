module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Exact small-speed real-power coefficients

Locked arXiv:2408.07818v3,
Proposition 9.3(1), (9.29) and the following small-relative-speed paragraph,
complete printed pages 78--79.

The proved contact estimate has radius delta=(3+T)*epsilon^(1-2*upsilon).
For upsilon in [0,1/3], the exponent 1-2*upsilon is at least upsilon.
The radius therefore gains epsilon^upsilon with its full coefficient 3+T.
For a transverse power d-1, factor out (2*(3+T))^(d-1) FIRST. Only the
remaining epsilon power is at most one; delta itself need not be at most
one. This keeps the exact dimension-dependent coefficient, including T=0.

The final theorem is solely real arithmetic for two explicit nonnegative
products: a transverse-volume coefficient and a first-serial flux
coefficient. Width, sphere and V are real numbers, not assumed source or
measure identities. No source estimate, logarithmic wrapper, event,
fixed-end carrier, essential bound or Proposition 9.3 closure is claimed.
Neither real exponent is rounded, and the endpoints upsilon=0 and 1/3
and epsilon=1 are retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.SmallSpeedPowerCoefficient

noncomputable section

/-- The contact radius retains its full original coefficient while only
the literal epsilon exponent is decreased. No small-radius premise is used. -/
theorem small_speed_radius_le
    (epsilon upsilon T : ℝ) (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (hupsilon : 0 ≤ upsilon ∧ upsilon ≤ 1 / 3) (hT : 0 ≤ T) :
    (3 + T) * epsilon ^ (1 - 2 * upsilon) ≤
      (3 + T) * epsilon ^ upsilon := by
  have exponent : upsilon ≤ 1 - 2 * upsilon := by linarith [hupsilon.2]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge he heOne exponent) (by positivity)

/-- Factor out the complete transverse coefficient before comparing the
pure epsilon power. This does not use the false unrestricted delta^n≤delta. -/
theorem small_speed_transverse_power_le
    {d : ℕ} (hd : 2 ≤ d) (epsilon upsilon T : ℝ)
    (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (hupsilon : 0 ≤ upsilon ∧ upsilon ≤ 1 / 3) (hT : 0 ≤ T) :
    (2 * ((3 + T) * epsilon ^ (1 - 2 * upsilon))) ^ (d - 1) ≤
      (2 * (3 + T)) ^ (d - 1) * epsilon ^ upsilon := by
  have exponent : upsilon ≤ 1 - 2 * upsilon := by linarith [hupsilon.2]
  have exponent_nonnegative : 0 ≤ 1 - 2 * upsilon := hupsilon.1.trans exponent
  have epsilon_power_nonnegative : 0 ≤ epsilon ^ (1 - 2 * upsilon) :=
    (Real.rpow_pos_of_pos he _).le
  have epsilon_power_le_one : epsilon ^ (1 - 2 * upsilon) ≤ 1 :=
    Real.rpow_le_one he.le heOne exponent_nonnegative
  have transverse : (epsilon ^ (1 - 2 * upsilon)) ^ (d - 1) ≤
      epsilon ^ upsilon := by
    have reduced : (epsilon ^ (1 - 2 * upsilon)) ^ (d - 1) ≤
        epsilon ^ (1 - 2 * upsilon) := by
      simpa only [pow_one] using
        (pow_le_pow_of_le_one epsilon_power_nonnegative epsilon_power_le_one
          (show 1 ≤ d - 1 from Nat.sub_le_sub_right hd 1))
    exact reduced.trans (Real.rpow_le_rpow_of_exponent_ge he heOne exponent)
  calc
    _ = ((2 * (3 + T)) * epsilon ^ (1 - 2 * upsilon)) ^ (d - 1) := by
      congr 1
      ring
    _ = (2 * (3 + T)) ^ (d - 1) *
        (epsilon ^ (1 - 2 * upsilon)) ^ (d - 1) := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left transverse (by positivity)

/-- Two exact numeric coefficient bounds for subsequent source consumers.
This is arithmetic only: no identity or estimate for a source is an input. -/
theorem small_speed_source_coefficients_le
    {d : ℕ} (hd : 2 ≤ d) (epsilon upsilon T : ℝ)
    (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (hupsilon : 0 ≤ upsilon ∧ upsilon ≤ 1 / 3) (hT : 0 ≤ T)
    (B R width sphere V : ℝ)
    (hB : 0 ≤ B) (hR : 0 ≤ R) (hwidth : 0 ≤ width)
    (hsphere : 0 ≤ sphere) (hV : 0 ≤ V) :
    let delta : ℝ := (3 + T) * epsilon ^ (1 - 2 * upsilon)
    B * (2 * R) * width * sphere * (2 * R) * (2 * delta) ^ (d - 1) ≤
        epsilon ^ upsilon *
          (B * (2 * R) * width * sphere * (2 * R) *
            (2 * (3 + T)) ^ (d - 1)) ∧
      B * delta * width * V ≤
        epsilon ^ upsilon * (B * (3 + T) * width * V) := by
  let delta : ℝ := (3 + T) * epsilon ^ (1 - 2 * upsilon)
  have radius : delta ≤ (3 + T) * epsilon ^ upsilon :=
    small_speed_radius_le epsilon upsilon T he heOne hupsilon hT
  have transverse : (2 * delta) ^ (d - 1) ≤
      (2 * (3 + T)) ^ (d - 1) * epsilon ^ upsilon :=
    small_speed_transverse_power_le hd epsilon upsilon T he heOne hupsilon hT
  change B * (2 * R) * width * sphere * (2 * R) * (2 * delta) ^ (d - 1) ≤
      epsilon ^ upsilon *
        (B * (2 * R) * width * sphere * (2 * R) *
          (2 * (3 + T)) ^ (d - 1)) ∧
    B * delta * width * V ≤ epsilon ^ upsilon * (B * (3 + T) * width * V)
  constructor
  · calc
      _ ≤ B * (2 * R) * width * sphere * (2 * R) *
          ((2 * (3 + T)) ^ (d - 1) * epsilon ^ upsilon) :=
        mul_le_mul_of_nonneg_left transverse (by positivity)
      _ = _ := by ring
  · calc
      _ = (B * width * V) * delta := by ring
      _ ≤ (B * width * V) * ((3 + T) * epsilon ^ upsilon) :=
        mul_le_mul_of_nonneg_left radius (by positivity)
      _ = _ := by ring

end

end Boltzmann.HardSphere.SmallSpeedPowerCoefficient
