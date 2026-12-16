module

public import Boltzmann.Basic.PhaseSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A scalar central bound for the native sphere-height density



Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 2, printed pages
80--82, especially the sphere-height step (9.39)--(9.40).
The exact native height-density expression is bounded by 2 on
|a| <= 1/2 in every dimension d >= 2, including its negative real
exponent in dimension 2. This is a bound for the scalar expression,
not an assertion of a disintegration or a prescribed-height trace law.

The original lower bound |zeta| >= epsilon^(2*upsilon)/2 and the
explicit threshold epsilon <= 1/64 imply centrality of
a = epsilon/|zeta|. The threshold matches the K = 2 specialization
of the Case 2 scalar absorption. No source, fixed-end, conditional
measure, Delta, or integrability assumption is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.NativeCentralHeightBound

noncomputable section

/-- The literal native height-density expression has a uniform scalar
bound on the central half interval, also for the genuine d = 2 exponent. -/
theorem native_height_density_le_two {d : ℕ} (hd : 2 ≤ d)
    {a : ℝ} (ha : |a| ≤ 1 / 2) :
    (1 - a ^ 2) ^ (((d : ℝ) - 3) / 2) ≤ 2 := by
  have dimension : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have squareBound : a ^ 2 ≤ (1 / 4 : ℝ) := by
    have h := (sq_le_sq₀ (abs_nonneg a) (by norm_num : (0 : ℝ) ≤ 1 / 2)).2 ha
    norm_num only [sq_abs] at h
    nlinarith
  have basePositive : 0 < 1 - a ^ 2 := by linarith
  have baseOne : 1 - a ^ 2 ≤ 1 := by nlinarith [sq_nonneg a]
  have baseHalf : (1 / 2 : ℝ) ≤ 1 - a ^ 2 := by linarith
  calc
    (1 - a ^ 2) ^ (((d : ℝ) - 3) / 2) ≤ (1 - a ^ 2) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge basePositive baseOne (by linarith)
    _ ≤ (1 / 2 : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) baseHalf (by norm_num)
    _ = 2 := by
      rw [Real.rpow_neg_one]
      norm_num

/-- The actual Case 2 zeta separation and a uniform explicit smallness
threshold place epsilon/|zeta| in the central interval and bound the
native scalar density there. All exponents remain real. -/
theorem case_two_centrality_and_density_le_two {d : ℕ} (hd : 2 ≤ d)
    {epsilon : ℝ} (he : 0 < epsilon) (hsmall : epsilon ≤ 1 / 64)
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / (6 * (d : ℝ)))
    (zeta : Position d)
    (zetaLower : (1 / 2 : ℝ) * epsilon ^ (2 * upsilon) ≤ ‖zeta‖) :
    |epsilon / ‖zeta‖| ≤ 1 / 2 ∧
      (1 - (epsilon / ‖zeta‖) ^ 2) ^ (((d : ℝ) - 3) / 2) ≤ 2 := by
  have dimension : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have denominatorPositive : 0 < 6 * (d : ℝ) := by linarith
  have scaledUpper : upsilon * (6 * (d : ℝ)) < 1 :=
    (lt_div_iff₀ denominatorPositive).mp hupsilon.2
  have dimensionScaled : 2 * upsilon ≤ (d : ℝ) * upsilon :=
    mul_le_mul_of_nonneg_right dimension hupsilon.1.le
  have exponentLower : (1 / 2 : ℝ) ≤ 1 - 2 * upsilon := by nlinarith
  have heOne : epsilon ≤ 1 := by linarith
  have radiusPositive : 0 < epsilon ^ (2 * upsilon) :=
    Real.rpow_pos_of_pos he (2 * upsilon)
  have zetaPositive : 0 < ‖zeta‖ :=
    lt_of_lt_of_le (mul_pos (by norm_num) radiusPositive) zetaLower
  have powers : epsilon ^ (1 - 2 * upsilon) * epsilon ^ (2 * upsilon) =
      epsilon := by
    rw [← Real.rpow_add he, show (1 - 2 * upsilon) + 2 * upsilon = 1 by ring,
      Real.rpow_one]
  have ratioBound : epsilon / ‖zeta‖ ≤ 2 * epsilon ^ (1 - 2 * upsilon) := by
    apply (div_le_iff₀ zetaPositive).2
    calc
      epsilon = epsilon ^ (1 - 2 * upsilon) * epsilon ^ (2 * upsilon) :=
        powers.symm
      _ = (2 * epsilon ^ (1 - 2 * upsilon)) *
          ((1 / 2 : ℝ) * epsilon ^ (2 * upsilon)) := by ring
      _ ≤ (2 * epsilon ^ (1 - 2 * upsilon)) * ‖zeta‖ :=
        mul_le_mul_of_nonneg_left zetaLower (by positivity)
  have halfPowerBound : epsilon ^ (1 / 2 : ℝ) ≤ 1 / 4 := by
    calc
      epsilon ^ (1 / 2 : ℝ) ≤
          ((1 / 4 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow he.le (hsmall.trans (by norm_num [Real.rpow_two]))
          (by norm_num)
      _ = 1 / 4 := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 4)]
        norm_num
  have central : |epsilon / ‖zeta‖| ≤ 1 / 2 := by
    rw [abs_of_pos (div_pos he zetaPositive)]
    calc
      epsilon / ‖zeta‖ ≤ 2 * epsilon ^ (1 - 2 * upsilon) := ratioBound
      _ ≤ 2 * epsilon ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge he heOne exponentLower) (by norm_num)
      _ ≤ 2 * (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left halfPowerBound (by norm_num)
      _ = 1 / 2 := by norm_num
  exact ⟨central, native_height_density_le_two hd central⟩

end

end Boltzmann.HardSphere.NativeCentralHeightBound
