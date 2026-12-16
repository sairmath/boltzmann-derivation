module

public import Boltzmann.Basic.PhaseSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Literal Case 2 scalar weight absorption



Locked arXiv:2408.07818v3, complete Proposition 9.3(2), Case 2,
printed pages 80--82, especially the weight following (9.40).
The clock, first-velocity, and zeta powers are exactly -(d-1), -(d-2),
and -1. The three original lower bounds give the loss
2 * epsilon^(-((2*d-1)*upsilon)), hence at most 2 * epsilon^(-1/3).

A nonnegative finite scalar K is chosen before epsilon and all geometric
variables. The explicit threshold (max 1 (2*K))^(-3) absorbs K and the
factor 2 into the printed epsilon^(-2/3) bound. In particular, K = 2
gives threshold 1/64 if an independent native central-height estimate
supplies that scalar bound. No sphere-height law, conditional measure,
source identity, or physical integral estimate is asserted here.
All powers are real; the clock difference remains inside an absolute
value, and d = 2 is included without changing the velocity exponent.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalCaseTwoWeightAbsorption

noncomputable section

/-- The three literal Case 2 separation bounds give the scalar third-power
loss, with the factor 2 from the zeta lower bound retained explicitly. -/
theorem weight_le_two_mul_third {d : ℕ} (hd : 2 ≤ d)
    {epsilon : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / (6 * (d : ℝ)))
    (t1 t2 : ℝ) (v1 v3 : Velocity d) (zeta : Position d)
    (gapLower : epsilon ^ upsilon ≤ |t1 - t2|)
    (firstLower : epsilon ^ upsilon ≤ ‖v1 - v3‖)
    (zetaLower : (1 / 2 : ℝ) * epsilon ^ (2 * upsilon) ≤ ‖zeta‖) :
    |t1 - t2| ^ (-((d : ℝ) - 1)) *
        ‖v1 - v3‖ ^ (-((d : ℝ) - 2)) * ‖zeta‖ ^ (-1 : ℝ) ≤
      2 * epsilon ^ (-(1 / 3 : ℝ)) := by
  have dimension : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have denominatorPositive : 0 < 6 * (d : ℝ) := by linarith
  have scaledUpper : upsilon * (6 * (d : ℝ)) < 1 :=
    (lt_div_iff₀ denominatorPositive).mp hupsilon.2
  have radiusPositive : 0 < epsilon ^ upsilon := Real.rpow_pos_of_pos he upsilon
  have doubleRadiusPositive : 0 < epsilon ^ (2 * upsilon) :=
    Real.rpow_pos_of_pos he (2 * upsilon)
  have gapBound : |t1 - t2| ^ (-((d : ℝ) - 1)) ≤
      (epsilon ^ upsilon) ^ (-((d : ℝ) - 1)) :=
    Real.rpow_le_rpow_of_nonpos radiusPositive gapLower (by linarith)
  have firstBound : ‖v1 - v3‖ ^ (-((d : ℝ) - 2)) ≤
      (epsilon ^ upsilon) ^ (-((d : ℝ) - 2)) :=
    Real.rpow_le_rpow_of_nonpos radiusPositive firstLower (by linarith)
  have zetaBound : ‖zeta‖ ^ (-1 : ℝ) ≤
      2 * epsilon ^ (-(2 * upsilon)) := by
    calc
      ‖zeta‖ ^ (-1 : ℝ) ≤
          ((1 / 2 : ℝ) * epsilon ^ (2 * upsilon)) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) zetaLower (by norm_num)
      _ = 2 * epsilon ^ (-(2 * upsilon)) := by
        rw [Real.mul_rpow (by norm_num) doubleRadiusPositive.le,
          Real.rpow_neg_one (1 / 2 : ℝ), ← Real.rpow_mul he.le]
        norm_num
  have pairBound := mul_le_mul gapBound firstBound
    (Real.rpow_nonneg (norm_nonneg (v1 - v3)) (-((d : ℝ) - 2)))
    (Real.rpow_nonneg radiusPositive.le (-((d : ℝ) - 1)))
  have productBound := mul_le_mul pairBound zetaBound
    (Real.rpow_nonneg (norm_nonneg zeta) (-1 : ℝ))
    (mul_nonneg (Real.rpow_nonneg radiusPositive.le (-((d : ℝ) - 1)))
      (Real.rpow_nonneg radiusPositive.le (-((d : ℝ) - 2))))
  have combined :
      (epsilon ^ upsilon) ^ (-((d : ℝ) - 1)) *
          (epsilon ^ upsilon) ^ (-((d : ℝ) - 2)) *
          (2 * epsilon ^ (-(2 * upsilon))) =
        2 * epsilon ^ (upsilon * (-((d : ℝ) - 1)) +
          upsilon * (-((d : ℝ) - 2)) + (-(2 * upsilon))) := by
    calc
      _ = 2 * ((epsilon ^ upsilon) ^ (-((d : ℝ) - 1)) *
          (epsilon ^ upsilon) ^ (-((d : ℝ) - 2)) *
          epsilon ^ (-(2 * upsilon))) := by ring
      _ = _ := by simp only [← Real.rpow_mul he.le, ← Real.rpow_add he]
  have lossBound : -(1 / 3 : ℝ) ≤ upsilon * (-((d : ℝ) - 1)) +
      upsilon * (-((d : ℝ) - 2)) + (-(2 * upsilon)) := by
    nlinarith [hupsilon.1]
  exact (productBound.trans_eq combined).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge he heOne lossBound) (by norm_num))

/-- A uniform explicit threshold, chosen before the times and vectors,
absorbs any finite nonnegative scalar into the printed two-thirds loss.
The original epsilon^(d-1) prefactor then gives epsilon^upsilon. -/
theorem scalar_weight_le_two_thirds_and_prefactor_le_power {d : ℕ} (hd : 2 ≤ d)
    (K : ℝ) (hK : 0 ≤ K)
    {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall : epsilon ≤ (max 1 (2 * K)) ^ (-3 : ℝ))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / (6 * (d : ℝ)))
    (t1 t2 : ℝ) (v1 v3 : Velocity d) (zeta : Position d)
    (gapLower : epsilon ^ upsilon ≤ |t1 - t2|)
    (firstLower : epsilon ^ upsilon ≤ ‖v1 - v3‖)
    (zetaLower : (1 / 2 : ℝ) * epsilon ^ (2 * upsilon) ≤ ‖zeta‖) :
    let W := |t1 - t2| ^ (-((d : ℝ) - 1)) *
      ‖v1 - v3‖ ^ (-((d : ℝ) - 2)) * ‖zeta‖ ^ (-1 : ℝ)
    K * W ≤ epsilon ^ (-(2 / 3 : ℝ)) ∧
      epsilon ^ ((d : ℝ) - 1) * (K * W) ≤ epsilon ^ upsilon := by
  let M : ℝ := max 1 (2 * K)
  have oneLe : 1 ≤ M := le_max_left _ _
  have mPositive : 0 < M := zero_lt_one.trans_le oneLe
  have heOne : epsilon ≤ 1 := hsmall.trans
    (Real.rpow_le_one_of_one_le_of_nonpos oneLe (by norm_num))
  have constantBound : 2 * K ≤ epsilon ^ (-(1 / 3 : ℝ)) := by
    calc
      2 * K ≤ M := le_max_right _ _
      _ = (M ^ (-3 : ℝ)) ^ (-(1 / 3 : ℝ)) := by
        rw [← Real.rpow_mul mPositive.le]
        norm_num
      _ ≤ epsilon ^ (-(1 / 3 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos he hsmall (by norm_num)
  let W := |t1 - t2| ^ (-((d : ℝ) - 1)) *
    ‖v1 - v3‖ ^ (-((d : ℝ) - 2)) * ‖zeta‖ ^ (-1 : ℝ)
  change K * W ≤ epsilon ^ (-(2 / 3 : ℝ)) ∧
    epsilon ^ ((d : ℝ) - 1) * (K * W) ≤ epsilon ^ upsilon
  have thirdBound : W ≤ 2 * epsilon ^ (-(1 / 3 : ℝ)) :=
    weight_le_two_mul_third hd he heOne upsilon hupsilon t1 t2 v1 v3 zeta
      gapLower firstLower zetaLower
  have absorbed : K * W ≤ epsilon ^ (-(2 / 3 : ℝ)) := by
    calc
      K * W ≤ K * (2 * epsilon ^ (-(1 / 3 : ℝ))) :=
        mul_le_mul_of_nonneg_left thirdBound hK
      _ = (2 * K) * epsilon ^ (-(1 / 3 : ℝ)) := by ring
      _ ≤ epsilon ^ (-(1 / 3 : ℝ)) * epsilon ^ (-(1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_right constantBound (Real.rpow_nonneg he.le _)
      _ = epsilon ^ (-(2 / 3 : ℝ)) := by
        rw [← Real.rpow_add he]
        norm_num
  have dimension : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have denominatorPositive : 0 < 6 * (d : ℝ) := by linarith
  have scaledUpper : upsilon * (6 * (d : ℝ)) < 1 :=
    (lt_div_iff₀ denominatorPositive).mp hupsilon.2
  have dimensionScaled : 2 * upsilon ≤ (d : ℝ) * upsilon :=
    mul_le_mul_of_nonneg_right dimension hupsilon.1.le
  have upsilonSmall : upsilon < (1 / 3 : ℝ) := by nlinarith
  refine ⟨absorbed, ?_⟩
  calc
    epsilon ^ ((d : ℝ) - 1) * (K * W) ≤
        epsilon ^ ((d : ℝ) - 1) * epsilon ^ (-(2 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_left absorbed (Real.rpow_nonneg he.le _)
    _ = epsilon ^ (((d : ℝ) - 1) + (-(2 / 3 : ℝ))) :=
      (Real.rpow_add he _ _).symm
    _ ≤ epsilon ^ upsilon :=
      Real.rpow_le_rpow_of_exponent_ge he heOne (by linarith)

end

end Boltzmann.Molecule.OriginalCaseTwoWeightAbsorption
