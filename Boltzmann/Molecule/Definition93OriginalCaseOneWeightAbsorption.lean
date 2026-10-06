module

public import Boltzmann.Basic.PhaseSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The literal Case 1 time/velocity weight and its epsilon prefactor



Locked arXiv:2408.07818v3, Proposition 9.3(2), the final Case 1 paragraph
following (9.34), printed page 80. The three original separation bounds
control exactly the time-gap power and the two relative-velocity powers.
Their combined loss is at most epsilon^(-1/2); the original epsilon^(d-1)
prefactor then gives epsilon^upsilon throughout 0 < epsilon <= 1.

All exponents are real, with the actual natural spatial dimension cast
to the reals. No rounding, eventual-smallness threshold, logarithmic
absorber, arbitrary weight premise, or source identity is used. This is
the literal scalar estimate, not the full Case 1 integral or gain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalCaseOneWeightAbsorption

noncomputable section

/-- The exact weight in (9.34) has the stated half-power loss, and its
original epsilon prefactor absorbs that loss into the paper's gain. -/
theorem weight_le_half_and_prefactor_le_power {d : ℕ} (hd : 2 ≤ d)
    {epsilon : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / (6 * (d : ℝ)))
    (t1 t2 : ℝ) (v1 v7 v : Velocity d)
    (gapLower : epsilon ^ upsilon ≤ |t2 - t1|)
    (lastLower : epsilon ^ upsilon ≤ ‖v7 - v‖)
    (firstLower : epsilon ^ upsilon ≤ ‖v1 - v‖) :
    let W := |t2 - t1| ^ (-(d : ℝ)) *
      ‖v7 - v‖ ^ (-((d : ℝ) - 2)) * ‖v1 - v‖ ^ (-((d : ℝ) - 2))
    W ≤ epsilon ^ (-(1 / 2 : ℝ)) ∧
      epsilon ^ ((d : ℝ) - 1) * W ≤ epsilon ^ upsilon := by
  let W := |t2 - t1| ^ (-(d : ℝ)) *
    ‖v7 - v‖ ^ (-((d : ℝ) - 2)) * ‖v1 - v‖ ^ (-((d : ℝ) - 2))
  change W ≤ epsilon ^ (-(1 / 2 : ℝ)) ∧
    epsilon ^ ((d : ℝ) - 1) * W ≤ epsilon ^ upsilon
  have dimension : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have denominatorPositive : 0 < 6 * (d : ℝ) := by linarith
  have scaledUpper : upsilon * (6 * (d : ℝ)) < 1 :=
    (lt_div_iff₀ denominatorPositive).mp hupsilon.2
  have radiusPositive : 0 < epsilon ^ upsilon := Real.rpow_pos_of_pos he upsilon
  have timeExponent : -(d : ℝ) ≤ 0 := by linarith
  have velocityExponent : -((d : ℝ) - 2) ≤ 0 := by linarith
  have gapBound : |t2 - t1| ^ (-(d : ℝ)) ≤
      (epsilon ^ upsilon) ^ (-(d : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos radiusPositive gapLower timeExponent
  have lastBound : ‖v7 - v‖ ^ (-((d : ℝ) - 2)) ≤
      (epsilon ^ upsilon) ^ (-((d : ℝ) - 2)) :=
    Real.rpow_le_rpow_of_nonpos radiusPositive lastLower velocityExponent
  have firstBound : ‖v1 - v‖ ^ (-((d : ℝ) - 2)) ≤
      (epsilon ^ upsilon) ^ (-((d : ℝ) - 2)) :=
    Real.rpow_le_rpow_of_nonpos radiusPositive firstLower velocityExponent
  have pairBound := mul_le_mul gapBound lastBound
    (Real.rpow_nonneg (norm_nonneg (v7 - v)) (-((d : ℝ) - 2)))
    (Real.rpow_nonneg radiusPositive.le (-(d : ℝ)))
  have productBound : W ≤
      (epsilon ^ upsilon) ^ (-(d : ℝ)) *
        (epsilon ^ upsilon) ^ (-((d : ℝ) - 2)) *
        (epsilon ^ upsilon) ^ (-((d : ℝ) - 2)) :=
    mul_le_mul pairBound firstBound
      (Real.rpow_nonneg (norm_nonneg (v1 - v)) (-((d : ℝ) - 2)))
      (mul_nonneg (Real.rpow_nonneg radiusPositive.le (-(d : ℝ)))
        (Real.rpow_nonneg radiusPositive.le (-((d : ℝ) - 2))))
  have combined :
      (epsilon ^ upsilon) ^ (-(d : ℝ)) *
        (epsilon ^ upsilon) ^ (-((d : ℝ) - 2)) *
        (epsilon ^ upsilon) ^ (-((d : ℝ) - 2)) =
      epsilon ^ (upsilon * (-(d : ℝ)) +
        upsilon * (-((d : ℝ) - 2)) + upsilon * (-((d : ℝ) - 2))) := by
    simp only [← Real.rpow_mul he.le, ← Real.rpow_add he]
  have lossBound : -(1 / 2 : ℝ) ≤ upsilon * (-(d : ℝ)) +
      upsilon * (-((d : ℝ) - 2)) + upsilon * (-((d : ℝ) - 2)) := by
    nlinarith [hupsilon.1]
  have halfBound : W ≤ epsilon ^ (-(1 / 2 : ℝ)) := by
    calc
      W ≤ epsilon ^ (upsilon * (-(d : ℝ)) +
          upsilon * (-((d : ℝ) - 2)) + upsilon * (-((d : ℝ) - 2))) :=
        productBound.trans_eq combined
      _ ≤ epsilon ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge he heOne lossBound
  have dimensionScaled : 2 * upsilon ≤ (d : ℝ) * upsilon :=
    mul_le_mul_of_nonneg_right dimension hupsilon.1.le
  have upsilonSmall : upsilon < (1 / 2 : ℝ) := by nlinarith
  refine ⟨halfBound, ?_⟩
  calc
    epsilon ^ ((d : ℝ) - 1) * W ≤
        epsilon ^ ((d : ℝ) - 1) * epsilon ^ (-(1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left halfBound (Real.rpow_nonneg he.le _)
    _ = epsilon ^ (((d : ℝ) - 1) + (-(1 / 2 : ℝ))) :=
      (Real.rpow_add he _ _).symm
    _ ≤ epsilon ^ upsilon :=
      Real.rpow_le_rpow_of_exponent_ge he heOne (by linarith)

end

end Boltzmann.Molecule.OriginalCaseOneWeightAbsorption
