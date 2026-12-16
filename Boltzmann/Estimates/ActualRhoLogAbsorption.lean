module

public import Boltzmann.Estimates.ProjectedClockLogLoss

/-!
# Scalar absorption of the actual feedback and crossing losses

Locked arXiv:2408.07818v3, printed90--94, equation(9.85) and the
residual factors in the multilayer proof. The speed cutoff is L^Cv,
the deletion and crossing counts are each at most rho, and a fixed
crossing coefficient G is at most L at the chosen threshold.

The conclusion absorbs these two factors and the existing omitted-clock
loss into one real power of L. Both Cv and K remain arbitrary real
numbers; no rounding or nonnegativity restriction on either is needed.
The counts may be zero, and G may be zero. Substitution L=|log epsilon|,
the actual structural budgets and the uniform threshold is separate.
No molecule, source law, clock-volume bound or full Proposition9.8
conclusion is assumed or asserted here.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualRhoLogAbsorption

/-- The exact residual speed, crossing and omitted-coordinate losses
fit the paper's rho-plus-omissions exponent at an explicit threshold. -/
theorem residual_product_le_rho_omission_rpow
    (L Cv K G : ℝ) (R q rho k : ℕ)
    (large : 3 ≤ L) (gNonnegative : 0 ≤ G) (gBound : G ≤ L)
    (removedBound : R ≤ rho) (crossingBound : q ≤ rho) :
    (1 + 2 * L ^ Cv) ^ R * G ^ q * L ^ ((K + 1) * (k : ℝ)) ≤
      L ^ (max (max 0 Cv + 2) (K + 1) * ((rho : ℝ) + (k : ℝ))) := by
  have oneLeL : 1 ≤ L := by linarith
  have lPositive : 0 < L := by linarith
  have exponentNonnegative : 0 ≤ max 0 Cv := le_max_left _ _
  have powerOne : 1 ≤ L ^ (max 0 Cv) :=
    Real.one_le_rpow oneLeL exponentNonnegative
  have speedPower : L ^ Cv ≤ L ^ (max 0 Cv) :=
    Real.rpow_le_rpow_of_exponent_le oneLeL (le_max_right _ _)
  have speedBound : 1 + 2 * L ^ Cv ≤ L ^ (max 0 Cv + 1) := by
    calc
      _ ≤ 3 * L ^ (max 0 Cv) := by linarith
      _ ≤ L ^ (max 0 Cv) * L := by nlinarith
      _ = _ := (Real.rpow_add_one lPositive.ne' (max 0 Cv)).symm
  have speedNonnegative : 0 ≤ 1 + 2 * L ^ Cv := by
    have := Real.rpow_nonneg lPositive.le Cv
    linarith
  have speedPowers : (1 + 2 * L ^ Cv) ^ R ≤ (L ^ (max 0 Cv + 1)) ^ R :=
    pow_le_pow_left₀ speedNonnegative speedBound R
  have crossingPowers : G ^ q ≤ L ^ q :=
    pow_le_pow_left₀ gNonnegative gBound q
  have firstFactors :
      (1 + 2 * L ^ Cv) ^ R * G ^ q ≤
        L ^ ((max 0 Cv + 1) * (R : ℝ) + (q : ℝ)) := by
    calc
      _ ≤ (L ^ (max 0 Cv + 1)) ^ R * L ^ q :=
        mul_le_mul speedPowers crossingPowers (pow_nonneg gNonnegative q)
          (pow_nonneg (Real.rpow_nonneg lPositive.le _) R)
      _ = _ := by
        rw [← Real.rpow_mul_natCast lPositive.le (max 0 Cv + 1) R,
          ← Real.rpow_natCast L q, ← Real.rpow_add lPositive]
  have removedReal : (R : ℝ) ≤ (rho : ℝ) := by exact_mod_cast removedBound
  have crossingReal : (q : ℝ) ≤ (rho : ℝ) := by exact_mod_cast crossingBound
  have removedLoss : (max 0 Cv + 1) * (R : ℝ) ≤
      (max 0 Cv + 1) * (rho : ℝ) :=
    mul_le_mul_of_nonneg_left removedReal (by linarith)
  have combinedLoss : (max 0 Cv + 1) * (R : ℝ) + (q : ℝ) ≤
      (max 0 Cv + 2) * (rho : ℝ) := by nlinarith
  have rhoLoss : (max 0 Cv + 2) * (rho : ℝ) ≤
      max (max 0 Cv + 2) (K + 1) * (rho : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg rho)
  have omittedLoss : (K + 1) * (k : ℝ) ≤
      max (max 0 Cv + 2) (K + 1) * (k : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg k)
  have exponentBound :
      ((max 0 Cv + 1) * (R : ℝ) + (q : ℝ)) + (K + 1) * (k : ℝ) ≤
        max (max 0 Cv + 2) (K + 1) * ((rho : ℝ) + (k : ℝ)) := by
    calc
      _ ≤ max (max 0 Cv + 2) (K + 1) * (rho : ℝ) +
          max (max 0 Cv + 2) (K + 1) * (k : ℝ) :=
        add_le_add (combinedLoss.trans rhoLoss) omittedLoss
      _ = _ := (mul_add _ _ _).symm
  calc
    _ ≤ L ^ ((max 0 Cv + 1) * (R : ℝ) + (q : ℝ)) *
        L ^ ((K + 1) * (k : ℝ)) :=
      mul_le_mul_of_nonneg_right firstFactors (Real.rpow_nonneg lPositive.le _)
    _ = L ^ (((max 0 Cv + 1) * (R : ℝ) + (q : ℝ)) +
        (K + 1) * (k : ℝ)) := (Real.rpow_add lPositive _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le oneLeL exponentBound

end Boltzmann.Molecule.ActualRhoLogAbsorption
