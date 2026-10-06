module

public import Boltzmann.Estimates.Section14SurfaceDifferenceUniformBol

/-! # P14.5: absorb actual finite-tree diameter factors into one exponential constant -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical Kinetic
open scoped ENNReal
noncomputable section

/-- The explicit constant obtained from the actual tree estimate and the
finite radius-one input/gradient envelopes. Its only inputs are d,T,beta
and the common original input/gradient Bol bound. -/
def section14DiameterTreeConstant (d : ℕ) (T beta : ℝ) (R : ℝ≥0∞) : ℝ :=
  4 * (max 1 ((Nat.card {j : Fin d → ℤ // ‖latticePosition j‖ ≤ 2+2*((d : ℝ)+1)} : ℝ)*R.toReal)) ^ 2 *
    section14FirstLayerTreeConstant d T beta

/-- The original n atoms and n+1 input factors contribute only an
exponential constant per atom. Together with epsilon<=sqrt(epsilon)
this gives exactly the epsilon^(1/2) rate in (14.22). -/
theorem section14_diameter_prefactor_le_half_rate {n : ℕ} (positive : 0 < n)
    {epsilon K Q : ℝ} (epsilonNonnegative : 0 ≤ epsilon) (epsilonSmall : epsilon ≤ 1)
    (kNonnegative : 0 ≤ K) (qNonnegative : 0 ≤ Q) :
    ((n : ℝ)*epsilon) * K^n * ((n : ℝ)+1) * Q^(n+1) ≤
      Real.sqrt epsilon * (4*(max 1 Q)^2*K)^n := by
  have nBound : (n : ℝ)+1 ≤ (2 : ℝ)^n := by
    exact_mod_cast Nat.succ_le_of_lt n.lt_two_pow_self
  have polynomial : (n : ℝ)*((n : ℝ)+1) ≤ (4 : ℝ)^n := by
    have castNonnegative : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    have bound := mul_le_mul (show (n : ℝ) ≤ (2 : ℝ)^n by linarith) nBound
      (by positivity : 0 ≤ (n : ℝ)+1) (by positivity : (0 : ℝ) ≤ (2 : ℝ)^n)
    simpa only [← mul_pow, show (2 : ℝ)*2=4 by norm_num] using bound
  have amplitude : Q^(n+1) ≤ (max 1 Q)^(2*n) :=
    (pow_le_pow_left₀ qNonnegative (le_max_right 1 Q) _).trans
      (pow_le_pow_right₀ (le_max_left 1 Q) (by omega))
  have root : epsilon ≤ Real.sqrt epsilon := by
    have square := Real.sq_sqrt epsilonNonnegative
    have nonnegative := Real.sqrt_nonneg epsilon
    nlinarith [sq_nonneg (epsilon-Real.sqrt epsilon)]
  calc
    _ = epsilon * ((n : ℝ)*((n : ℝ)+1)) * Q^(n+1) * K^n := by ring
    _ ≤ Real.sqrt epsilon * (4 : ℝ)^n * (max 1 Q)^(2*n) * K^n := by gcongr
    _ = _ := by rw [pow_mul, mul_pow, mul_pow]; ring

end
end Boltzmann.Molecule
