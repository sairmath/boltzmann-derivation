module

public import Boltzmann.HardSphere.AlexanderOneCollision

/-!
# Nonnegative actual smaller roots at inward nonoverlapping states

Nonoverlap makes the constant term of the actual contact quadratic
nonnegative. With positive actual speed square this bounds the actual
discriminant by the square of the inward radial coefficient. Hence its
square root is at most the negative radial coefficient and the actual
smaller-root numerator is nonnegative.

The smaller root vanishes exactly at current geometric contact. The
forward implication uses the already proved contact quadratic; the
reverse implication uses its actual discriminant and the inward sign.
The diameter need only be nonnegative, and the discriminant need only be
nonnegative. No positive-root, horizon, chronology-domain, physical-path,
nonoverlap-certificate or nonzero-discriminant premise is assumed.

The configuration wrapper retains the literal ordered relative position
and velocity and the actual distance contact carrier. It may be applied
at any configuration, including an actual velocity-reversed input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open scoped InnerProductSpace

/-- At an inward nonoverlapping affine state, the actual smaller root
is nonnegative and is zero exactly when the current positions are at
contact. Weak discriminant nonnegativity is sufficient; there is no
root-time or observation-horizon assumption. -/
theorem affineFirstCollisionTime_nonneg_and_eq_zero_iff {d : ℕ}
    (ε : ℝ) (r u : Boltzmann.Position d)
    (hε : 0 ≤ ε) (separated : ε ≤ ‖r‖)
    (speed_pos : 0 < ‖u‖ ^ 2)
    (disc_nonneg : 0 ≤ affineCollisionDiscriminant ε r u)
    (inward : ⟪r, u⟫_ℝ < 0) :
    0 ≤ affineFirstCollisionTime ε r u ∧
      (affineFirstCollisionTime ε r u = 0 ↔ ‖r‖ = ε) := by
  have radiusSquare : ε ^ 2 ≤ ‖r‖ ^ 2 :=
    (sq_le_sq₀ hε (norm_nonneg r)).mpr separated
  have product : 0 ≤ ‖u‖ ^ 2 * (‖r‖ ^ 2 - ε ^ 2) :=
    mul_nonneg speed_pos.le (sub_nonneg.mpr radiusSquare)
  have discUpper : affineCollisionDiscriminant ε r u ≤ ⟪r, u⟫_ℝ ^ 2 := by
    unfold affineCollisionDiscriminant
    linarith only [product]
  have rootSquare : (Real.sqrt (affineCollisionDiscriminant ε r u)) ^ 2 =
      affineCollisionDiscriminant ε r u := Real.sq_sqrt disc_nonneg
  have sqrtUpper : Real.sqrt (affineCollisionDiscriminant ε r u) ≤ -⟪r, u⟫_ℝ := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (neg_nonneg.mpr inward.le)).mp
    simpa only [rootSquare, neg_sq] using discUpper
  constructor
  · change 0 ≤ (-⟪r, u⟫_ℝ - Real.sqrt (affineCollisionDiscriminant ε r u)) / ‖u‖ ^ 2
    exact div_nonneg (sub_nonneg.mpr sqrtUpper) speed_pos.le
  · constructor
    · intro zero
      have quadratic := affineFirstCollisionTime_quadratic ε r u speed_pos disc_nonneg
      rw [zero] at quadratic
      have sameSquare : ‖r‖ ^ 2 = ε ^ 2 := by nlinarith only [quadratic]
      exact (sq_eq_sq₀ (norm_nonneg r) hε).mp sameSquare
    · intro contact
      have discriminant : affineCollisionDiscriminant ε r u = ⟪r, u⟫_ℝ ^ 2 := by
        unfold affineCollisionDiscriminant
        rw [contact]
        ring
      unfold affineFirstCollisionTime
      rw [discriminant, Real.sqrt_sq_eq_abs, abs_of_neg inward]
      simp

/-- Configuration-level form for the actual selected-pair smaller root.
The source and conclusion use the genuine current distance, relative
position, relative velocity and discriminant of these same labeled phase
points. No substitute root, contact carrier or chronology domain occurs. -/
theorem oneCollisionTime_nonneg_and_eq_zero_iff {d N : ℕ}
    (ε : ℝ) (i j : Fin N) (Z : Boltzmann.Configuration d N)
    (hε : 0 ≤ ε) (separated : ε ≤ dist (Z i).1 (Z j).1)
    (speed_pos : 0 < ‖oneCollisionRelativeVelocity i j Z‖ ^ 2)
    (disc_nonneg : 0 ≤ affineCollisionDiscriminant ε (oneCollisionRelativePosition i j Z)
      (oneCollisionRelativeVelocity i j Z))
    (inward : ⟪oneCollisionRelativePosition i j Z,
      oneCollisionRelativeVelocity i j Z⟫_ℝ < 0) :
    0 ≤ oneCollisionTime ε i j Z ∧
      (oneCollisionTime ε i j Z = 0 ↔ dist (Z i).1 (Z j).1 = ε) := by
  have separated' : ε ≤ ‖oneCollisionRelativePosition i j Z‖ := by
    simpa only [oneCollisionRelativePosition, dist_eq_norm] using separated
  simpa only [oneCollisionTime, oneCollisionRelativePosition, dist_eq_norm] using
    affineFirstCollisionTime_nonneg_and_eq_zero_iff ε
      (oneCollisionRelativePosition i j Z) (oneCollisionRelativeVelocity i j Z)
      hε separated' speed_pos disc_nonneg inward

end Boltzmann.HardSphere
