module

public import Boltzmann.HardSphere.AlexanderOneCollision
public import Boltzmann.HardSphere.AlexanderExceptionalSet
public import Boltzmann.HardSphere.CollisionQuotient

/-!
# Realizing a selected physical contact by the actual smooth branch

The geometric event-selection arguments produce a time and oriented contact.
This module identifies those data with the explicit smaller-root formula and
therefore with the actual local branch used in the null-set proof. The
identity keeps the free-flight interval on each side of the event explicit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Boltzmann.Kinetic
open scoped InnerProductSpace

/-- An actual strict incoming contact determines the branch time and normal
exactly, not merely the cardinality or existence of its event carrier. -/
theorem oneCollision_data_of_strictContact
    {d N : ℕ} {epsilon s t : ℝ} (hepsilon : 0 < epsilon)
    (Z : Boltzmann.Configuration d N) (i j : Fin N)
    (omega : Boltzmann.Velocity d)
    (contact : ContactAtNormal epsilon (freeTransport s (Z i)).1
      (freeTransport s (Z j)).1 omega)
    (incoming : collisionCoefficient (Z i).2 (Z j).2 omega < 0)
    (hs : 0 < s) (hst : s < t) :
    oneCollisionTime epsilon i j Z = s ∧ oneCollisionNormal epsilon i j Z = omega ∧
      Z ∈ oneCollisionDomain epsilon t i j := by
  have hr : oneCollisionRelativePosition i j Z + s • oneCollisionRelativeVelocity i j Z =
      epsilon • omega := by
    have hc := contact.1
    change ((Z i).1 + s • (Z i).2) - ((Z j).1 + s • (Z j).2) = _ at hc
    unfold oneCollisionRelativePosition oneCollisionRelativeVelocity
    calc
      (Z i).1 - (Z j).1 + s • ((Z i).2 - (Z j).2) =
        ((Z i).1 + s • (Z i).2) - ((Z j).1 + s • (Z j).2) := by module
      _ = epsilon • omega := hc
  have hu : oneCollisionRelativeVelocity i j Z ≠ 0 := by
    intro h
    have hzero : collisionCoefficient (Z i).2 (Z j).2 omega = 0 := by
      change inner ℝ (oneCollisionRelativeVelocity i j Z) omega = 0
      rw [h, inner_zero_left]
    linarith
  have hspeed : 0 < ‖oneCollisionRelativeVelocity i j Z‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hc : ‖oneCollisionRelativePosition i j Z + s • oneCollisionRelativeVelocity i j Z‖ =
      epsilon := by rw [hr, norm_smul, Real.norm_eq_abs, abs_of_pos hepsilon, contact.2, mul_one]
  have hi : inner ℝ (oneCollisionRelativeVelocity i j Z)
      (oneCollisionRelativePosition i j Z + s • oneCollisionRelativeVelocity i j Z) < 0 := by
    rw [hr, real_inner_smul_right]
    exact mul_neg_of_pos_of_neg hepsilon incoming
  obtain ⟨htime, hdisc⟩ := affineFirstCollisionTime_eq_of_strictContact epsilon s
    (oneCollisionRelativePosition i j Z) (oneCollisionRelativeVelocity i j Z) hspeed hc hi
  have hn : oneCollisionNormal epsilon i j Z = omega := by
    change epsilon⁻¹ • (oneCollisionRelativePosition i j Z +
      affineFirstCollisionTime epsilon (oneCollisionRelativePosition i j Z)
        (oneCollisionRelativeVelocity i j Z) • oneCollisionRelativeVelocity i j Z) = omega
    rw [htime, hr, smul_smul, inv_mul_cancel₀ hepsilon.ne', one_smul]
  exact ⟨htime, hn, hspeed, hdisc, by simpa only [oneCollisionTime, htime] using hs,
    by simpa only [oneCollisionTime, htime] using hst⟩

/-- The selected-contact branch is exactly free flight, the project's
genuine two-particle collision update, then the remaining free flight. -/
theorem oneCollisionBranch_eq_of_strictContact
    {d N : ℕ} {epsilon s t : ℝ} (hepsilon : 0 < epsilon)
    (Z : Boltzmann.Configuration d N) (i j : Fin N) (hij : i ≠ j)
    (omega : Boltzmann.Velocity d)
    (contact : ContactAtNormal epsilon (freeTransport s (Z i)).1
      (freeTransport s (Z j)).1 omega)
    (incoming : collisionCoefficient (Z i).2 (Z j).2 omega < 0)
    (hs : 0 < s) (hst : s < t) :
    oneCollisionBranch epsilon t i j Z =
      configurationFreeTransport (t - s)
        (configurationCollisionUpdate (configurationFreeTransport s Z) i j omega) := by
  obtain ⟨htime, hnormal, _⟩ := oneCollision_data_of_strictContact hepsilon Z i j omega
    contact incoming hs hst
  funext k
  by_cases hki : k = i
  · subst k
    rw [oneCollisionBranch_first, htime, hnormal]
    simp only [configurationFreeTransport, configurationCollisionUpdate_apply_first _ _ _ _ hij]
  · by_cases hkj : k = j
    · subst k
      rw [oneCollisionBranch_second _ _ _ _ hij, htime, hnormal]
      simp only [configurationFreeTransport, configurationCollisionUpdate_apply_second]
    · rw [oneCollisionBranch_other _ _ _ _ _ hki hkj]
      change freeTransport t (Z k) = freeTransport (t - s)
        (configurationCollisionUpdate (configurationFreeTransport s Z) i j omega k)
      rw [configurationCollisionUpdate_apply_other _ _ _ _ _ hki hkj]
      simp only [configurationFreeTransport, freeTransport]
      apply Prod.ext
      · dsimp
        module
      · rfl

end Boltzmann.HardSphere
