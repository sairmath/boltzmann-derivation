module

public import Boltzmann.HardSphere.AlexanderOneCollisionRealization
public import Boltzmann.HardSphere.AlexanderOneCollisionInverse

/-!
# Raw contact-root algebra, including the zero backward root

The explicit smaller-root and collision-branch formulas remain meaningful
when the selected contact is at time zero.  Such a state does not belong to
the existing strict positive-time branch domain.  This module identifies the
raw formulas directly from the actual oriented contact and strict incoming
coefficient, without a horizon or domain premise.

At an outgoing contact the raw reversed branch at time `t` is free transport
for `-t` of the actual reflected incoming configuration.  This is the boundary
identity needed to compare incoming and outgoing representatives of the same
ordinary collision class.  No trajectory, quotient openness, or branch-domain
membership is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Boltzmann.Kinetic
open scoped InnerProductSpace

/-- Actual strictly incoming contact determines the raw smaller root and
normal for every real contact time.  The speed and discriminant are strictly
positive, but no positive-root or horizon conclusion is inserted. -/
theorem oneCollision_rawData_of_strictContact
    {d N : ℕ} {epsilon s : ℝ} (hepsilon : 0 < epsilon)
    (Z : Boltzmann.Configuration d N) (i j : Fin N)
    (omega : Boltzmann.Velocity d)
    (contact : ContactAtNormal epsilon (freeTransport s (Z i)).1
      (freeTransport s (Z j)).1 omega)
    (incoming : collisionCoefficient (Z i).2 (Z j).2 omega < 0) :
    oneCollisionTime epsilon i j Z = s ∧ oneCollisionNormal epsilon i j Z = omega ∧
      0 < ‖oneCollisionRelativeVelocity i j Z‖ ^ 2 ∧
      0 < affineCollisionDiscriminant epsilon (oneCollisionRelativePosition i j Z)
        (oneCollisionRelativeVelocity i j Z) := by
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
      epsilon := by
    rw [hr, norm_smul, Real.norm_eq_abs, abs_of_pos hepsilon, contact.2, mul_one]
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
  exact ⟨htime, hn, hspeed, hdisc⟩

/-- Horizon-free identification of the raw branch with transport, the actual
ordered-pair reflection, and the remaining transport.  It holds even when the
contact time or either transport duration is zero or negative. -/
theorem oneCollisionBranch_raw_eq_of_strictContact
    {d N : ℕ} {epsilon s t : ℝ} (hepsilon : 0 < epsilon)
    (Z : Boltzmann.Configuration d N) (i j : Fin N) (hij : i ≠ j)
    (omega : Boltzmann.Velocity d)
    (contact : ContactAtNormal epsilon (freeTransport s (Z i)).1
      (freeTransport s (Z j)).1 omega)
    (incoming : collisionCoefficient (Z i).2 (Z j).2 omega < 0) :
    oneCollisionBranch epsilon t i j Z =
      configurationFreeTransport (t - s)
        (configurationCollisionUpdate (configurationFreeTransport s Z) i j omega) := by
  obtain ⟨htime, hnormal, _, _⟩ := oneCollision_rawData_of_strictContact hepsilon Z i j
    omega contact incoming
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

/-- An actual incoming contact at the initial configuration has raw time
exactly zero and its actual oriented normal, with nondegenerate root data. -/
theorem oneCollision_rawData_of_strictContact_zero
    {d N : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (Z : Boltzmann.Configuration d N) (i j : Fin N)
    (omega : Boltzmann.Velocity d)
    (contact : ContactAtNormal epsilon (Z i).1 (Z j).1 omega)
    (incoming : collisionCoefficient (Z i).2 (Z j).2 omega < 0) :
    oneCollisionTime epsilon i j Z = 0 ∧ oneCollisionNormal epsilon i j Z = omega ∧
      0 < ‖oneCollisionRelativeVelocity i j Z‖ ^ 2 ∧
      0 < affineCollisionDiscriminant epsilon (oneCollisionRelativePosition i j Z)
        (oneCollisionRelativeVelocity i j Z) := by
  exact oneCollision_rawData_of_strictContact hepsilon Z i j omega
    (by simpa only [freeTransport_zero] using contact) incoming

/-- The raw branch at an initial incoming contact reflects immediately and
then transports.  No membership in the strict positive-root domain follows. -/
theorem oneCollisionBranch_eq_of_strictContact_zero
    {d N : ℕ} {epsilon t : ℝ} (hepsilon : 0 < epsilon)
    (Z : Boltzmann.Configuration d N) (i j : Fin N) (hij : i ≠ j)
    (omega : Boltzmann.Velocity d)
    (contact : ContactAtNormal epsilon (Z i).1 (Z j).1 omega)
    (incoming : collisionCoefficient (Z i).2 (Z j).2 omega < 0) :
    oneCollisionBranch epsilon t i j Z =
      configurationFreeTransport t (configurationCollisionUpdate Z i j omega) := by
  have hzero : configurationFreeTransport 0 Z = Z := by
    funext k
    exact freeTransport_zero (Z k)
  simpa only [sub_zero, hzero] using
    (oneCollisionBranch_raw_eq_of_strictContact (s := 0) (t := t) hepsilon Z i j hij omega
      (by simpa only [freeTransport_zero] using contact) incoming)

/-- Velocity reversal conjugates actual configuration free transport by
negating its time, with no restriction on the real duration. -/
theorem reverseConfigurationVelocities_configurationFreeTransport
    {d N : ℕ} (t : ℝ) (Z : Boltzmann.Configuration d N) :
    reverseConfigurationVelocities (configurationFreeTransport t Z) =
      configurationFreeTransport (-t) (reverseConfigurationVelocities Z) := by
  funext k
  apply Prod.ext
  · simp [reverseConfigurationVelocities, configurationFreeTransport, freeTransport]
  · rfl

private theorem boundary_collisionCoefficient_neg_both
    {d : ℕ} (v w omega : Boltzmann.Velocity d) :
    collisionCoefficient (-v) (-w) omega = -collisionCoefficient v w omega := by
  unfold collisionCoefficient
  have h : -v - -w = -(v - w) := by module
  rw [h, inner_neg_left]

private theorem boundary_postVelocity_neg_both
    {d : ℕ} (v w omega : Boltzmann.Velocity d) :
    postVelocity (-v) (-w) omega = -postVelocity v w omega := by
  rw [postVelocity, boundary_collisionCoefficient_neg_both]
  unfold postVelocity
  module

private theorem boundary_postPartnerVelocity_neg_both
    {d : ℕ} (v w omega : Boltzmann.Velocity d) :
    postPartnerVelocity (-v) (-w) omega = -postPartnerVelocity v w omega := by
  rw [postPartnerVelocity, boundary_collisionCoefficient_neg_both]
  unfold postPartnerVelocity
  module

/-- Actual pair reflection commutes with velocity reversal for the same
ordered pair and spatial normal.  No contact or unit-normal premise is needed
for this algebraic commutation. -/
theorem reverseConfigurationVelocities_configurationCollisionUpdate
    {d N : ℕ} (Z : Boltzmann.Configuration d N) (i j : Fin N) (hij : i ≠ j)
    (omega : Boltzmann.Velocity d) :
    reverseConfigurationVelocities (configurationCollisionUpdate Z i j omega) =
      configurationCollisionUpdate (reverseConfigurationVelocities Z) i j omega := by
  funext k
  by_cases hki : k = i
  · subst k
    change ((configurationCollisionUpdate Z i j omega i).1,
      -(configurationCollisionUpdate Z i j omega i).2) = _
    rw [configurationCollisionUpdate_apply_first _ _ _ _ hij,
      configurationCollisionUpdate_apply_first _ _ _ _ hij]
    apply Prod.ext
    · rfl
    · exact (boundary_postVelocity_neg_both (Z i).2 (Z j).2 omega).symm
  · by_cases hkj : k = j
    · subst k
      change ((configurationCollisionUpdate Z i j omega j).1,
        -(configurationCollisionUpdate Z i j omega j).2) = _
      rw [configurationCollisionUpdate_apply_second,
        configurationCollisionUpdate_apply_second]
      apply Prod.ext
      · rfl
      · exact (boundary_postPartnerVelocity_neg_both (Z i).2 (Z j).2 omega).symm
    · change ((configurationCollisionUpdate Z i j omega k).1,
        -(configurationCollisionUpdate Z i j omega k).2) = _
      rw [configurationCollisionUpdate_apply_other _ _ _ _ _ hki hkj,
        configurationCollisionUpdate_apply_other _ _ _ _ _ hki hkj]
      rfl

/-- Reversing the velocities of a strict outgoing contact gives a raw
incoming root at exactly zero, preserving the ordered spatial normal. -/
theorem oneCollision_reversed_rawData_of_strictOutgoingContact
    {d N : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (Z : Boltzmann.Configuration d N) (i j : Fin N)
    (omega : Boltzmann.Velocity d)
    (contact : ContactAtNormal epsilon (Z i).1 (Z j).1 omega)
    (outgoing : 0 < collisionCoefficient (Z i).2 (Z j).2 omega) :
    oneCollisionTime epsilon i j (reverseConfigurationVelocities Z) = 0 ∧
      oneCollisionNormal epsilon i j (reverseConfigurationVelocities Z) = omega ∧
      0 < ‖oneCollisionRelativeVelocity i j (reverseConfigurationVelocities Z)‖ ^ 2 ∧
      0 < affineCollisionDiscriminant epsilon
        (oneCollisionRelativePosition i j (reverseConfigurationVelocities Z))
        (oneCollisionRelativeVelocity i j (reverseConfigurationVelocities Z)) := by
  apply oneCollision_rawData_of_strictContact_zero hepsilon
    (reverseConfigurationVelocities Z) i j omega contact
  change collisionCoefficient (-(Z i).2) (-(Z j).2) omega < 0
  rw [boundary_collisionCoefficient_neg_both]
  exact neg_neg_of_pos outgoing

/-- The raw inverse at an outgoing contact uses the genuine zero backward
collision: it first recovers the reflected incoming state, then transports
backward.  This is an algebraic boundary identity, not a strict-domain claim. -/
theorem oneCollisionInverse_eq_of_strictOutgoingContact
    {d N : ℕ} {epsilon t : ℝ} (hepsilon : 0 < epsilon)
    (Z : Boltzmann.Configuration d N) (i j : Fin N) (hij : i ≠ j)
    (omega : Boltzmann.Velocity d)
    (contact : ContactAtNormal epsilon (Z i).1 (Z j).1 omega)
    (outgoing : 0 < collisionCoefficient (Z i).2 (Z j).2 omega) :
    oneCollisionInverse epsilon t i j Z =
      configurationFreeTransport (-t) (configurationCollisionUpdate Z i j omega) := by
  have incoming : collisionCoefficient (reverseConfigurationVelocities Z i).2
      (reverseConfigurationVelocities Z j).2 omega < 0 := by
    change collisionCoefficient (-(Z i).2) (-(Z j).2) omega < 0
    rw [boundary_collisionCoefficient_neg_both]
    exact neg_neg_of_pos outgoing
  unfold oneCollisionInverse
  rw [oneCollisionBranch_eq_of_strictContact_zero hepsilon
      (reverseConfigurationVelocities Z) i j hij omega contact incoming,
    reverseConfigurationVelocities_configurationFreeTransport,
    reverseConfigurationVelocities_configurationCollisionUpdate _ _ _ hij,
    reverseConfigurationVelocities_involutive d N Z]

/-- The raw backward anchor agrees on an incoming contact and its reflected
outgoing representative, by the actual unit-normal reflection involution. -/
theorem oneCollisionInverse_collisionUpdate_of_strictIncomingContact
    {d N : ℕ} {epsilon t : ℝ} (hepsilon : 0 < epsilon)
    (Z : Boltzmann.Configuration d N) (i j : Fin N) (hij : i ≠ j)
    (omega : Boltzmann.Velocity d)
    (contact : ContactAtNormal epsilon (Z i).1 (Z j).1 omega)
    (incoming : collisionCoefficient (Z i).2 (Z j).2 omega < 0) :
    oneCollisionInverse epsilon t i j (configurationCollisionUpdate Z i j omega) =
      configurationFreeTransport (-t) Z := by
  have updatedContact : ContactAtNormal epsilon
      (configurationCollisionUpdate Z i j omega i).1
      (configurationCollisionUpdate Z i j omega j).1 omega := by
    rw [configurationCollisionUpdate_apply_first _ _ _ _ hij,
      configurationCollisionUpdate_apply_second]
    exact contact
  have outgoing : 0 < collisionCoefficient
      (configurationCollisionUpdate Z i j omega i).2
      (configurationCollisionUpdate Z i j omega j).2 omega := by
    rw [configurationCollisionUpdate_apply_first _ _ _ _ hij,
      configurationCollisionUpdate_apply_second]
    change 0 < collisionCoefficient (postVelocity (Z i).2 (Z j).2 omega)
      (postPartnerVelocity (Z i).2 (Z j).2 omega) omega
    rw [collisionCoefficient_post _ _ _ contact.2]
    exact neg_pos.mpr incoming
  rw [oneCollisionInverse_eq_of_strictOutgoingContact hepsilon
      (configurationCollisionUpdate Z i j omega) i j hij omega updatedContact outgoing,
    configurationCollisionUpdate_twice Z i j omega hij contact.2]

end Boltzmann.HardSphere
