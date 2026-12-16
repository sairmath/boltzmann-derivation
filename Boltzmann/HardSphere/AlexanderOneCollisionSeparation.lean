module

public import Boltzmann.HardSphere.AlexanderOneCollisionRealization

/-!
# Strict selected-pair separation around the genuine smaller root

The existing `contact_separation_along_freeTransport` gives non-strict
separation for a nonnegative outgoing coefficient. The results here retain
the exact norm-square identity and use strict signed radial travel. They
cover both the whole incoming flight before the smaller contact root and
every positive time after the actual elastic update. They do not assert
anything about other particle pairs or certify a globally extended path.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Boltzmann.Kinetic
open scoped InnerProductSpace

/-- The exact squared distance of a contacting pair along its actual
free transport, retaining the oriented normal and relative velocity. -/
theorem contact_freeTransport_dist_sq {d : ℕ} {ε : ℝ}
    (z w : Boltzmann.PhasePoint d) (ω : Boltzmann.Velocity d)
    (contact : ContactAtNormal ε z.1 w.1 ω) (s : ℝ) :
    (dist (freeTransport s z).1 (freeTransport s w).1) ^ 2 =
      ε ^ 2 + 2 * ε * s * collisionCoefficient z.2 w.2 ω +
        s ^ 2 * ‖z.2 - w.2‖ ^ 2 := by
  have relative : (z.1 + s • z.2) - (w.1 + s • w.2) =
      ε • ω + s • (z.2 - w.2) := by
    rw [← contact.1]
    module
  change ‖(z.1 + s • z.2) - (w.1 + s • w.2)‖ ^ 2 = _
  rw [relative, norm_add_sq_real, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
    contact.2, real_inner_smul_left, real_inner_smul_right,
    ← real_inner_comm ω (z.2 - w.2)]
  unfold collisionCoefficient
  ring

/-- Strict signed radial travel makes the actual distance strictly larger
than the diameter. Positive time with strictly outgoing coefficient and
negative time with strictly incoming coefficient are both covered. -/
theorem contact_strict_separation_along_freeTransport {d : ℕ} {ε : ℝ}
    (hε : 0 < ε) (z w : Boltzmann.PhasePoint d) (ω : Boltzmann.Velocity d)
    (contact : ContactAtNormal ε z.1 w.1 ω) (s : ℝ)
    (radialTravel : 0 < s * collisionCoefficient z.2 w.2 ω) :
    ε < dist (freeTransport s z).1 (freeTransport s w).1 := by
  have cross : 0 < 2 * ε * s * collisionCoefficient z.2 w.2 ω := by
    have positive := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hε) radialTravel
    nlinarith
  have quadratic : 0 ≤ s ^ 2 * ‖z.2 - w.2‖ ^ 2 :=
    mul_nonneg (sq_nonneg s) (sq_nonneg _)
  have squared : ε ^ 2 < (dist (freeTransport s z).1 (freeTransport s w).1) ^ 2 := by
    rw [contact_freeTransport_dist_sq z w ω contact s]
    linarith
  exact (sq_lt_sq₀ hε.le (dist_nonneg)).mp squared

/-- Every real time strictly before the selected smaller contact root has
strict selected-pair separation. The actual contact root, its oriented
normal and strict incoming coefficient are derived from the root domain. -/
theorem oneCollisionDomain_selected_separated_before
    {d N : ℕ} {ε T : ℝ} (hε : 0 < ε) (i j : Fin N)
    (Z : Boltzmann.Configuration d N) (hZ : Z ∈ oneCollisionDomain ε T i j)
    (s : ℝ) (before : s < oneCollisionTime ε i j Z) :
    ε < dist (configurationFreeTransport s Z i).1
      (configurationFreeTransport s Z j).1 := by
  let τ := oneCollisionTime ε i j Z
  let ω := oneCollisionNormal ε i j Z
  have event := oneCollisionDomain_precollisional hε i j Z hZ
  have incoming : collisionCoefficient (freeTransport τ (Z i)).2
      (freeTransport τ (Z j)).2 ω < 0 := event.2
  have radialTravel : 0 < (s - τ) * collisionCoefficient
      (freeTransport τ (Z i)).2 (freeTransport τ (Z j)).2 ω :=
    mul_pos_of_neg_of_neg (sub_neg.mpr before) incoming
  have separated := contact_strict_separation_along_freeTransport hε
    (freeTransport τ (Z i)) (freeTransport τ (Z j)) ω event.1.1 (s - τ)
    radialTravel
  simpa only [← freeTransport_add, sub_add_cancel, configurationFreeTransport] using separated

/-- Every positive real time after the selected contact is strictly
separated along the selected pair's actual elastic-update flight. The
outgoing sign follows from reflection of the genuine strict incoming sign;
it is not supplied as an extra branch premise. -/
theorem oneCollisionDomain_selected_separated_after
    {d N : ℕ} {ε T : ℝ} (hε : 0 < ε) (i j : Fin N) (hij : i ≠ j)
    (Z : Boltzmann.Configuration d N) (hZ : Z ∈ oneCollisionDomain ε T i j)
    (s : ℝ) (positive : 0 < s) :
    let W := configurationCollisionUpdate
      (configurationFreeTransport (oneCollisionTime ε i j Z) Z) i j
      (oneCollisionNormal ε i j Z)
    ε < dist (configurationFreeTransport s W i).1
      (configurationFreeTransport s W j).1 := by
  let τ := oneCollisionTime ε i j Z
  let ω := oneCollisionNormal ε i j Z
  let W := configurationCollisionUpdate (configurationFreeTransport τ Z) i j ω
  have event := oneCollisionDomain_precollisional hε i j Z hZ
  have first : W i = (phaseCollisionMap (freeTransport τ (Z i))
      (freeTransport τ (Z j)) ω).1 :=
    configurationCollisionUpdate_apply_first _ i j ω hij
  have second : W j = (phaseCollisionMap (freeTransport τ (Z i))
      (freeTransport τ (Z j)) ω).2 :=
    configurationCollisionUpdate_apply_second _ i j ω
  have contact : ContactAtNormal ε (W i).1 (W j).1 ω := by
    rw [first, second]
    exact event.1.1
  have outgoing : 0 < collisionCoefficient (W i).2 (W j).2 ω := by
    rw [first, second]
    change 0 < collisionCoefficient (postVelocity (Z i).2 (Z j).2 ω)
      (postPartnerVelocity (Z i).2 (Z j).2 ω) ω
    rw [collisionCoefficient_post _ _ _ event.1.1.2]
    exact neg_pos.mpr event.2
  exact contact_strict_separation_along_freeTransport hε (W i) (W j) ω contact s
    (mul_pos positive outgoing)

end Boltzmann.HardSphere
