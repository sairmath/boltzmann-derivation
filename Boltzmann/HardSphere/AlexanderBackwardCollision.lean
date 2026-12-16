module

public import Boltzmann.HardSphere.BFKRawTrajectoryExtraction
public import Boltzmann.HardSphere.AlexanderOneCollisionInverse
public import Boltzmann.HardSphere.AlexanderExceptionalSet
public import Boltzmann.HardSphere.CollisionQuotient

/-!
# Backward reconstruction of one actual last collision

The source path is used with its actual clock. An open collision-free gap
`(a,T)` may start at a zero-time collision and may end at another collision:
the observation at `T` is the incoming value, not a prematurely reflected
state. The backward contact search uses only the specified actual pair;
it is not a claim that the globally time-reversed path obeys E-dynamics.
Initial overlaps and unrelated outward contacts are not excluded.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Boltzmann.Kinetic
open scoped NNReal InnerProductSpace

private theorem backwardFreeTransport_eq_collisionUpdate
    {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N}
    (admissible : AdmissibleTrajectory ε γ) (flight : FreeFlightTrajectory ε γ)
    {a T : ℝ≥0} (gap : CollisionFreeInterval ε γ a T)
    {i j : Fin N} {ω : Boltzmann.Velocity d}
    (collision : CollisionAtPair ε γ a i j ω) :
    configurationFreeTransport ((a : ℝ) - (T : ℝ)) (γ T) =
      configurationCollisionUpdate (γ a) i j ω := by
  have hx := BFK.rawPositionVector_gap_flight admissible flight gap
  have hv := BFK.rawVelocityVector_next_eq_collision admissible flight gap collision
  have hvel (k : Fin N) :
      (γ T k).2 = (configurationCollisionUpdate (γ a) i j ω k).2 := by
    have he := congrArg (fun v : BFK.Configuration N d => v k) hv
    by_cases hki : k = i
    · subst k
      rw [configurationCollisionUpdate_apply_first _ _ _ _ collision.precollisional.1]
      simpa [BFK.rawVelocityVector, BFK.configurationCollision, trajectoryVelocity,
        phaseCollisionMap, Boltzmann.velocity] using he
    · by_cases hkj : k = j
      · subst k
        rw [configurationCollisionUpdate_apply_second]
        simpa [BFK.rawVelocityVector, BFK.configurationCollision, trajectoryVelocity,
          phaseCollisionMap, Boltzmann.velocity, hki] using he
      · rw [configurationCollisionUpdate_apply_other _ _ _ _ _ hki hkj]
        simpa [BFK.rawVelocityVector, BFK.configurationCollision, trajectoryVelocity,
          Boltzmann.velocity, hki, hkj] using he
  funext k
  have hposition := congrArg (fun x : BFK.Configuration N d => x k) hx
  change (γ T k).1 = (γ a k).1 + ((T : ℝ) - (a : ℝ)) • (γ T k).2 at hposition
  apply Prod.ext
  · change (γ T k).1 + ((a : ℝ) - (T : ℝ)) • (γ T k).2 = _
    rw [show (configurationCollisionUpdate (γ a) i j ω k).1 = (γ a k).1 from
      position_configurationCollisionUpdate _ _ _ _ _ collision.precollisional.1,
      hposition]
    module
  · exact hvel k

/-- The genuine last collision is recovered from its pair and the incoming
observation state. The source time `a` may be zero, and the observation
`T` may itself be a collision; only the open gap is event-free. No global
time-reversed governing rule or nonoverlap assumption is required. -/
theorem collisionAtPair_backward_data
    {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N}
    (hε : 0 < ε) (admissible : AdmissibleTrajectory ε γ)
    (flight : FreeFlightTrajectory ε γ)
    {a T : ℝ≥0} (gap : CollisionFreeInterval ε γ a T)
    {i j : Fin N} {ω : Boltzmann.Velocity d}
    (collision : CollisionAtPair ε γ a i j ω) :
    let R := reverseConfigurationVelocities (γ T)
    oneCollisionTime ε i j R = (T : ℝ) - (a : ℝ) ∧
      oneCollisionNormal ε i j R = ω ∧
      configurationCollisionUpdate
        (configurationFreeTransport (-oneCollisionTime ε i j R) (γ T)) i j ω = γ a := by
  let R := reverseConfigurationVelocities (γ T)
  let r := oneCollisionRelativePosition i j R
  let u := oneCollisionRelativeVelocity i j R
  let δ : ℝ := (T : ℝ) - (a : ℝ)
  have hback := backwardFreeTransport_eq_collisionUpdate admissible flight gap collision
  have hfirst := congrArg (fun Z : Boltzmann.Configuration d N => Z i) hback
  have hsecond := congrArg (fun Z : Boltzmann.Configuration d N => Z j) hback
  rw [configurationCollisionUpdate_apply_first _ _ _ _ collision.precollisional.1] at hfirst
  rw [configurationCollisionUpdate_apply_second] at hsecond
  have hxi : (γ T i).1 - δ • (γ T i).2 = (γ a i).1 := by
    have he : (γ T i).1 + ((a : ℝ) - (T : ℝ)) • (γ T i).2 = (γ a i).1 :=
      congrArg Prod.fst hfirst
    calc
      (γ T i).1 - δ • (γ T i).2 =
          (γ T i).1 + ((a : ℝ) - (T : ℝ)) • (γ T i).2 := by dsimp [δ]; module
      _ = (γ a i).1 := he
  have hxj : (γ T j).1 - δ • (γ T j).2 = (γ a j).1 := by
    have he : (γ T j).1 + ((a : ℝ) - (T : ℝ)) • (γ T j).2 = (γ a j).1 :=
      congrArg Prod.fst hsecond
    calc
      (γ T j).1 - δ • (γ T j).2 =
          (γ T j).1 + ((a : ℝ) - (T : ℝ)) • (γ T j).2 := by dsimp [δ]; module
      _ = (γ a j).1 := he
  have hvi : (γ T i).2 = postVelocity (γ a i).2 (γ a j).2 ω := congrArg Prod.snd hfirst
  have hvj : (γ T j).2 = postPartnerVelocity (γ a i).2 (γ a j).2 ω := congrArg Prod.snd hsecond
  have hreturn : r + δ • u = ε • ω := by
    have he : r + δ • u = (γ a i).1 - (γ a j).1 := by
      dsimp [r, u, R, oneCollisionRelativePosition, oneCollisionRelativeVelocity,
        reverseConfigurationVelocities]
      rw [← hxi, ← hxj]
      module
    exact he.trans collision.precollisional.2.1.1
  have hcoefficient : ⟪u, ω⟫_ℝ =
      collisionCoefficient (γ a i).2 (γ a j).2 ω := by
    change ⟪-(γ T i).2 - -(γ T j).2, ω⟫_ℝ = _
    rw [hvi, hvj]
    have he : -postVelocity (γ a i).2 (γ a j).2 ω -
        -postPartnerVelocity (γ a i).2 (γ a j).2 ω =
        -(postVelocity (γ a i).2 (γ a j).2 ω -
          postPartnerVelocity (γ a i).2 (γ a j).2 ω) := by module
    rw [he, inner_neg_left]
    exact neg_eq_iff_eq_neg.mpr
      (collisionCoefficient_post _ _ _ collision.precollisional.2.1.2)
  have hradial : ⟪u, r + δ • u⟫_ℝ < 0 := by
    rw [hreturn, real_inner_smul_right, hcoefficient]
    exact mul_neg_of_pos_of_neg hε
      (collisionCoefficient_lt_zero_of_collisionAtPair admissible collision)
  have hspeed : 0 < ‖u‖ ^ 2 := by
    have hu : u ≠ 0 := by
      intro hz
      simp only [hz, inner_zero_left] at hradial
      exact (lt_irrefl 0) hradial
    exact sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hcontact : ‖r + δ • u‖ = ε := by
    rw [hreturn, norm_smul, collision.precollisional.2.1.2, mul_one,
      Real.norm_eq_abs, abs_of_pos hε]
  have htime : oneCollisionTime ε i j R = δ :=
    (affineFirstCollisionTime_eq_of_strictContact ε δ r u hspeed hcontact hradial).1
  have hnormal : oneCollisionNormal ε i j R = ω := by
    change ε⁻¹ • (r + oneCollisionTime ε i j R • u) = ω
    rw [htime, hreturn, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
  refine ⟨htime, hnormal, ?_⟩
  rw [htime]
  have hneg : -δ = (a : ℝ) - (T : ℝ) := by dsimp [δ]; ring
  rw [hneg, hback]
  exact configurationCollisionUpdate_twice _ _ _ _ collision.precollisional.1
    collision.precollisional.2.1.2

/-- Reversing the labels recovers the opposite oriented normal and the
same actual incoming state. This is the unordered-pair compatibility of
the local reconstruction, not a second independent collision. -/
theorem collisionAtPair_backward_data_swap
    {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N}
    (hε : 0 < ε) (admissible : AdmissibleTrajectory ε γ)
    (flight : FreeFlightTrajectory ε γ)
    {a T : ℝ≥0} (gap : CollisionFreeInterval ε γ a T)
    {i j : Fin N} {ω : Boltzmann.Velocity d}
    (collision : CollisionAtPair ε γ a i j ω) :
    let R := reverseConfigurationVelocities (γ T)
    oneCollisionTime ε j i R = (T : ℝ) - (a : ℝ) ∧
      oneCollisionNormal ε j i R = -ω ∧
      configurationCollisionUpdate
        (configurationFreeTransport (-oneCollisionTime ε j i R) (γ T)) j i (-ω) = γ a :=
  collisionAtPair_backward_data hε admissible flight gap collision.swap

/-- Apply the raw reconstruction to an actual Definition 3.15 certificate.
Its source dimension and positive-diameter fields are retained; the
pointwise dynamics supplies the exact integrated free-flight law. -/
theorem ModifiedDynamicsCertificate.backwardCollisionData
    {d N : ℕ} {ε : ℝ} {Pro : ModifiedGoverningProperty d N ε}
    {Z : Boltzmann.Configuration d N} (certificate : ModifiedDynamicsCertificate ε Pro Z)
    {a T : ℝ≥0} (gap : CollisionFreeInterval ε certificate.trajectory a T)
    {i j : Fin N} {ω : Boltzmann.Velocity d}
    (collision : CollisionAtPair ε certificate.trajectory a i j ω) :
    let R := reverseConfigurationVelocities (certificate.trajectory T)
    oneCollisionTime ε i j R = (T : ℝ) - (a : ℝ) ∧
      oneCollisionNormal ε i j R = ω ∧
      configurationCollisionUpdate
        (configurationFreeTransport (-oneCollisionTime ε i j R) (certificate.trajectory T))
        i j ω = certificate.trajectory a :=
  collisionAtPair_backward_data certificate.diameter_positive certificate.admissible
    certificate.freeFlightTrajectory gap collision

end Boltzmann.HardSphere
