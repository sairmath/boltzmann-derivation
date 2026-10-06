module

public import Boltzmann.HardSphere.AlexanderExtendedOutgoingRecognition

/-!
# Actual free flight on windows with an absolute starting clock

These endpoint identities use only admissibility and the actual free-flight
law. They do not restart a governing rule or discard the collision history.
The left endpoint is free; an event at the incoming right endpoint is allowed.
The one-event formula keeps the actual oriented normal and both open gaps.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open Boltzmann.Kinetic
open scoped NNReal Topology

/-- The incoming endpoint of a genuine free-flight gap is the free shear
of its noncollision left endpoint, at the actual elapsed time. -/
theorem forwardFreeTransport_eq_of_gap_leftFree
    {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N}
    (admissible : AdmissibleTrajectory ε γ) (flight : FreeFlightTrajectory ε γ)
    {a b : ℝ≥0} (gap : CollisionFreeInterval ε γ a b)
    (leftFree : ¬ CollisionAt ε γ a) :
    γ b = configurationFreeTransport ((b : ℝ) - (a : ℝ)) (γ a) := by
  have positions := BFK.rawPositionVector_gap_flight admissible flight gap
  funext k
  have continuous : VelocityContinuousAt γ k a := by
    by_contra discontinuous
    exact leftFree (admissible.collisionLaw ⟨k, discontinuous⟩)
  have velocity := tendsto_nhds_unique
    (BFK.hasOutgoingVelocityAt_next_gap admissible flight gap k)
    continuous.continuousWithinAt
  have position := congrArg (fun x : BFK.Configuration N d => x k) positions
  change (γ b k).1 = (γ a k).1 + ((b : ℝ) - (a : ℝ)) • (γ b k).2 at position
  change (γ b k).2 = (γ a k).2 at velocity
  apply Prod.ext
  · change (γ b k).1 = (γ a k).1 + ((b : ℝ) - (a : ℝ)) • (γ a k).2
    simpa only [velocity] using position
  · exact velocity

/-- A half-open event-free window retains the complete earlier history.
The zero-length case and a collision at the right endpoint are included. -/
theorem forwardFreeTransport_eq_of_noCollisionWindow
    {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N}
    (admissible : AdmissibleTrajectory ε γ) (flight : FreeFlightTrajectory ε γ)
    {a b : ℝ≥0} (order : a ≤ b)
    (none : ∀ t, a ≤ t → t < b → ¬ CollisionAt ε γ t) :
    γ b = configurationFreeTransport ((b : ℝ) - (a : ℝ)) (γ a) := by
  rcases eq_or_lt_of_le order with rfl | before
  · funext k
    simp only [sub_self, configurationFreeTransport, freeTransport_zero]
  · apply forwardFreeTransport_eq_of_gap_leftFree admissible flight
      ⟨before, Set.disjoint_left.mpr ?_⟩ (none a le_rfl before)
    intro t inside event
    exact none t inside.1.le inside.2 event

/-- An actual isolated interior collision has the exact analytic branch
formula at the relative clock. This is valid for any admissible free-flight
trajectory, including history-dependent modified dynamics and overlaps. -/
theorem oneCollisionBranch_eq_actual_of_isolated_collision
    {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N} (hε : 0 < ε)
    (admissible : AdmissibleTrajectory ε γ) (flight : FreeFlightTrajectory ε γ)
    {a c b : ℝ≥0} (leftGap : CollisionFreeInterval ε γ a c)
    (rightGap : CollisionFreeInterval ε γ c b) (leftFree : ¬ CollisionAt ε γ a)
    {i j : Fin N} {ω : Boltzmann.Velocity d}
    (collision : CollisionAtPair ε γ c i j ω) :
    oneCollisionBranch ε ((b : ℝ) - (a : ℝ)) i j (γ a) = γ b := by
  have atEvent := forwardFreeTransport_eq_of_gap_leftFree admissible flight leftGap leftFree
  have contact := collision.precollisional.2.1
  have incoming := collisionCoefficient_lt_zero_of_collisionAtPair admissible collision
  rw [atEvent] at contact incoming
  have formula := oneCollisionBranch_eq_of_strictContact hε (γ a) i j
    collision.precollisional.1 ω contact incoming
    (sub_pos.mpr (show (a : ℝ) < (c : ℝ) from leftGap.1))
    (sub_lt_sub_right (show (c : ℝ) < (b : ℝ) from rightGap.1) (a : ℝ))
  rw [← atEvent] at formula
  rw [formula, forwardFreeTransport_eq_collisionUpdate_of_gap hε admissible flight rightGap collision]
  congr 1
  ring

end Boltzmann.HardSphere
