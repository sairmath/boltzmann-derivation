module

public import Boltzmann.HardSphere.EuclideanCollisionSpeed
public import Boltzmann.HardSphere.RegularTrajectoryStrictPastCollisionEnumeration
public import Boltzmann.HardSphere.ExtendedCollisionFreeIntervalReader

/-!
# Full Euclidean speed along an actual finite modified history

Locked source: arXiv:2408.07818v3, the COMPLETE equations (1.2)--(1.3)
and incoming-value convention, Definition 3.7, and the COMPLETE Appendix A
proof of Proposition 4.5, especially (6), printed pages 4, 27 and 186--188.
The quantity below is the Euclidean norm of ALL original particle
velocities, not the ordinary configuration function-space sup norm.

Strong induction uses the cardinality of the LITERAL strict-past event
finset. Before an actual last event its strict-past finset is a proper
subset. The induction gives its incoming speed; the genuine full update
preserves that speed, and the derived collision-free interval transports
all velocities to the query, including every spectator. If the query
itself is a collision, its incoming value is retained. A zero-time event
is processed exactly when the query is positive; at query zero the actual
initial value suffices. An empty strict past derives continuity at zero
and full initial free flight instead of assuming an outgoing alignment.

The governing rule is arbitrary. Only the supplied actual modified
certificate and finite regular horizon are used: no separation, initial
nonoverlap, positive speed, proposed word, billiard record or BFK bound.
Positive initial speed is then derived when an actual collision occurs
within the same horizon. No claim about nonregular infinite histories
or time normalization is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate

open Filter Set
open scoped NNReal Topology

noncomputable section

variable {d N : ℕ} {epsilon : ℝ}
  {Pro : ModifiedGoverningProperty d N epsilon} {initial : Configuration d N}

private theorem speed_at_query_by_strictPast_count
    (certificate : ModifiedDynamicsCertificate epsilon Pro initial) :
    ∀ count : ℕ, ∀ (query : ℝ≥0)
      (regular : RegularTrajectoryOn epsilon certificate.trajectory query),
      regular.strictPastCollisionCount = count →
        ‖configurationEuclideanVelocity (certificate.trajectory query)‖ =
          ‖configurationEuclideanVelocity initial‖ := by
  classical
  intro count
  induction count using Nat.strong_induction_on with
  | h count inductionHypothesis =>
    intro query regular countEq
    by_cases queryZero : query = 0
    · subst query
      rw [certificate.initial]
    have queryPositive : 0 < query :=
      lt_of_le_of_ne (show (0 : ℝ≥0) ≤ query from zero_le) (Ne.symm queryZero)
    by_cases empty : regular.strictPastCollisionCount = 0
    · have noInitialCollision :
          ¬ Boltzmann.HardSphere.CollisionAt epsilon certificate.trajectory 0 := by
        intro collision
        obtain ⟨index, _⟩ := regular.exists_strictPastCollisionTime_iff.mpr
          ⟨collision, queryPositive⟩
        have bound := index.isLt
        omega
      have outgoing : Tendsto certificate.trajectory (𝓝[Ioi 0] 0)
          (𝓝 (certificate.trajectory 0)) :=
        (certificate.admissible.continuousAt_of_not_collisionAt
          noInitialCollision).continuousWithinAt.tendsto
      have flight := certificate.eq_freeTransport_of_collisionFreeInterval_of_outgoing
        (regular.collisionFreeInterval_strictPast_empty empty queryPositive)
        outgoing (show query ∈ Ioc 0 query from ⟨queryPositive, le_rfl⟩)
      have velocities : configurationEuclideanVelocity (certificate.trajectory query) =
          configurationEuclideanVelocity (certificate.trajectory 0) := by
        apply PiLp.ext
        intro particle
        simpa only [configurationEuclideanVelocity_apply, Kinetic.freeTransport,
          Boltzmann.velocity] using congrArg Boltzmann.velocity (congrFun flight particle)
      rw [velocities, certificate.initial]
    · have positiveCount : 0 < regular.strictPastCollisionCount := Nat.pos_of_ne_zero empty
      let last : Fin regular.strictPastCollisionCount :=
        ⟨regular.strictPastCollisionCount - 1, by omega⟩
      let eventTime : ℝ≥0 := regular.strictPastCollisionTime last
      have eventSpec :
          Boltzmann.HardSphere.CollisionAt epsilon certificate.trajectory eventTime ∧
            eventTime < query := regular.strictPastCollisionTime_spec last
      let previous : RegularTrajectoryOn epsilon certificate.trajectory eventTime :=
        regular.mono eventSpec.2.le
      have included : previous.strictPastCollisionTimeFinset ⊆
          regular.strictPastCollisionTimeFinset := by
        intro time member
        have earlier := previous.mem_strictPastCollisionTimeFinset.mp member
        exact regular.mem_strictPastCollisionTimeFinset.mpr
          ⟨earlier.1, earlier.2.trans eventSpec.2⟩
      have strictlyIncluded : previous.strictPastCollisionTimeFinset ⊂
          regular.strictPastCollisionTimeFinset := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨included, ?_⟩
        intro equal
        have lastMember : eventTime ∈ regular.strictPastCollisionTimeFinset :=
          regular.mem_strictPastCollisionTimeFinset.mpr eventSpec
        rw [← equal] at lastMember
        exact (lt_irrefl eventTime)
          (previous.mem_strictPastCollisionTimeFinset.mp lastMember).2
      have lower : previous.strictPastCollisionCount < regular.strictPastCollisionCount :=
        Finset.card_lt_card strictlyIncluded
      have incomingSpeed := inductionHypothesis previous.strictPastCollisionCount
        (lower.trans_eq countEq) eventTime previous rfl
      have isLast : last.val + 1 = regular.strictPastCollisionCount := by
        dsimp only [last]
        omega
      obtain ⟨first, second, normal, collision⟩ := eventSpec.1
      have flight := certificate.eq_freeTransport_of_collisionFreeInterval_of_outgoing
        (regular.collisionFreeInterval_strictPast_terminal last isLast)
        (certificate.admissible.tendsto_configurationCollisionUpdate_of_collisionAtPair collision)
        (show query ∈ Ioc eventTime query from ⟨eventSpec.2, le_rfl⟩)
      have velocities : configurationEuclideanVelocity (certificate.trajectory query) =
          configurationEuclideanVelocity
            (configurationCollisionUpdate (certificate.trajectory eventTime) first second normal) := by
        apply PiLp.ext
        intro particle
        simpa only [configurationEuclideanVelocity_apply, Kinetic.freeTransport,
          Boltzmann.velocity] using congrArg Boltzmann.velocity (congrFun flight particle)
      calc
        ‖configurationEuclideanVelocity (certificate.trajectory query)‖ =
            ‖configurationEuclideanVelocity
              (configurationCollisionUpdate (certificate.trajectory eventTime) first second normal)‖ :=
          congrArg norm velocities
        _ = ‖configurationEuclideanVelocity (certificate.trajectory eventTime)‖ :=
          norm_configurationEuclideanVelocity_collisionUpdate
            (certificate.trajectory eventTime) first second normal
            collision.discontinuities.distinct collision.precollisional.2.1.2
        _ = ‖configurationEuclideanVelocity initial‖ := incomingSpeed

/-- The actual FULL N-particle Euclidean speed is the initial speed at
EVERY time in the supplied finite regular horizon, including zero and
incoming collision endpoints. The original governing rule is unchanged. -/
theorem norm_configurationEuclideanVelocity_eq_initial_of_regularTrajectoryOn
    (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
    {horizon : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon certificate.trajectory horizon)
    {time : ℝ≥0} (withinHorizon : time ≤ horizon) :
    ‖configurationEuclideanVelocity (certificate.trajectory time)‖ =
      ‖configurationEuclideanVelocity initial‖ := by
  let restricted := regular.mono withinHorizon
  exact speed_at_query_by_strictPast_count certificate
    restricted.strictPastCollisionCount time restricted rfl

/-- A genuine collision in the finite horizon forces strictly positive
INITIAL full Euclidean speed. Positivity is derived, never a premise of
conservation; zero-time collisions are included without an exception. -/
theorem initialEuclideanSpeed_pos_of_collisionAtPair
    (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
    {horizon : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon certificate.trajectory horizon)
    {time : ℝ≥0} (withinHorizon : time ≤ horizon)
    {first second : Fin N} {normal : Velocity d}
    (collision : CollisionAtPair epsilon certificate.trajectory time first second normal) :
    0 < ‖configurationEuclideanVelocity initial‖ := by
  have positive := certificate.admissible.norm_configurationEuclideanVelocity_pos_of_collisionAtPair
    collision
  rwa [certificate.norm_configurationEuclideanVelocity_eq_initial_of_regularTrajectoryOn
    regular withinHorizon] at positive

end

end Boltzmann.HardSphere.ModifiedDynamicsCertificate
