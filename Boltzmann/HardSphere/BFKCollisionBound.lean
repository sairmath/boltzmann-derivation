module

public import Boltzmann.HardSphere.BFKFiniteCollisionBound
public import Boltzmann.HardSphere.BFKTrajectoryNormalization
public import Boltzmann.HardSphere.BFKCollisionNumerics

/-!
# The BFK bound for actual finite Euclidean hard-sphere paths

This is the finite-path conclusion of `latex/BFK.tex`, with the stronger
explicit numerical bound used by the locked paper. Particle pairs are
unordered, contact diameter is any positive real number, and the speed is
arbitrary. Collisions count actual velocity changes, not unchanged grazing
contacts. No nonoverlap hypothesis is needed: optional reflections and
passage through unselected collision cylinders are permitted.

The result excludes every infinite chronologically indexed sequence of
such reflections, including sequences whose positive flight times approach
a finite limiting time. It does not by itself construct a trajectory from
initial data or identify an arbitrary raw path with this representation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere.BFK

/-- Every normalized physical path satisfies the explicit paper collision
bound. The proof uses only its Euclidean free-flight and reflection laws. -/
theorem FiniteTrajectory.collisionCount_le_bFKCollisionBound {N d : ℕ}
    (p : FiniteTrajectory N d) : (p.collisionCount : ℝ) ≤ bFKCollisionBound N := by
  have hN : 1 ≤ N := by have hi := (p.first 0).isLt; omega
  have hT : (1 + 4 * (N : ℝ) * Real.sqrt N) ^ 2 ≤ (32 * N ^ 3 : ℕ) := by
    exact_mod_cast bfk_geometric_pair_coefficient_le N hN
  have hn : (p.collisionCount : ℝ) ≤
      (bfkCollisionRecurrence (32 * N ^ 3) (N.choose 2) : ℝ) := by
    exact_mod_cast p.collisionCount_le_recurrence (32 * N ^ 3) hT
  exact hn.trans (bfkCollisionRecurrence_le_bFKCollisionBound N)

/-- Arbitrary positive-diameter, arbitrary-speed physical paths satisfy the
same bound. Zero-speed and empty paths are handled without normalization. -/
theorem PhysicalFiniteTrajectory.collisionCount_le_bFKCollisionBound {N d : ℕ} {ε : ℝ}
    (p : PhysicalFiniteTrajectory N d ε) (hε : 0 < ε) :
    (p.collisionCount : ℝ) ≤ bFKCollisionBound N := by
  by_cases hn : 0 < p.collisionCount
  · obtain ⟨q, hcount, _⟩ := p.exists_normalized_of_collision hε hn
    rw [← hcount]
    exact q.collisionCount_le_bFKCollisionBound
  · have he : p.collisionCount = 0 := by omega
    simpa only [he, Nat.cast_zero] using bFKCollisionBound_nonneg N

/-- An alleged infinite sequence of actual collisions, with physical time
durations and the exact pair update at every indexed event. This certificate
has no finiteness, count, or nonaccumulation field. -/
structure InfiniteCollisionSequence (N d : ℕ) (ε : ℝ) where
  position : ℕ → Configuration N d
  velocity : ℕ → Configuration N d
  flightDuration : ℕ → ℝ
  first : ℕ → Fin N
  second : ℕ → Fin N
  normal : ℕ → Boltzmann.Velocity d
  flightDuration_pos : ∀ k, 0 < flightDuration k
  flight : ∀ k, position (k + 1) = position k + flightDuration k • velocity k
  distinct : ∀ k, first k ≠ second k
  normal_unit : ∀ k, ‖normal k‖ = 1
  contact : ∀ k, position (k + 1) (first k) - position (k + 1) (second k) = ε • normal k
  incoming : ∀ k,
    collisionCoefficient (velocity k (first k)) (velocity k (second k)) (normal k) ≤ 0
  collision : ∀ k,
    velocity (k + 1) = configurationCollision (first k) (second k) (normal k) (velocity k)
  collision_changes : ∀ k, velocity (k + 1) ≠ velocity k

/-- Every finite prefix of an alleged infinite collision sequence is an
actual physical finite path with exactly the chosen number of collisions. -/
def InfiniteCollisionSequence.prefix {N d : ℕ} {ε : ℝ}
    (p : InfiniteCollisionSequence N d ε) (n : ℕ) : PhysicalFiniteTrajectory N d ε where
  collisionCount := n
  position := p.position
  velocity := p.velocity
  flightDuration := p.flightDuration
  first := p.first
  second := p.second
  normal := p.normal
  flightDuration_pos k _ := p.flightDuration_pos k
  flight k _ := p.flight k
  distinct k _ := p.distinct k
  normal_unit k _ := p.normal_unit k
  contact k _ := p.contact k
  incoming k _ := p.incoming k
  collision k _ := p.collision k
  collision_changes k _ := p.collision_changes k

/-- BFK rules out every infinite ordered collision sequence, including a
possible finite-time accumulation of strictly positive free flights. -/
theorem not_nonempty_infiniteCollisionSequence {N d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ¬Nonempty (InfiniteCollisionSequence N d ε) := by
  rintro ⟨p⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (bFKCollisionBound N)
  have hb := (p.prefix n).collisionCount_le_bFKCollisionBound hε
  exact (not_le_of_gt hn) hb

end Boltzmann.HardSphere.BFK
