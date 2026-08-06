import Boltzmann.HardSphere.Trajectory

/-!
# Free flight for hard-sphere trajectories

This file encodes paper equation (1.3) as a literal affine position path with
constant velocity on a chosen set of nonnegative times.  It also records the
free-flight law on collision-free open intervals.  These predicates do not
assert that a trajectory or a hard-sphere flow exists.
-/

namespace Boltzmann.HardSphere

open scoped NNReal

noncomputable section

/-- Equation (1.3) for one labeled particle on a set of nonnegative times.
The same velocity is both the slope of the affine position and the constant
value of the velocity path. -/
def ParticleFreeFlightOn {d N : ℕ} (γ : RawTrajectory d N) (i : Fin N)
    (s : Set ℝ≥0) : Prop :=
  ∃ (x₀ : Boltzmann.Position d) (v : Boltzmann.Velocity d),
    Set.EqOn (trajectoryPosition γ i) (fun t => x₀ + (t : ℝ) • v) s ∧
    Set.EqOn (trajectoryVelocity γ i) (fun _ => v) s

/-- The exact free-flight formula is a special case of the older generic
phase-affine representation, with phase slope `(v, 0)`. -/
theorem ParticleFreeFlightOn.phaseAffineOn {d N : ℕ}
    {γ : RawTrajectory d N} {i : Fin N} {s : Set ℝ≥0}
    (h : ParticleFreeFlightOn γ i s) : PhaseAffineOn γ i s := by
  rcases h with ⟨x₀, v, hx, hv⟩
  refine ⟨(x₀, v), (v, 0), ?_⟩
  intro t ht
  apply Prod.ext
  · simpa [trajectoryPosition, Boltzmann.position] using hx ht
  · simpa [trajectoryVelocity, Boltzmann.velocity] using hv ht

/-- Particle `i` participates in a collision at `t`.  The witness is stored
with `i` as the first label; swapping a collision reverses the normal and
shows that this convention is independent of the original orientation. -/
def ParticleCollisionAt {d N : ℕ} (ε : ℝ) (γ : RawTrajectory d N)
    (i : Fin N) (t : ℝ≥0) : Prop :=
  ∃ (j : Fin N) (ω : Boltzmann.Velocity d), CollisionAtPair ε γ t i j ω

/-- The first label of an oriented collision participates in that collision. -/
theorem CollisionAtPair.firstParticleCollisionAt {d N : ℕ} {ε : ℝ}
    {γ : RawTrajectory d N} {t : ℝ≥0} {i j : Fin N}
    {ω : Boltzmann.Velocity d} (h : CollisionAtPair ε γ t i j ω) :
    ParticleCollisionAt ε γ i t :=
  ⟨j, ω, h⟩

/-- The second label also participates, with the swapped orientation and
normal `-ω`. -/
theorem CollisionAtPair.secondParticleCollisionAt {d N : ℕ} {ε : ℝ}
    {γ : RawTrajectory d N} {t : ℝ≥0} {i j : Fin N}
    {ω : Boltzmann.Velocity d} (h : CollisionAtPair ε γ t i j ω) :
    ParticleCollisionAt ε γ j t :=
  ⟨i, -ω, h.swap⟩

/-- Participation can equivalently be witnessed with the selected particle
as the second label.  The normal is reversed by the existing swap theorem. -/
theorem particleCollisionAt_iff_exists_second {d N : ℕ} {ε : ℝ}
    {γ : RawTrajectory d N} {i : Fin N} {t : ℝ≥0} :
    ParticleCollisionAt ε γ i t ↔
      ∃ (j : Fin N) (ω : Boltzmann.Velocity d), CollisionAtPair ε γ t j i ω := by
  constructor
  · rintro ⟨j, ω, h⟩
    exact ⟨j, -ω, h.swap⟩
  · rintro ⟨j, ω, h⟩
    exact ⟨j, -ω, h.swap⟩

/-- Collision times involving one fixed particle label. -/
def particleCollisionTimes {d N : ℕ} (ε : ℝ) (γ : RawTrajectory d N)
    (i : Fin N) : Set ℝ≥0 :=
  {t | ParticleCollisionAt ε γ i t}

/-- Every collision involving one particle is a collision of the complete
configuration. -/
theorem particleCollisionTimes_subset_collisionTimes {d N : ℕ} {ε : ℝ}
    {γ : RawTrajectory d N} (i : Fin N) :
    particleCollisionTimes ε γ i ⊆ collisionTimes ε γ := by
  rintro t ⟨j, ω, h⟩
  exact ⟨i, j, ω, h⟩

/-- The open interval `(a,b)` is nonempty and contains no collision involving
particle `i`. -/
def ParticleCollisionFreeInterval {d N : ℕ} (ε : ℝ)
    (γ : RawTrajectory d N) (i : Fin N) (a b : ℝ≥0) : Prop :=
  a < b ∧ Disjoint (Set.Ioo a b) (particleCollisionTimes ε γ i)

/-- The open interval `(a,b)` is nonempty and contains no collision time. -/
def CollisionFreeInterval {d N : ℕ} (ε : ℝ) (γ : RawTrajectory d N)
    (a b : ℝ≥0) : Prop :=
  a < b ∧ Disjoint (Set.Ioo a b) (collisionTimes ε γ)

/-- A globally collision-free interval is collision-free for every fixed
particle. -/
theorem CollisionFreeInterval.particle {d N : ℕ} {ε : ℝ}
    {γ : RawTrajectory d N} {a b : ℝ≥0}
    (h : CollisionFreeInterval ε γ a b) (i : Fin N) :
    ParticleCollisionFreeInterval ε γ i a b :=
  ⟨h.1, h.2.mono_right (particleCollisionTimes_subset_collisionTimes i)⟩

/-- A raw trajectory obeys equation (1.3) on every collision-free open
interval for each particle, including across collisions involving only other
labels.  This condition is deliberately separate from `AdmissibleTrajectory`. -/
def FreeFlightTrajectory {d N : ℕ} (ε : ℝ) (γ : RawTrajectory d N) : Prop :=
  ∀ (i : Fin N) {a b : ℝ≥0}, ParticleCollisionFreeInterval ε γ i a b →
    ParticleFreeFlightOn γ i (Set.Ioo a b)

/-- Particle-local collision-freeness gives the generic phase-affine formula
for that particle. -/
theorem FreeFlightTrajectory.particlePhaseAffineOn {d N : ℕ} {ε : ℝ}
    {γ : RawTrajectory d N} (h : FreeFlightTrajectory ε γ) (i : Fin N)
    {a b : ℝ≥0} (hab : ParticleCollisionFreeInterval ε γ i a b) :
    PhaseAffineOn γ i (Set.Ioo a b) :=
  (h i hab).phaseAffineOn

/-- Free flight on a collision-free interval gives the generic phase-affine
formula there. -/
theorem FreeFlightTrajectory.phaseAffineOn {d N : ℕ} {ε : ℝ}
    {γ : RawTrajectory d N} (h : FreeFlightTrajectory ε γ)
    {a b : ℝ≥0} (hab : CollisionFreeInterval ε γ a b) (i : Fin N) :
    PhaseAffineOn γ i (Set.Ioo a b) :=
  h.particlePhaseAffineOn i (hab.particle i)

/-- If the collision times are discrete, the exact free-flight law supplies
the existing piecewise-affine representation, using collision times as the
break set. -/
theorem FreeFlightTrajectory.piecewiseAffineParticle {d N : ℕ} {ε : ℝ}
    {γ : RawTrajectory d N} (h : FreeFlightTrajectory ε γ)
    (hDiscrete : IsDiscrete (collisionTimes ε γ)) (i : Fin N) :
    PiecewiseAffineParticle γ i := by
  refine ⟨collisionTimes ε γ, hDiscrete, ?_⟩
  intro a b hab hNoCollision
  exact h.phaseAffineOn ⟨hab, hNoCollision⟩ i

end

end Boltzmann.HardSphere
