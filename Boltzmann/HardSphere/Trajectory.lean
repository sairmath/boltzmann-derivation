module

public import Boltzmann.HardSphere.Contact
public import Mathlib.Topology.Order.LeftRight

/-!
# Primitive hard-sphere trajectory events

This file implements the one-sided path convention and the collision/overlap
predicates from paper Definitions 1.1 and 3.7.  It deliberately does not claim
that an arbitrary path is admissible or that a history-dependent collision
rule has a well-defined flow.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Filter
open scoped NNReal

noncomputable section

/-- A raw labeled particle trajectory.  No equation, domain invariant, or
regularity is built into this function type. -/
abbrev RawTrajectory (d N : ℕ) := ℝ≥0 → Boltzmann.Configuration d N

/-- The position path of one labeled particle. -/
def trajectoryPosition {d N : ℕ} (γ : RawTrajectory d N) (i : Fin N) :
    ℝ≥0 → Boltzmann.Position d :=
  fun t => Boltzmann.position (γ t i)

/-- The velocity path of one labeled particle. -/
def trajectoryVelocity {d N : ℕ} (γ : RawTrajectory d N) (i : Fin N) :
    ℝ≥0 → Boltzmann.Velocity d :=
  fun t => Boltzmann.velocity (γ t i)

/-- Position continuity at one time. -/
def PositionContinuousAt {d N : ℕ} (γ : RawTrajectory d N)
    (i : Fin N) (t : ℝ≥0) : Prop :=
  ContinuousAt (trajectoryPosition γ i) t

/-- Velocity continuity at one time. -/
def VelocityContinuousAt {d N : ℕ} (γ : RawTrajectory d N)
    (i : Fin N) (t : ℝ≥0) : Prop :=
  ContinuousAt (trajectoryVelocity γ i) t

/-- The paper's left-continuous velocity convention at one time. -/
def VelocityLeftContinuousAt {d N : ℕ} (γ : RawTrajectory d N)
    (i : Fin N) (t : ℝ≥0) : Prop :=
  ContinuousWithinAt (trajectoryVelocity γ i) (Set.Iic t) t

/-- A velocity discontinuity, used by Definition 3.7 to identify collisions. -/
def VelocityDiscontinuousAt {d N : ℕ} (γ : RawTrajectory d N)
    (i : Fin N) (t : ℝ≥0) : Prop :=
  ¬ VelocityContinuousAt γ i t

/-- The set of particle labels whose velocities are discontinuous at `t`. -/
def discontinuousParticlesAt {d N : ℕ} (γ : RawTrajectory d N)
    (t : ℝ≥0) : Set (Fin N) :=
  {i | VelocityDiscontinuousAt γ i t}

/-- A proposed outgoing velocity is the right limit, while the path value at
the event remains the incoming velocity. -/
def HasOutgoingVelocityAt {d N : ℕ} (γ : RawTrajectory d N)
    (i : Fin N) (t : ℝ≥0) (vPlus : Boltzmann.Velocity d) : Prop :=
  Tendsto (trajectoryVelocity γ i) (nhdsWithin t (Set.Ioi t)) (nhds vPlus)

/-- A proposed outgoing ordered phase pair is the joint right limit. -/
def HasOutgoingPhasePairAt {d N : ℕ} (γ : RawTrajectory d N)
    (i j : Fin N) (t : ℝ≥0)
    (zPlus : Boltzmann.PhasePoint d × Boltzmann.PhasePoint d) : Prop :=
  Tendsto (fun s => (γ s i, γ s j)) (nhdsWithin t (Set.Ioi t)) (nhds zPlus)

/-- Exactly `i` and `j` have discontinuous velocities at `t`. -/
structure ExactlyDiscontinuousPairAt {d N : ℕ} (γ : RawTrajectory d N)
    (t : ℝ≥0) (i j : Fin N) : Prop where
  distinct : i ≠ j
  first : VelocityDiscontinuousAt γ i t
  second : VelocityDiscontinuousAt γ j t
  only : ∀ k, VelocityDiscontinuousAt γ k t ↔ k = i ∨ k = j

/-- Definition 3.7(2)'s pre-collisional condition evaluated on a path. -/
def PrecollisionalAt {d N : ℕ} (ε : ℝ) (γ : RawTrajectory d N)
    (t : ℝ≥0) (i j : Fin N) (ω : Boltzmann.Velocity d) : Prop :=
  i ≠ j ∧ PrecollisionalAtNormal ε (γ t i) (γ t j) ω

/-- A collision of the ordered pair `(i,j)` at `t`, with the paper's incoming
path value, exactly two velocity discontinuities, and equation (1.2) as the
joint right limit. -/
structure CollisionAtPair {d N : ℕ} (ε : ℝ) (γ : RawTrajectory d N)
    (t : ℝ≥0) (i j : Fin N) (ω : Boltzmann.Velocity d) : Prop where
  precollisional : PrecollisionalAt ε γ t i j ω
  discontinuities : ExactlyDiscontinuousPairAt γ t i j
  outgoing : HasOutgoingPhasePairAt γ i j t
    (phaseCollisionMap (γ t i) (γ t j) ω)

/-- A collision time in Definition 3.7, with its two labels and oriented
normal exposed existentially. -/
def CollisionAt {d N : ℕ} (ε : ℝ) (γ : RawTrajectory d N) (t : ℝ≥0) : Prop :=
  ∃ (i j : Fin N) (ω : Boltzmann.Velocity d), CollisionAtPair ε γ t i j ω

/-- An overlap of the ordered pair `(i,j)` at `t`: the same non-strict
pre-collisional contact condition holds, but both velocities are continuous. -/
structure OverlapAtPair {d N : ℕ} (ε : ℝ) (γ : RawTrajectory d N)
    (t : ℝ≥0) (i j : Fin N) (ω : Boltzmann.Velocity d) : Prop where
  precollisional : PrecollisionalAt ε γ t i j ω
  firstContinuous : VelocityContinuousAt γ i t
  secondContinuous : VelocityContinuousAt γ j t

/-- An overlap time in Definition 3.7(3), with its labels and oriented normal
exposed existentially. -/
def OverlapAt {d N : ℕ} (ε : ℝ) (γ : RawTrajectory d N) (t : ℝ≥0) : Prop :=
  ∃ (i j : Fin N) (ω : Boltzmann.Velocity d), OverlapAtPair ε γ t i j ω

/-- Exactly-two discontinuity data are symmetric in the two labels. -/
theorem ExactlyDiscontinuousPairAt.swap {d N : ℕ} {γ : RawTrajectory d N}
    {t : ℝ≥0} {i j : Fin N} (h : ExactlyDiscontinuousPairAt γ t i j) :
    ExactlyDiscontinuousPairAt γ t j i where
  distinct := h.distinct.symm
  first := h.second
  second := h.first
  only k := by
    rw [h.only]
    tauto

/-- Joint outgoing right limits are symmetric in the two labels. -/
theorem HasOutgoingPhasePairAt.swap {d N : ℕ} {γ : RawTrajectory d N}
    {i j : Fin N} {t : ℝ≥0}
    {zPlus : Boltzmann.PhasePoint d × Boltzmann.PhasePoint d}
    (h : HasOutgoingPhasePairAt γ i j t zPlus) :
    HasOutgoingPhasePairAt γ j i t (zPlus.2, zPlus.1) := by
  unfold HasOutgoingPhasePairAt at h ⊢
  have hswap := continuous_swap.continuousAt.tendsto.comp h
  simpa [HasOutgoingPhasePairAt, Function.comp_def, Prod.swap] using hswap

/-- Reversing the particle order and the normal preserves the path-level
pre-collisional condition. -/
theorem precollisionalAt_swap_neg {d N : ℕ} {ε : ℝ}
    {γ : RawTrajectory d N} {t : ℝ≥0} {i j : Fin N}
    {ω : Boltzmann.Velocity d} (h : PrecollisionalAt ε γ t i j ω) :
    PrecollisionalAt ε γ t j i (-ω) :=
  ⟨h.1.symm, precollisionalAtNormal_swap_neg h.2⟩

/-- A collision event is independent of the ordered naming of its pair. -/
theorem CollisionAtPair.swap {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N}
    {t : ℝ≥0} {i j : Fin N} {ω : Boltzmann.Velocity d}
    (h : CollisionAtPair ε γ t i j ω) :
    CollisionAtPair ε γ t j i (-ω) where
  precollisional := precollisionalAt_swap_neg h.precollisional
  discontinuities := h.discontinuities.swap
  outgoing := by
    rw [phaseCollisionMap_swap_neg]
    exact h.outgoing.swap

/-- An overlap event is independent of the ordered naming of its pair. -/
theorem OverlapAtPair.swap {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N}
    {t : ℝ≥0} {i j : Fin N} {ω : Boltzmann.Velocity d}
    (h : OverlapAtPair ε γ t i j ω) :
    OverlapAtPair ε γ t j i (-ω) where
  precollisional := precollisionalAt_swap_neg h.precollisional
  firstContinuous := h.secondContinuous
  secondContinuous := h.firstContinuous

/-- The same oriented pair at the same time cannot simultaneously be a
collision and an overlap. -/
theorem CollisionAtPair.not_overlapAtPair {d N : ℕ} {ε : ℝ}
    {γ : RawTrajectory d N} {t : ℝ≥0} {i j : Fin N}
    {ω ω' : Boltzmann.Velocity d} (hc : CollisionAtPair ε γ t i j ω)
    (ho : OverlapAtPair ε γ t i j ω') : False :=
  hc.discontinuities.first ho.firstContinuous

/-- Times at which at least one labeled velocity is discontinuous. -/
def velocityDiscontinuityTimes {d N : ℕ} (γ : RawTrajectory d N) : Set ℝ≥0 :=
  {t | ∃ i, VelocityDiscontinuousAt γ i t}

/-- Times carrying a collision witness with the exact Definition 3.7 law. -/
def collisionTimes {d N : ℕ} (ε : ℝ) (γ : RawTrajectory d N) : Set ℝ≥0 :=
  {t | CollisionAt ε γ t}

/-- Every collision witness contains a velocity discontinuity. -/
theorem collisionTimes_subset_velocityDiscontinuityTimes {d N : ℕ}
    {ε : ℝ} {γ : RawTrajectory d N} :
    collisionTimes ε γ ⊆ velocityDiscontinuityTimes γ := by
  rintro t ⟨i, j, ω, h⟩
  exact ⟨i, h.discontinuities.first⟩

/-- An affine formula for one phase-space path on a specified set of times. -/
def PhaseAffineOn {d N : ℕ} (γ : RawTrajectory d N) (i : Fin N)
    (s : Set ℝ≥0) : Prop :=
  ∃ z₀ w : Boltzmann.PhasePoint d,
    Set.EqOn (fun t => γ t i) (fun t => z₀ + (t : ℝ) • w) s

/-- Exact linear free flight of one particle on a specified time set.

The same velocity is both the constant velocity-path value and the slope of
the affine position path.  This is the source-facing meaning of a linear
piece in Definitions 3.7--3.8 and equation (1.3); `PhaseAffineOn` above is
retained only as a more general derived helper. -/
def ParticleFreeFlightOn {d N : ℕ} (γ : RawTrajectory d N) (i : Fin N)
    (s : Set ℝ≥0) : Prop :=
  ∃ (x₀ : Boltzmann.Position d) (v : Boltzmann.Velocity d),
    Set.EqOn (trajectoryPosition γ i) (fun t => x₀ + (t : ℝ) • v) s ∧
    Set.EqOn (trajectoryVelocity γ i) (fun _ => v) s

/-- A literal realization of “piecewise linear” in Definition 3.7(1), with
constant velocity and position slope equal to that velocity on each piece.
The auxiliary break set is only discrete: it is not assumed finite on bounded
intervals and need not equal the collision set. -/
def PiecewiseAffineParticle {d N : ℕ} (γ : RawTrajectory d N)
    (i : Fin N) : Prop :=
  ∃ breakTimes : Set ℝ≥0, IsDiscrete breakTimes ∧
    ∀ a b : ℝ≥0, a < b → Disjoint (Set.Ioo a b) breakTimes →
      ParticleFreeFlightOn γ i (Set.Ioo a b)

/-- Paper Definition 3.7 on the nonnegative time axis.  In particular, the
discrete collision-time condition remains distinct from the stronger finite
collision conclusions supplied only on regular dynamics. -/
structure AdmissibleTrajectory {d N : ℕ} (ε : ℝ)
    (γ : RawTrajectory d N) : Prop where
  piecewiseAffine : ∀ i, PiecewiseAffineParticle γ i
  positionContinuous : ∀ i, Continuous (trajectoryPosition γ i)
  velocityLeftContinuous : ∀ i t, VelocityLeftContinuousAt γ i t
  discontinuityTimesDiscrete : IsDiscrete (velocityDiscontinuityTimes γ)
  collisionLaw : ∀ ⦃t⦄, t ∈ velocityDiscontinuityTimes γ → CollisionAt ε γ t

/-- For an admissible trajectory, the collision times are exactly the velocity
discontinuity times, as required by Definition 3.7(1)-(2). -/
theorem AdmissibleTrajectory.collisionTimes_eq {d N : ℕ} {ε : ℝ}
    {γ : RawTrajectory d N} (h : AdmissibleTrajectory ε γ) :
    collisionTimes ε γ = velocityDiscontinuityTimes γ :=
  Set.Subset.antisymm collisionTimes_subset_velocityDiscontinuityTimes h.collisionLaw

/-- The collision-time set of an admissible trajectory is discrete. -/
theorem AdmissibleTrajectory.collisionTimesDiscrete {d N : ℕ} {ε : ℝ}
    {γ : RawTrajectory d N} (h : AdmissibleTrajectory ε γ) :
    IsDiscrete (collisionTimes ε γ) := by
  rw [h.collisionTimes_eq]
  exact h.discontinuityTimesDiscrete

/-- Two exactly-discontinuous pair witnesses at one time determine the same
unordered pair of particle labels. -/
theorem ExactlyDiscontinuousPairAt.eq_or_swap {d N : ℕ}
    {γ : RawTrajectory d N} {t : ℝ≥0} {i j k l : Fin N}
    (h : ExactlyDiscontinuousPairAt γ t i j)
    (h' : ExactlyDiscontinuousPairAt γ t k l) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  rcases (h.only k).mp h'.first with hk | hk <;>
    rcases (h.only l).mp h'.second with hl | hl
  · exact False.elim (h'.distinct (hk.trans hl.symm))
  · exact Or.inl ⟨hk.symm, hl.symm⟩
  · exact Or.inr ⟨hl.symm, hk.symm⟩
  · exact False.elim (h'.distinct (hk.trans hl.symm))

/-- At an admissible collision time, the colliding pair is unique up to
reversing its order. -/
theorem CollisionAtPair.eq_or_swap {d N : ℕ} {ε : ℝ}
    {γ : RawTrajectory d N} {t : ℝ≥0} {i j k l : Fin N}
    {ω ω' : Boltzmann.Velocity d}
    (h : CollisionAtPair ε γ t i j ω)
    (h' : CollisionAtPair ε γ t k l ω') :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) :=
  h.discontinuities.eq_or_swap h'.discontinuities

end

end Boltzmann.HardSphere
