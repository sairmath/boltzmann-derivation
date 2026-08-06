import Boltzmann.HardSphere.Contact
import Mathlib.Topology.Order.LeftRight

/-!
# Primitive hard-sphere trajectory events

This file implements the one-sided path convention and the collision/overlap
predicates from paper Definitions 1.1 and 3.7.  It deliberately does not claim
that an arbitrary path is admissible or that a history-dependent collision
rule has a well-defined flow.
-/

namespace Boltzmann.HardSphere

open Filter

noncomputable section

/-- A raw labeled particle trajectory.  No equation, domain invariant, or
regularity is built into this function type. -/
abbrev RawTrajectory (d N : ℕ) := ℝ → Boltzmann.Configuration d N

/-- The position path of one labeled particle. -/
def trajectoryPosition {d N : ℕ} (γ : RawTrajectory d N) (i : Fin N) :
    ℝ → Boltzmann.Position d :=
  fun t => Boltzmann.position (γ t i)

/-- The velocity path of one labeled particle. -/
def trajectoryVelocity {d N : ℕ} (γ : RawTrajectory d N) (i : Fin N) :
    ℝ → Boltzmann.Velocity d :=
  fun t => Boltzmann.velocity (γ t i)

/-- Position continuity at one time. -/
def PositionContinuousAt {d N : ℕ} (γ : RawTrajectory d N)
    (i : Fin N) (t : ℝ) : Prop :=
  ContinuousAt (trajectoryPosition γ i) t

/-- Velocity continuity at one time. -/
def VelocityContinuousAt {d N : ℕ} (γ : RawTrajectory d N)
    (i : Fin N) (t : ℝ) : Prop :=
  ContinuousAt (trajectoryVelocity γ i) t

/-- The paper's left-continuous velocity convention at one time. -/
def VelocityLeftContinuousAt {d N : ℕ} (γ : RawTrajectory d N)
    (i : Fin N) (t : ℝ) : Prop :=
  ContinuousWithinAt (trajectoryVelocity γ i) (Set.Iic t) t

/-- A velocity discontinuity, used by Definition 3.7 to identify collisions. -/
def VelocityDiscontinuousAt {d N : ℕ} (γ : RawTrajectory d N)
    (i : Fin N) (t : ℝ) : Prop :=
  ¬ VelocityContinuousAt γ i t

/-- The set of particle labels whose velocities are discontinuous at `t`. -/
def discontinuousParticlesAt {d N : ℕ} (γ : RawTrajectory d N)
    (t : ℝ) : Set (Fin N) :=
  {i | VelocityDiscontinuousAt γ i t}

/-- A proposed outgoing velocity is the right limit, while the path value at
the event remains the incoming velocity. -/
def HasOutgoingVelocityAt {d N : ℕ} (γ : RawTrajectory d N)
    (i : Fin N) (t : ℝ) (vPlus : Boltzmann.Velocity d) : Prop :=
  Tendsto (trajectoryVelocity γ i) (nhdsWithin t (Set.Ioi t)) (nhds vPlus)

/-- A proposed outgoing ordered phase pair is the joint right limit. -/
def HasOutgoingPhasePairAt {d N : ℕ} (γ : RawTrajectory d N)
    (i j : Fin N) (t : ℝ)
    (zPlus : Boltzmann.PhasePoint d × Boltzmann.PhasePoint d) : Prop :=
  Tendsto (fun s => (γ s i, γ s j)) (nhdsWithin t (Set.Ioi t)) (nhds zPlus)

/-- Exactly `i` and `j` have discontinuous velocities at `t`. -/
structure ExactlyDiscontinuousPairAt {d N : ℕ} (γ : RawTrajectory d N)
    (t : ℝ) (i j : Fin N) : Prop where
  distinct : i ≠ j
  first : VelocityDiscontinuousAt γ i t
  second : VelocityDiscontinuousAt γ j t
  only : ∀ k, VelocityDiscontinuousAt γ k t ↔ k = i ∨ k = j

/-- Definition 3.7(2)'s pre-collisional condition evaluated on a path. -/
def PrecollisionalAt {d N : ℕ} (ε : ℝ) (γ : RawTrajectory d N)
    (t : ℝ) (i j : Fin N) (ω : Boltzmann.Velocity d) : Prop :=
  i ≠ j ∧ PrecollisionalAtNormal ε (γ t i) (γ t j) ω

/-- A collision of the ordered pair `(i,j)` at `t`, with the paper's incoming
path value, exactly two velocity discontinuities, and equation (1.2) as the
joint right limit. -/
structure CollisionAtPair {d N : ℕ} (ε : ℝ) (γ : RawTrajectory d N)
    (t : ℝ) (i j : Fin N) (ω : Boltzmann.Velocity d) : Prop where
  precollisional : PrecollisionalAt ε γ t i j ω
  discontinuities : ExactlyDiscontinuousPairAt γ t i j
  outgoing : HasOutgoingPhasePairAt γ i j t
    (phaseCollisionMap (γ t i) (γ t j) ω)

/-- A collision time in Definition 3.7, with its two labels and oriented
normal exposed existentially. -/
def CollisionAt {d N : ℕ} (ε : ℝ) (γ : RawTrajectory d N) (t : ℝ) : Prop :=
  ∃ (i j : Fin N) (ω : Boltzmann.Velocity d), CollisionAtPair ε γ t i j ω

/-- An overlap of the ordered pair `(i,j)` at `t`: the same non-strict
pre-collisional contact condition holds, but both velocities are continuous. -/
structure OverlapAtPair {d N : ℕ} (ε : ℝ) (γ : RawTrajectory d N)
    (t : ℝ) (i j : Fin N) (ω : Boltzmann.Velocity d) : Prop where
  precollisional : PrecollisionalAt ε γ t i j ω
  firstContinuous : VelocityContinuousAt γ i t
  secondContinuous : VelocityContinuousAt γ j t

/-- An overlap time in Definition 3.7(3), with its labels and oriented normal
exposed existentially. -/
def OverlapAt {d N : ℕ} (ε : ℝ) (γ : RawTrajectory d N) (t : ℝ) : Prop :=
  ∃ (i j : Fin N) (ω : Boltzmann.Velocity d), OverlapAtPair ε γ t i j ω

/-- Exactly-two discontinuity data are symmetric in the two labels. -/
theorem ExactlyDiscontinuousPairAt.swap {d N : ℕ} {γ : RawTrajectory d N}
    {t : ℝ} {i j : Fin N} (h : ExactlyDiscontinuousPairAt γ t i j) :
    ExactlyDiscontinuousPairAt γ t j i where
  distinct := h.distinct.symm
  first := h.second
  second := h.first
  only k := by
    rw [h.only]
    tauto

/-- Joint outgoing right limits are symmetric in the two labels. -/
theorem HasOutgoingPhasePairAt.swap {d N : ℕ} {γ : RawTrajectory d N}
    {i j : Fin N} {t : ℝ}
    {zPlus : Boltzmann.PhasePoint d × Boltzmann.PhasePoint d}
    (h : HasOutgoingPhasePairAt γ i j t zPlus) :
    HasOutgoingPhasePairAt γ j i t (zPlus.2, zPlus.1) := by
  unfold HasOutgoingPhasePairAt at h ⊢
  have hswap := continuous_swap.continuousAt.tendsto.comp h
  simpa [HasOutgoingPhasePairAt, Function.comp_def, Prod.swap] using hswap

/-- Reversing the particle order and the normal preserves the path-level
pre-collisional condition. -/
theorem precollisionalAt_swap_neg {d N : ℕ} {ε : ℝ}
    {γ : RawTrajectory d N} {t : ℝ} {i j : Fin N}
    {ω : Boltzmann.Velocity d} (h : PrecollisionalAt ε γ t i j ω) :
    PrecollisionalAt ε γ t j i (-ω) :=
  ⟨h.1.symm, precollisionalAtNormal_swap_neg h.2⟩

/-- A collision event is independent of the ordered naming of its pair. -/
theorem CollisionAtPair.swap {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N}
    {t : ℝ} {i j : Fin N} {ω : Boltzmann.Velocity d}
    (h : CollisionAtPair ε γ t i j ω) :
    CollisionAtPair ε γ t j i (-ω) where
  precollisional := precollisionalAt_swap_neg h.precollisional
  discontinuities := h.discontinuities.swap
  outgoing := by
    rw [phaseCollisionMap_swap_neg]
    exact h.outgoing.swap

/-- An overlap event is independent of the ordered naming of its pair. -/
theorem OverlapAtPair.swap {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N}
    {t : ℝ} {i j : Fin N} {ω : Boltzmann.Velocity d}
    (h : OverlapAtPair ε γ t i j ω) :
    OverlapAtPair ε γ t j i (-ω) where
  precollisional := precollisionalAt_swap_neg h.precollisional
  firstContinuous := h.secondContinuous
  secondContinuous := h.firstContinuous

/-- The same oriented pair at the same time cannot simultaneously be a
collision and an overlap. -/
theorem CollisionAtPair.not_overlapAtPair {d N : ℕ} {ε : ℝ}
    {γ : RawTrajectory d N} {t : ℝ} {i j : Fin N}
    {ω ω' : Boltzmann.Velocity d} (hc : CollisionAtPair ε γ t i j ω)
    (ho : OverlapAtPair ε γ t i j ω') : False :=
  hc.discontinuities.first ho.firstContinuous

end

end Boltzmann.HardSphere
