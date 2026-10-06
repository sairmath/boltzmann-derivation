module

public import Boltzmann.HardSphere.ModifiedDynamics

/-!
# Extended hard-sphere dynamics

This file formalizes paper Definition 4.1 and the first assertion of Remark
4.2.  The extended dynamics, or E-dynamics, is exactly the modified dynamics
of Definition 3.15 whose governing property is constantly true.  Thus a
certified E-trajectory collides exactly when the pre-collisional condition is
satisfied.

Definition 4.1 does not itself construct a trajectory for every initial
configuration.  Remark 4.2 and Proposition 4.5 record additional separation,
almost-everywhere well-definedness, comparison, semigroup,
integral-preservation, and collision-count claims.  Consequently, total
realizations remain explicit data here, and the unproved almost-everywhere and
separation conclusions are exposed as named propositions rather than assumed
facts.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

/-! ## Definition 4.1 -/

/-- Definition 4.1's governing property `Pro(gamma,p,p') = True`.

The arguments are retained, even though the value ignores them, so this is
literally an instance of `ModifiedGoverningProperty` rather than a separate
dynamics interface. -/
def extendedGoverningProperty (d N : ℕ) (epsilon : ℝ) :
    ModifiedGoverningProperty d N epsilon :=
  fun _time _history _pair => true

@[simp]
theorem extendedGoverningProperty_apply {d N : ℕ} {epsilon : ℝ}
    (t : ℝ≥0) (history : AdmissibleHistory d N epsilon t)
    (pair : DistinctParticlePair N) :
    extendedGoverningProperty d N epsilon t history pair = true :=
  rfl

/-- A candidate E-trajectory from `z0`: precisely a Definition-3.15
certificate with the Definition-4.1 constant-true governing property. -/
abbrev ExtendedDynamicsCertificate {d N : ℕ} (epsilon : ℝ)
    (z0 : Boltzmann.Configuration d N) :=
  ModifiedDynamicsCertificate epsilon
    (extendedGoverningProperty d N epsilon) z0

/-- The trajectory denoted `z^E(t)` in Definition 4.1, obtained from an
explicit certificate. -/
def extendedTrajectory {d N : ℕ} {epsilon : ℝ}
    {z0 : Boltzmann.Configuration d N}
    (certificate : ExtendedDynamicsCertificate epsilon z0) :
    RawTrajectory d N :=
  certificate.trajectory

@[simp]
theorem extendedTrajectory_apply {d N : ℕ} {epsilon : ℝ}
    {z0 : Boltzmann.Configuration d N}
    (certificate : ExtendedDynamicsCertificate epsilon z0) (t : ℝ≥0) :
    extendedTrajectory certificate t = certificate.trajectory t :=
  rfl

@[simp]
theorem extendedTrajectory_zero {d N : ℕ} {epsilon : ℝ}
    {z0 : Boltzmann.Configuration d N}
    (certificate : ExtendedDynamicsCertificate epsilon z0) :
    extendedTrajectory certificate 0 = z0 :=
  certificate.initial

/-! ## The exact constant-true collision gate -/

/-- For E-dynamics the gate from Definition 3.15(2b) is equivalent to the
pre-collisional condition alone. -/
theorem ExtendedDynamicsCertificate.collisionEnabled_iff_precollisional
    {d N : ℕ} {epsilon : ℝ} {z0 : Boltzmann.Configuration d N}
    (certificate : ExtendedDynamicsCertificate epsilon z0)
    (t : ℝ≥0) (pair : DistinctParticlePair N) :
    ModifiedCollisionEnabledAt (extendedGoverningProperty d N epsilon)
        certificate.trajectory certificate.admissible t pair ↔
      ParticlePairPrecollisionalAt epsilon certificate.trajectory t pair := by
  simp [ModifiedCollisionEnabledAt]

/-- Remark 4.2's first assertion: in a certified E-trajectory an unordered
pair collides exactly when it satisfies the paper's non-strict
pre-collisional condition. -/
theorem ExtendedDynamicsCertificate.pairCollision_iff_precollisional
    {d N : ℕ} {epsilon : ℝ} {z0 : Boltzmann.Configuration d N}
    (certificate : ExtendedDynamicsCertificate epsilon z0)
    (t : ℝ≥0) (pair : DistinctParticlePair N) :
    ParticlePairCollisionAt epsilon certificate.trajectory t pair ↔
      ParticlePairPrecollisionalAt epsilon certificate.trajectory t pair := by
  simpa using certificate.pairCollision_iff t pair

/-- Ordered-label form of the E-dynamics collision rule.  The oriented normal
remains existential on both sides, exactly as in Definitions 3.7 and 3.15. -/
theorem ExtendedDynamicsCertificate.exists_collisionAtPair_iff_precollisional
    {d N : ℕ} {epsilon : ℝ} {z0 : Boltzmann.Configuration d N}
    (certificate : ExtendedDynamicsCertificate epsilon z0)
    (t : ℝ≥0) {i j : Fin N} (hij : i ≠ j) :
    (∃ omega : Boltzmann.Velocity d,
      CollisionAtPair epsilon certificate.trajectory t i j omega) ↔
      ∃ omega : Boltzmann.Velocity d,
        PrecollisionalAt epsilon certificate.trajectory t i j omega := by
  simpa using certificate.exists_collisionAtPair_iff t hij

/-- Event-level form of the same rule: an E-collision occurs at `t` exactly
when some distinct ordered pair has an oriented pre-collision witness. -/
theorem ExtendedDynamicsCertificate.collisionAt_iff_exists_precollisional
    {d N : ℕ} {epsilon : ℝ} {z0 : Boltzmann.Configuration d N}
    (certificate : ExtendedDynamicsCertificate epsilon z0) (t : ℝ≥0) :
    CollisionAt epsilon certificate.trajectory t ↔
      ∃ (i j : Fin N) (omega : Boltzmann.Velocity d),
        PrecollisionalAt epsilon certificate.trajectory t i j omega := by
  constructor
  · rintro ⟨i, j, omega, collision⟩
    exact ⟨i, j, omega, collision.precollisional⟩
  · rintro ⟨i, j, omega, precollisional⟩
    obtain ⟨nu, collision⟩ :=
      (certificate.exists_collisionAtPair_iff_precollisional t
        precollisional.1).2 ⟨omega, precollisional⟩
    exact ⟨i, j, nu, collision⟩

/-- E-dynamics has no overlap events: an overlap's pre-collisional witness
would trigger a collision of the same unordered pair, contradicting the
continuous-velocity clause in Definition 3.7(3). -/
theorem ExtendedDynamicsCertificate.not_overlapAt
    {d N : ℕ} {epsilon : ℝ} {z0 : Boltzmann.Configuration d N}
    (certificate : ExtendedDynamicsCertificate epsilon z0) (t : ℝ≥0) :
    ¬ OverlapAt epsilon certificate.trajectory t := by
  rintro ⟨i, j, omega, overlap⟩
  have hij : i ≠ j := overlap.precollisional.1
  have prePair : ParticlePairPrecollisionalAt epsilon
      certificate.trajectory t (distinctParticlePair i j hij) :=
    (particlePairPrecollisionalAt_distinctParticlePair_iff hij).2
      ⟨omega, overlap.precollisional⟩
  have collisionPair : ParticlePairCollisionAt epsilon certificate.trajectory t
      (distinctParticlePair i j hij) :=
    (certificate.pairCollision_iff_precollisional t
      (distinctParticlePair i j hij)).2 prePair
  obtain ⟨nu, collision⟩ :=
    (particlePairCollisionAt_distinctParticlePair_iff hij).1 collisionPair
  exact collision.not_overlapAtPair overlap

/-- Particle `i` has an E-dynamics collision gate at `t` precisely when it
has a pre-collisional partner at that time. -/
theorem ExtendedDynamicsCertificate.particleEnabled_iff_exists_precollisional
    {d N : ℕ} {epsilon : ℝ} {z0 : Boltzmann.Configuration d N}
    (certificate : ExtendedDynamicsCertificate epsilon z0)
    (i : Fin N) (t : ℝ≥0) :
    ModifiedParticleEnabledAt (extendedGoverningProperty d N epsilon)
        certificate.trajectory certificate.admissible i t ↔
      ∃ (j : Fin N) (hij : i ≠ j),
        ParticlePairPrecollisionalAt epsilon certificate.trajectory t
          (distinctParticlePair i j hij) := by
  simp only [ModifiedParticleEnabledAt,
    certificate.collisionEnabled_iff_precollisional]

/-- Definition 3.15(2c), specialized to E-dynamics: if particle `i` has no
pre-collisional partner, it obeys the pointwise free-flight equation (1.3). -/
theorem ExtendedDynamicsCertificate.freeFlight_of_no_precollisionalPartner
    {d N : ℕ} {epsilon : ℝ} {z0 : Boltzmann.Configuration d N}
    (certificate : ExtendedDynamicsCertificate epsilon z0)
    (i : Fin N) (t : ℝ≥0)
    (hfree : ¬ ∃ (j : Fin N) (hij : i ≠ j),
      ParticlePairPrecollisionalAt epsilon certificate.trajectory t
        (distinctParticlePair i j hij)) :
    ModifiedFreeFlightAt certificate.trajectory i t := by
  apply certificate.freeFlight i t
  rw [certificate.particleEnabled_iff_exists_precollisional]
  exact hfree

/-! ## Explicit realization boundaries and source-facing flow names -/

/-- Well-definedness of E-dynamics at one ambient initial configuration.
This is a target proposition, not a construction supplied by Definition 4.1. -/
abbrev ExtendedDynamicsWellDefinedAt {d N : ℕ} (epsilon : ℝ)
    (z0 : Boltzmann.Configuration d N) : Prop :=
  ModifiedDynamicsWellDefinedAt epsilon
    (extendedGoverningProperty d N epsilon) z0

/-- Proposition 4.5(1)'s almost-everywhere well-definedness target for
E-dynamics.  No proof is claimed in this Definition-4.1 module. -/
abbrev ExtendedDynamicsWellDefinedAE (d N : ℕ) (epsilon : ℝ) : Prop :=
  ModifiedDynamicsWellDefinedAE epsilon
    (extendedGoverningProperty d N epsilon)

/-- A supplied total choice of certified E-trajectories.  Its existence is
strictly stronger than Definition 4.1 and therefore remains explicit data. -/
abbrev ExtendedDynamicsRealization (d N : ℕ) (epsilon : ℝ) :=
  ModifiedDynamicsRealization epsilon
    (extendedGoverningProperty d N epsilon)

/-- The E-flow map `H_N^E(t)`, as the exact Definition-3.15 flow map for a
supplied E-dynamics realization. -/
def extendedFlowMap {d N : ℕ} {epsilon : ℝ}
    (realization : ExtendedDynamicsRealization d N epsilon) (t : ℝ≥0) :
    Boltzmann.Configuration d N → Boltzmann.Configuration d N :=
  modifiedFlowMap realization t

@[simp]
theorem extendedFlowMap_apply {d N : ℕ} {epsilon : ℝ}
    (realization : ExtendedDynamicsRealization d N epsilon) (t : ℝ≥0)
    (z0 : Boltzmann.Configuration d N) :
    extendedFlowMap realization t z0 =
      extendedTrajectory (realization.certificate z0) t :=
  rfl

@[simp]
theorem extendedFlowMap_zero {d N : ℕ} {epsilon : ℝ}
    (realization : ExtendedDynamicsRealization d N epsilon)
    (z0 : Boltzmann.Configuration d N) :
    extendedFlowMap realization 0 z0 = z0 :=
  modifiedFlowMap_zero realization z0

/-! ## Remark 4.2's remaining dynamical claim -/

/-- The literal one-way separation assertion in Remark 4.2: once a pair's
distance is at least `epsilon`, it remains at least `epsilon` at every later
time. -/
def ExtendedSeparationPreserved {d N : ℕ} {epsilon : ℝ}
    {z0 : Boltzmann.Configuration d N}
    (certificate : ExtendedDynamicsCertificate epsilon z0) : Prop :=
  ∀ (i j : Fin N), i ≠ j → ∀ (s t : ℝ≥0), s ≤ t →
    epsilon ≤ dist
      (Boltzmann.position (certificate.trajectory s i))
      (Boltzmann.position (certificate.trajectory s j)) →
    epsilon ≤ dist
      (Boltzmann.position (certificate.trajectory t i))
      (Boltzmann.position (certificate.trajectory t j))

/-- Remark 4.2's separation obligation for every trajectory in a supplied
realization.  It is deliberately a proposition rather than a field of
`ExtendedDynamicsRealization`, because Definition 4.1 does not assume it. -/
def ExtendedRealizationPreservesSeparation {d N : ℕ} {epsilon : ℝ}
    (realization : ExtendedDynamicsRealization d N epsilon) : Prop :=
  ∀ z0 : Boltzmann.Configuration d N,
    ExtendedSeparationPreserved (realization.certificate z0)

end

end Boltzmann.HardSphere
