module

public import Boltzmann.HardSphere.ParticleCollisionFreeIntervalReader

/-!
# Initial particle-local free flight with all other collisions retained

Locked source: arXiv:2408.07818v3, equation (1.3), Definitions 3.7
and 3.15, and Appendix A, printed pages 27, 29--30 and 186--188.
At a time when this particle does not collide, its actual phase is
continuous even if another pair collides. The exact two-discontinuity
law and continuous positions derive this fact.

Consequently, before this particle's first event its phase is the exact
free transport of its initial value, INCLUDING the incoming first-event
endpoint. Noncollision at zero is needed only for a positive query; the
query-zero case is the original initial condition. No global noncollision,
finite event bound, supplied phase alignment or reduction is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Filter Set
open scoped NNReal Topology

noncomputable section

/-- Absence of this particle's event implies its actual phase continuity,
without excluding collisions of other particles at the same time. -/
theorem AdmissibleTrajectory.continuousAt_particle_of_not_particleCollisionAt
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    (admissible : AdmissibleTrajectory epsilon gamma)
    {particle : Fin N} {time : ℝ≥0}
    (noCollision : ¬ ParticleCollisionAt epsilon gamma particle time) :
    ContinuousAt (fun query => gamma query particle) time := by
  have velocityContinuous : VelocityContinuousAt gamma particle time := by
    by_contra discontinuous
    obtain ⟨first, second, normal, actual⟩ :=
      admissible.collisionLaw ⟨particle, discontinuous⟩
    apply noCollision
    rcases (actual.discontinuities.only particle).mp discontinuous with equal | equal
    · rw [equal]
      exact actual.firstParticleCollisionAt
    · rw [equal]
      exact actual.secondParticleCollisionAt
  simpa only [trajectoryPosition, trajectoryVelocity, Boltzmann.position,
    Boltzmann.velocity, Prod.mk.eta] using
      (admissible.positionContinuous particle).continuousAt.prodMk velocityContinuous

namespace ModifiedDynamicsCertificate

/-- Exact initial free flight up to the incoming query value. The hypothesis
excludes only this particle's events strictly before query, retaining a
possible event at query and every event on other physical particles. -/
theorem particle_eq_freeTransport_initial_of_no_prior_collision
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    {initial : Configuration d N}
    (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
    (particle : Fin N) (query : ℝ≥0)
    (noPrior : ∀ time : ℝ≥0, time < query →
      ¬ ParticleCollisionAt epsilon certificate.trajectory particle time) :
    certificate.trajectory query particle = Kinetic.freeTransport (query : ℝ) (initial particle) := by
  by_cases zero : query = 0
  · subst query
    simp only [NNReal.coe_zero, Kinetic.freeTransport_zero, certificate.initial]
  have positive : 0 < query := bot_lt_iff_ne_bot.mpr zero
  have interval : ParticleCollisionFreeInterval epsilon certificate.trajectory particle 0 query := by
    refine ⟨positive, Set.disjoint_left.mpr ?_⟩
    intro time inside event
    exact noPrior time inside.2 event
  have outgoing : Tendsto (fun time => certificate.trajectory time particle)
      (𝓝[Ioi 0] 0) (𝓝 (certificate.trajectory 0 particle)) :=
    (certificate.admissible.continuousAt_particle_of_not_particleCollisionAt
      (noPrior 0 positive)).continuousWithinAt.tendsto
  have reader := certificate.particle_eq_freeTransport_of_collisionFreeInterval_of_outgoing
    interval outgoing (show query ∈ Ioc 0 query from ⟨positive, le_rfl⟩)
  simpa only [NNReal.coe_zero, sub_zero, certificate.initial] using reader

end ModifiedDynamicsCertificate

end

end Boltzmann.HardSphere
