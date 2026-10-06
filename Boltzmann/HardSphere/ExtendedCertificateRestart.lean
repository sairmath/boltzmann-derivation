module

public import Boltzmann.HardSphere.BareExtendedCertificateRestart

/-!
# Restarting an actual E certificate away from a collision

Locked source: arXiv:2408.07818v3, Definition 4.1 and the proof of
Proposition 4.5(2) in Appendix A, printed pages 35 and 186--188.

The trajectory is literally the supplied certificate's time-translated path.
The E governing rule is constantly true, so no compatibility of translated
collision histories is assumed.  This constructs one actual certificate, not
a total realization, a uniqueness theorem, or a semigroup assertion.  The
explicit exclusion of a collision at the restart time respects the incoming
path-value convention at the new initial endpoint.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open scoped NNReal

noncomputable section

/-- Restart the same E trajectory at a noncollision time, retaining its
actual labels, collision law, and pointwise free-flight equation. -/
def ExtendedDynamicsCertificate.restart_of_not_collisionAt {d N : ℕ}
    {epsilon : ℝ} {initial : Boltzmann.Configuration d N}
    (certificate : ExtendedDynamicsCertificate epsilon initial) (start : ℝ≥0)
    (noCollision : ¬ CollisionAt epsilon certificate.trajectory start) :
    ExtendedDynamicsCertificate epsilon (certificate.trajectory start) := by
  let shifted : RawTrajectory d N := rawTrajectoryTimeShift certificate.trajectory start
  have admissible : AdmissibleTrajectory epsilon shifted :=
    certificate.admissible.timeShift_of_not_collisionAt start noCollision
  refine
    { dimension_at_least_two := certificate.dimension_at_least_two
      diameter_positive := certificate.diameter_positive
      trajectory := shifted
      admissible := admissible
      initial := ?_
      collision_iff_enabled := ?_
      freeFlight := ?_ }
  · exact rawTrajectoryTimeShift_zero certificate.trajectory start
  · intro time pair
    constructor
    · intro collision
      exact ⟨collision.precollisional, rfl⟩
    · rintro ⟨pre, _⟩
      have originalPre : ParticlePairPrecollisionalAt epsilon certificate.trajectory
          (time + start) pair := pre
      obtain ⟨first, second, omega, pairEq, collision⟩ :=
        (certificate.pairCollision_iff_precollisional (time + start) pair).mpr originalPre
      have positive : 0 < time := by
        apply pos_iff_ne_zero.mpr
        intro zero
        apply noCollision
        exact ⟨first, second, omega, by simpa only [zero, zero_add] using collision⟩
      exact ⟨first, second, omega, pairEq,
        collision.timeShift_of_pos start time positive⟩
  · intro i time noEnabled
    have originalNoPartner : ¬ ∃ (j : Fin N) (different : i ≠ j),
        ParticlePairPrecollisionalAt epsilon certificate.trajectory (time + start)
          (distinctParticlePair i j different) := by
      rintro ⟨j, different, pre⟩
      apply noEnabled
      exact ⟨j, different, pre, rfl⟩
    exact OriginalFreeFlightAt.timeShift start time
      (certificate.freeFlight_of_no_precollisionalPartner i (time + start)
        originalNoPartner)

/-- The restart constructor stores the literal translated path at every
time, not an independently chosen extension with the same initial value. -/
@[simp]
theorem ExtendedDynamicsCertificate.restart_of_not_collisionAt_trajectory_apply
    {d N : ℕ} {epsilon : ℝ} {initial : Boltzmann.Configuration d N}
    (certificate : ExtendedDynamicsCertificate epsilon initial) (start : ℝ≥0)
    (noCollision : ¬ CollisionAt epsilon certificate.trajectory start) (time : ℝ≥0) :
    (certificate.restart_of_not_collisionAt start noCollision).trajectory time =
      certificate.trajectory (time + start) := rfl

end

end Boltzmann.HardSphere
