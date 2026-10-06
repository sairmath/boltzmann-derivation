module

public import Boltzmann.HardSphere.ExtendedStrictInitialSeparation
public import Boltzmann.HardSphere.OriginalFlow

/-!
# Actual E trajectories satisfy the original dynamics from strict initial data

Locked source: arXiv:2408.07818v3, Definition 1.1 and Proposition 1.2,
the exceptional-set convention on printed page 5, Remark 4.2, Proposition
4.5(2), and its COMPLETE Appendix A proof, printed pages 3--5, 35 and
186--188. Appendix A uses strict initial separation to obtain the original
closed non-overlap invariant before identifying the E and O trajectories.

The proved finite-horizon E invariant supplies BOTH non-overlap and an actual
collision at every contact. The latter is retained here: non-overlap alone
would not discharge the original all-contact collision rule, especially at
initial time. Uniqueness of the oriented contact normal identifies the
original rule's specified normal with the actual E collision's normal.

All other original path fields follow from the existing admissibility and
pointwise free-flight laws. The second theorem applies the supplied original
flow certificate's actual trajectory uniqueness; it does not construct such
a flow certificate. No two-sided trajectory, matching-contact hypothesis,
additional singularity assumption, AE conclusion, transport-operator claim,
or pointwise assertion for arbitrary non-strict initial data is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open scoped NNReal

noncomputable section

/-- A genuine E certificate with finite collision histories and strict
initial pair separation satisfies every original Definition 1.1 path field,
with unchanged incoming values and actual outgoing pair limits. -/
theorem ExtendedDynamicsCertificate.originalHardSphereTrajectory_of_strict_initial
    {d N : ℕ} {epsilon : ℝ} {initial : Configuration d N}
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (finite : ∀ horizon : ℝ≥0,
      (collisionTimesUpTo epsilon certificate.trajectory horizon).Finite)
    (strictInitial : ∀ i j : Fin N, i ≠ j →
      epsilon < dist (position (initial i)) (position (initial j))) :
    OriginalHardSphereTrajectory epsilon initial certificate.trajectory := by
  have forget {time : ℝ≥0} {i j : Fin N} {normal : Velocity d}
      (collision : CollisionAtPair epsilon certificate.trajectory time i j normal) :
      OriginalCollisionAtPair epsilon certificate.trajectory time i j normal := {
    distinct := collision.precollisional.1
    contact := collision.precollisional.2.1
    firstDiscontinuous := collision.discontinuities.first
    secondDiscontinuous := collision.discontinuities.second
    outgoing := collision.outgoing }
  refine {
    initial := certificate.initial
    remainsNonoverlapping := certificate.nonoverlap_of_strict_initial finite strictInitial
    positionContinuous := certificate.admissible.positionContinuous
    velocityLeftContinuous := certificate.admissible.velocityLeftContinuous
    contact_is_collision := ?_
    particleCollision_iff_velocityDiscontinuous := ?_
    freeFlight := certificate.originalFreeFlightTrajectory }
  · intro time i j normal different contact
    have invariant :=
      certificate.nonoverlap_and_contacts_collide_on_finite_horizon_of_strict_initial
        (finite time) strictInitial (show time ≤ time from le_rfl)
    obtain ⟨actualNormal, collision⟩ := invariant.2 i j
      ⟨different, contactAtNormal_dist certificate.diameter_positive.le contact⟩
    have sameNormal : actualNormal = normal :=
      contactAtNormal_normal_unique certificate.diameter_positive.ne'
        collision.precollisional.2.1 contact
    exact sameNormal ▸ forget collision
  · intro i time
    constructor
    · rintro ⟨j, normal, collision⟩
      exact collision.firstDiscontinuous
    · intro discontinuous
      obtain ⟨j, k, normal, collision⟩ :=
        certificate.admissible.collisionLaw ⟨i, discontinuous⟩
      rcases (collision.discontinuities.only i).mp discontinuous with equal | equal
      · subst j
        exact ⟨k, normal, forget collision⟩
      · subst k
        exact ⟨j, -normal, forget collision.swap⟩

/-- On the supplied original regular domain, the SAME actual E trajectory
equals the selected O trajectory as a whole nonnegative-time function.
Only the already supplied original trajectory uniqueness is used. -/
theorem ExtendedDynamicsCertificate.trajectory_eq_original_of_strict_initial
    {d N : ℕ} {epsilon bound : ℝ}
    (original : OriginalHardSphereFlowCertificate d N epsilon bound)
    (initial : OriginalRegularConfiguration d N epsilon original.exceptional)
    (certificate : ExtendedDynamicsCertificate epsilon (initial : Configuration d N))
    (finite : ∀ horizon : ℝ≥0,
      (collisionTimesUpTo epsilon certificate.trajectory horizon).Finite)
    (strictInitial : ∀ i j : Fin N, i ≠ j →
      epsilon < dist (position ((initial : Configuration d N) i))
        (position ((initial : Configuration d N) j))) :
    certificate.trajectory = original.trajectory initial :=
  original.trajectory_unique initial certificate.trajectory
    (certificate.originalHardSphereTrajectory_of_strict_initial finite strictInitial)

end

end Boltzmann.HardSphere
