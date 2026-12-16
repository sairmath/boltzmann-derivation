module

public import Boltzmann.HardSphere.ProfileCollisionConsecutiveGaps
public import Boltzmann.HardSphere.EuclideanConfigurationCollisionReflection
public import Boltzmann.HardSphere.EuclideanPairWallDerivative

/-!
# Genuine Euclidean wall reflections at actual profile events

Locked source: arXiv:2408.07818v3, equation (1.2), Definition 3.7,
Remark 4.2, and the COMPLETE Appendix A proof of Proposition 4.5(6),
printed pages 27, 35 and 187--188. Each event below is an ORIGINAL
closed-horizon profile-fiber event. Its actual collision supplies the
ordered physical labels, original unit normal and genuine outgoing limit.

The same pair belongs to its actual physical profile. In the full
Euclidean configuration space its position lies on the literal squared
pair-separation wall. The actual wall derivative is the pair-normal
functional with factor `2 * epsilon`; this is not an assumed gradient.
The full pair normal has squared norm two. Its incoming Euclidean velocity
coefficient is STRICTLY negative, derived from the actual velocity jump
and the original non-strict pre-collisional predicate. The genuine full
outgoing Euclidean velocity is its specular reflection, with every
spectator coordinate retained.

Zero-time events, horizon events and events at profile transitions are
included. No separation-persistence premise is needed for this eventwise
result. No arbitrary orientation equality, two-sided fixed-profile germ,
billiard assumption record, BFK input or collision-count bound is supplied.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ExtendedDynamicsCertificate

open Filter Set
open scoped InnerProductSpace NNReal Topology

noncomputable section

variable {d N : ℕ} {epsilon : ℝ} {initial : Configuration d N} {horizon : ℝ≥0}

/-- Every ORIGINAL indexed profile collision has actual wall geometry,
a strictly incoming full Euclidean normal coefficient, and the genuine
full specular outgoing limit. All labels and geometry are derived from
the same physical event; the theorem does not assume reflection data. -/
theorem exists_euclidean_wall_reflection_at_profile_event
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (regular : RegularTrajectoryOn epsilon certificate.trajectory horizon)
    (profile : Finset (DistinctParticlePair N))
    (index : Fin (certificate.collisionTimeProfileFiber regular profile).card) :
    let time := certificate.collisionTimeProfileFiberTime regular profile index
    let state := certificate.trajectory time
    ∃ (first second : Fin N) (normal : Velocity d) (different : first ≠ second),
      CollisionAtPair epsilon certificate.trajectory time first second normal ∧
      distinctParticlePair first second different ∈ profile ∧
      ContactAtNormal epsilon (configurationEuclideanPosition state first)
        (configurationEuclideanPosition state second) normal ∧
      euclideanPairSquaredSeparation first second (configurationEuclideanPosition state) =
        epsilon ^ 2 ∧
      HasFDerivAt (euclideanPairSquaredSeparation first second)
        ((2 * epsilon) • innerSL ℝ (configurationPairNormal first second normal))
        (configurationEuclideanPosition state) ∧
      ‖configurationPairNormal first second normal‖ ^ 2 = 2 ∧
      ⟪configurationEuclideanVelocity state,
        configurationPairNormal first second normal⟫_ℝ < 0 ∧
      Tendsto (fun query => configurationEuclideanVelocity (certificate.trajectory query))
        (𝓝[Ioi time] time)
        (𝓝 (configurationEuclideanVelocity state -
          (2 * ⟪configurationEuclideanVelocity state,
            configurationPairNormal first second normal⟫_ℝ /
              ‖configurationPairNormal first second normal‖ ^ 2) •
            configurationPairNormal first second normal)) := by
  dsimp only
  have eventSpec := certificate.collisionTimeProfileFiberTime_spec regular profile index
  obtain ⟨first, second, normal, collision⟩ := eventSpec.1.1
  have different : first ≠ second := collision.discontinuities.distinct
  have pairCollision : ParticlePairCollisionAt epsilon certificate.trajectory
      (certificate.collisionTimeProfileFiberTime regular profile index)
      (distinctParticlePair first second different) :=
    ⟨first, second, normal, rfl, collision⟩
  have selected : distinctParticlePair first second different ∈ profile :=
    ((certificate.pairCollision_iff_selectedProfile_precollisional eventSpec.2
      (distinctParticlePair first second different)).mp pairCollision).1
  have contact : ContactAtNormal epsilon
      (configurationEuclideanPosition
        (certificate.trajectory (certificate.collisionTimeProfileFiberTime regular profile index)) first)
      (configurationEuclideanPosition
        (certificate.trajectory (certificate.collisionTimeProfileFiberTime regular profile index)) second)
      normal := collision.precollisional.2.1
  refine ⟨first, second, normal, different, collision, selected, contact, ?_, ?_, ?_, ?_, ?_⟩
  · exact euclideanPairSquaredSeparation_eq_radius_sq_of_contact
      first second epsilon _ normal contact
  · exact hasFDerivAt_euclideanPairSquaredSeparation_of_contact
      first second epsilon _ normal contact.1
  · exact norm_sq_configurationPairNormal first second normal different contact.2
  · rw [inner_configurationPairNormal]
    exact collisionCoefficient_lt_zero_of_collisionAtPair certificate.admissible collision
  · exact certificate.admissible.tendsto_configurationEuclideanVelocity_specular_of_collisionAtPair
      collision

end

end Boltzmann.HardSphere.ExtendedDynamicsCertificate
