module

public import Boltzmann.HardSphere.ProfileFiniteFlightFragment
public import Boltzmann.HardSphere.ProfileCollisionPhasePropagation
public import Boltzmann.HardSphere.ProfileInitialCollisionFlight
public import Boltzmann.HardSphere.ProfileCollisionWallReflection
public import Mathlib.Data.Set.Card

/-!
# Joint actual finite-profile reflection and flight data

Locked source: arXiv:2408.07818v3, equations (1.2)--(1.3), Definition
3.7, Remark 4.2 and the COMPLETE Appendix A proof of Proposition 4.5(6),
printed pages 3--4, 27, 35 and 187--188. This assembles proved properties
of ONE genuine E certificate and its ORIGINAL closed-horizon profile
fiber. All ordered physical pairs and normals are chosen together on
the SAME increasing event index, whose size is the original fiber card.
The chosen closed fragment contains exactly those actual events.

The initial full flight includes both its endpoints. If its endpoints
coincide, this is only the incoming singleton identity. Adjacent and
final flights instead begin strictly AFTER the counted incoming event,
using the SAME chosen pair's genuine full outgoing update. Their right
endpoints are retained, as are every spectator, zero event, cut event
and collision at the original observation horizon. The derived terminal
is past every counted event but need not be past the original horizon.

Every chosen reflection has the original contact wall, its actual Frechet
derivative, squared full normal norm two, strictly incoming coefficient
and genuine full Euclidean outgoing limit. No supplied billiard record,
gradient, missing-event premise, two-sided fixed-profile germ or BFK
collision bound is an input. The external subcollection-bound and its
initial-boundary convention remain separate from this construction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ExtendedDynamicsCertificate

open Filter Set
open scoped InnerProductSpace NNReal Topology

noncomputable section

variable {d N : ℕ} {epsilon : ℝ} {initial : Configuration d N} {horizon : ℝ≥0}

/-- Jointly construct literal reflection data and all three full flight
pieces on a derived closed fragment. The actual event-set equality and
cardinality prevent either omitted boundary events or extra reflections.
All geometry and phases belong to the SAME chosen indexed physical pairs. -/
theorem exists_exact_profile_reflection_assembly
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (regular : RegularTrajectoryOn epsilon certificate.trajectory horizon)
    (preserved : ExtendedSeparationPreserved certificate)
    (profile : Finset (DistinctParticlePair N))
    (nonempty : 0 < (certificate.collisionTimeProfileFiber regular profile).card) :
    ∃ (terminal : ℝ≥0)
      (left right : Fin (certificate.collisionTimeProfileFiber regular profile).card → Fin N)
      (normal : Fin (certificate.collisionTimeProfileFiber regular profile).card → Velocity d),
      (∀ index, certificate.collisionTimeProfileFiberTime regular profile index < terminal) ∧
      (∀ time ∈ Icc (certificate.separatedProfileFirstTime profile) terminal,
        certificate.separatedPairProfile time = profile) ∧
      {time | time ∈ Icc (certificate.separatedProfileFirstTime profile) terminal ∧
          Boltzmann.HardSphere.CollisionAt epsilon certificate.trajectory time} =
        (certificate.collisionTimeProfileFiber regular profile : Set ℝ≥0) ∧
      ({time | time ∈ Icc (certificate.separatedProfileFirstTime profile) terminal ∧
          Boltzmann.HardSphere.CollisionAt epsilon certificate.trajectory time} : Set ℝ≥0).ncard =
        (certificate.collisionTimeProfileFiber regular profile).card ∧
      (∀ index, ∃ different : left index ≠ right index,
        CollisionAtPair epsilon certificate.trajectory
          (certificate.collisionTimeProfileFiberTime regular profile index)
          (left index) (right index) (normal index) ∧
        distinctParticlePair (left index) (right index) different ∈ profile ∧
        ContactAtNormal epsilon
          (configurationEuclideanPosition
            (certificate.trajectory (certificate.collisionTimeProfileFiberTime regular profile index))
            (left index))
          (configurationEuclideanPosition
            (certificate.trajectory (certificate.collisionTimeProfileFiberTime regular profile index))
            (right index)) (normal index) ∧
        euclideanPairSquaredSeparation (left index) (right index)
          (configurationEuclideanPosition
            (certificate.trajectory (certificate.collisionTimeProfileFiberTime regular profile index))) =
            epsilon ^ 2 ∧
        HasFDerivAt (euclideanPairSquaredSeparation (left index) (right index))
          ((2 * epsilon) • innerSL ℝ
            (configurationPairNormal (left index) (right index) (normal index)))
          (configurationEuclideanPosition
            (certificate.trajectory (certificate.collisionTimeProfileFiberTime regular profile index))) ∧
        ‖configurationPairNormal (left index) (right index) (normal index)‖ ^ 2 = 2 ∧
        ⟪configurationEuclideanVelocity
            (certificate.trajectory (certificate.collisionTimeProfileFiberTime regular profile index)),
          configurationPairNormal (left index) (right index) (normal index)⟫_ℝ < 0 ∧
        Tendsto (fun query => configurationEuclideanVelocity (certificate.trajectory query))
          (𝓝[Ioi (certificate.collisionTimeProfileFiberTime regular profile index)]
            (certificate.collisionTimeProfileFiberTime regular profile index))
          (𝓝 (configurationEuclideanVelocity
              (certificate.trajectory (certificate.collisionTimeProfileFiberTime regular profile index)) -
            (2 * ⟪configurationEuclideanVelocity
                (certificate.trajectory (certificate.collisionTimeProfileFiberTime regular profile index)),
              configurationPairNormal (left index) (right index) (normal index)⟫_ℝ /
                ‖configurationPairNormal (left index) (right index) (normal index)‖ ^ 2) •
              configurationPairNormal (left index) (right index) (normal index)))) ∧
      (∀ first : Fin (certificate.collisionTimeProfileFiber regular profile).card,
        first.val = 0 → ∀ time ∈ Icc (certificate.separatedProfileFirstTime profile)
          (certificate.collisionTimeProfileFiberTime regular profile first),
          certificate.trajectory time = fun particle =>
            Kinetic.freeTransport
              ((time : ℝ) - (certificate.separatedProfileFirstTime profile : ℝ))
              (certificate.trajectory (certificate.separatedProfileFirstTime profile) particle)) ∧
      (∀ first second : Fin (certificate.collisionTimeProfileFiber regular profile).card,
        first.val + 1 = second.val → ∀ time ∈ Ioc
          (certificate.collisionTimeProfileFiberTime regular profile first)
          (certificate.collisionTimeProfileFiberTime regular profile second),
          certificate.trajectory time = fun particle =>
            Kinetic.freeTransport
              ((time : ℝ) - (certificate.collisionTimeProfileFiberTime regular profile first : ℝ))
              (configurationCollisionUpdate
                (certificate.trajectory (certificate.collisionTimeProfileFiberTime regular profile first))
                (left first) (right first) (normal first) particle)) ∧
      (∀ last : Fin (certificate.collisionTimeProfileFiber regular profile).card,
        last.val + 1 = (certificate.collisionTimeProfileFiber regular profile).card →
          ∀ time ∈ Ioc (certificate.collisionTimeProfileFiberTime regular profile last) terminal,
            certificate.trajectory time = fun particle =>
              Kinetic.freeTransport
                ((time : ℝ) - (certificate.collisionTimeProfileFiberTime regular profile last : ℝ))
                (configurationCollisionUpdate
                  (certificate.trajectory (certificate.collisionTimeProfileFiberTime regular profile last))
                  (left last) (right last) (normal last) particle)) := by
  classical
  obtain ⟨terminal, eventsBefore, sameProfile, exactEvents⟩ :=
    certificate.exists_exact_closed_profile_fragment regular preserved profile nonempty
  choose left right normal different reflection using
    fun index => certificate.exists_euclidean_wall_reflection_at_profile_event regular profile index
  refine ⟨terminal, left, right, normal, eventsBefore, sameProfile, exactEvents, ?_, ?_, ?_, ?_, ?_⟩
  · rw [exactEvents]
    exact Set.ncard_coe_finset _
  · intro index
    exact ⟨different index, reflection index⟩
  · intro first isFirst time timeIn
    exact certificate.eq_freeTransport_before_first_profile_event
      regular preserved profile first isFirst timeIn
  · intro first second adjacent time timeIn
    exact certificate.eq_freeTransport_of_profile_adjacent
      regular preserved profile first second adjacent (reflection first).1 timeIn
  · intro last isLast time timeIn
    have noLater : ∀ query ∈ Ioc
        (certificate.collisionTimeProfileFiberTime regular profile last) terminal,
        ¬ Boltzmann.HardSphere.CollisionAt epsilon certificate.trajectory query := by
      intro query queryIn collision
      have lastIn := certificate.collisionTimeProfileFiberTime_spec regular profile last
      have startBeforeLast := certificate.separatedProfileFirstTime_le_of_mem lastIn.2
      have member : query ∈ {query | query ∈
          Icc (certificate.separatedProfileFirstTime profile) terminal ∧
          Boltzmann.HardSphere.CollisionAt epsilon certificate.trajectory query} :=
        ⟨⟨startBeforeLast.trans queryIn.1.le, queryIn.2⟩, collision⟩
      rw [exactEvents] at member
      obtain ⟨index, indexTime⟩ :=
        (certificate.exists_collisionTimeProfileFiberTime_iff regular profile).mpr
          ((certificate.mem_collisionTimeProfileFiber regular profile query).mp member)
      have lastBefore : last < index :=
        (certificate.strictMono_collisionTimeProfileFiberTime regular profile).lt_iff_lt.mp (by
          rw [indexTime]
          exact queryIn.1)
      change last.val < index.val at lastBefore
      have indexBound := index.isLt
      omega
    have interval : CollisionFreeInterval epsilon certificate.trajectory
        (certificate.collisionTimeProfileFiberTime regular profile last) terminal := by
      refine ⟨eventsBefore last, Set.disjoint_left.mpr ?_⟩
      intro query queryIn collision
      exact noLater query ⟨queryIn.1, queryIn.2.le⟩ collision
    exact certificate.eq_freeTransport_of_collisionFreeInterval_of_outgoing interval
      (certificate.admissible.tendsto_configurationCollisionUpdate_of_collisionAtPair
        (reflection last).1) timeIn

end

end Boltzmann.HardSphere.ExtendedDynamicsCertificate
