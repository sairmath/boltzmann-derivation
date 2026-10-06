module

public import Boltzmann.HardSphere.ExtendedSeparationFinite
public import Boltzmann.HardSphere.ParticleInitialFreeFlight

/-!
# Arbitrary-start E separation from actual-event third-contact exclusion

Locked source: arXiv:2408.07818v3, Definitions 3.7 and 4.1, Remark 4.2,
and the COMPLETE Proposition 4.5 proof in Appendix A, printed pages 27,
35 and 186--188. Distances and event values retain the original non-strict
separation and incoming conventions.

Only ACTUAL collisions are required to have no third-particle radius
contact with either participant. A touching pair that does not collide
therefore has continuous velocities: a jump of either particle would give
an actual collision involving it, whose other participant either is the
tested partner or contradicts the third-contact exclusion. The original
E iff rule then gives the outgoing radial sign of that continuous contact.

This replaces the global contact-matching premise in the existing interval
argument. The indispensable contact propagation and strict-to-contact
argument are repeated with this weaker boundary law; the existing actual
pair-collision separation and finite-break propagation are reused.
Unrelated simultaneous outward spectator contacts need not form a matching.

The final theorem allows arbitrary initial configurations and arbitrary
starting times, assumes separation only for the tested pair at that time,
and retains both endpoints. Actual collision finiteness and the displayed
actual-event exclusion remain explicit deterministic inputs. No AE law,
stronger Alexander field, all-contact matching, no-grazing hypothesis,
trajectory existence or conclusion-shaped separation premise is supplied.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Filter Set
open scoped NNReal InnerProductSpace Topology

noncomputable section

/-- An actual touching pair which does not itself collide has continuous
first-particle velocity, provided actual collisions exclude third contacts.
No condition on contacts among noncolliding particles is required. -/
theorem ExtendedDynamicsCertificate.velocityContinuousAt_of_contact_of_no_pairCollision_of_noThirdContact
    {d N : ℕ} {epsilon : ℝ} {initial : Configuration d N}
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    {a : ℝ≥0} {i j : Fin N}
    (noThird : ∀ (first second third : Fin N) (normal : Velocity d),
      CollisionAtPair epsilon certificate.trajectory a first second normal →
      first ≠ third → second ≠ third →
        dist (position (certificate.trajectory a third))
          (position (certificate.trajectory a first)) ≠ epsilon ∧
        dist (position (certificate.trajectory a third))
          (position (certificate.trajectory a second)) ≠ epsilon)
    (contact : ActiveContact epsilon (certificate.trajectory a) i j)
    (noCollision : ¬ ∃ normal : Velocity d,
      CollisionAtPair epsilon certificate.trajectory a i j normal) :
    VelocityContinuousAt certificate.trajectory i a := by
  have noParticle : ¬ ParticleCollisionAt epsilon certificate.trajectory i a := by
    rintro ⟨partner, normal, collision⟩
    have different : partner ≠ j := by
      intro equal
      subst partner
      exact noCollision ⟨normal, collision⟩
    exact (noThird i partner j normal collision contact.1 different).1
      (activeContact_symm contact).2
  exact (certificate.admissible.continuousAt_particle_of_not_particleCollisionAt
    noParticle).snd

private theorem separated_from_continuous_postcontact
    {d N : ℕ} {epsilon : ℝ} {initial : Configuration d N}
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    {a b t : ℝ≥0} {i j : Fin N} {normal : Velocity d}
    (interval : CollisionFreeInterval epsilon certificate.trajectory a b)
    (post : PostcollisionalAtNormal epsilon
      (certificate.trajectory a i) (certificate.trajectory a j) normal)
    (first : VelocityContinuousAt certificate.trajectory i a)
    (second : VelocityContinuousAt certificate.trajectory j a)
    (timeIn : t ∈ Icc a b) :
    epsilon ≤ dist (position (certificate.trajectory t i))
      (position (certificate.trajectory t j)) := by
  have firstOutgoing : HasOutgoingVelocityAt certificate.trajectory i a
      (velocity (certificate.trajectory a i)) := first.continuousWithinAt
  have secondOutgoing : HasOutgoingVelocityAt certificate.trajectory j a
      (velocity (certificate.trajectory a j)) := second.continuousWithinAt
  have firstPosition :=
    (certificate.freeFlightTrajectory i (interval.particle i)).position_eq_from_outgoing
      interval.1 (certificate.admissible.positionContinuous i) firstOutgoing timeIn
  have secondPosition :=
    (certificate.freeFlightTrajectory j (interval.particle j)).position_eq_from_outgoing
      interval.1 (certificate.admissible.positionContinuous j) secondOutgoing timeIn
  have separated := post.freeTransport_separated
    (sub_nonneg.mpr (show (a : ℝ) ≤ t from timeIn.1))
  change epsilon ≤ dist (trajectoryPosition certificate.trajectory i t)
    (trajectoryPosition certificate.trajectory j t)
  rw [firstPosition, secondPosition]
  exact separated

private theorem postcontact_of_no_pairCollision
    {d N : ℕ} {epsilon : ℝ} {initial : Configuration d N}
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    {a : ℝ≥0} {i j : Fin N} {normal : Velocity d}
    (different : i ≠ j)
    (contact : ContactAtNormal epsilon
      (position (certificate.trajectory a i))
      (position (certificate.trajectory a j)) normal)
    (noCollision : ¬ ∃ actualNormal : Velocity d,
      CollisionAtPair epsilon certificate.trajectory a i j actualNormal) :
    PostcollisionalAtNormal epsilon
      (certificate.trajectory a i) (certificate.trajectory a j) normal := by
  refine ⟨contact, le_of_lt ?_⟩
  apply lt_of_not_ge
  intro incoming
  apply noCollision
  exact (certificate.exists_collisionAtPair_iff_precollisional a different).2
    ⟨normal, different, contact, incoming⟩

/-- Separation on the actual next collision-free open interval, including
both endpoints. Only collisions at the incoming left endpoint need exclude
third contacts; no matching condition is imposed on the whole contact graph. -/
theorem ExtendedDynamicsCertificate.separated_on_collisionFreeInterval_of_noThirdContact
    {d N : ℕ} {epsilon : ℝ} {initial : Configuration d N}
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    {a b t : ℝ≥0} {i j : Fin N}
    (interval : CollisionFreeInterval epsilon certificate.trajectory a b)
    (noThird : ∀ (first second third : Fin N) (normal : Velocity d),
      CollisionAtPair epsilon certificate.trajectory a first second normal →
      first ≠ third → second ≠ third →
        dist (position (certificate.trajectory a third))
          (position (certificate.trajectory a first)) ≠ epsilon ∧
        dist (position (certificate.trajectory a third))
          (position (certificate.trajectory a second)) ≠ epsilon)
    (different : i ≠ j)
    (separated : epsilon ≤ dist (position (certificate.trajectory a i))
      (position (certificate.trajectory a j)))
    (timeIn : t ∈ Icc a b) :
    epsilon ≤ dist (position (certificate.trajectory t i))
      (position (certificate.trajectory t j)) := by
  rcases lt_or_eq_of_le separated with strict | equal
  · by_contra failed
    have overlapped := lt_of_not_ge failed
    let distance : ℝ≥0 → ℝ := fun u =>
      dist (trajectoryPosition certificate.trajectory i u)
        (trajectoryPosition certificate.trajectory j u)
    have continuous : Continuous distance :=
      (certificate.admissible.positionContinuous i).dist
        (certificate.admissible.positionContinuous j)
    obtain ⟨r, between, radius⟩ := intermediate_value_Icc' timeIn.1 continuous.continuousOn
      (show epsilon ∈ Icc (distance t) (distance a) from ⟨overlapped.le, separated⟩)
    have notLeft : r ≠ a := by
      intro equal
      subst r
      exact (ne_of_gt strict) radius
    have notQuery : r ≠ t := by
      intro equal
      subst r
      exact (ne_of_lt overlapped) radius
    have afterLeft : a < r := lt_of_le_of_ne between.1 notLeft.symm
    have beforeQuery : r < t := lt_of_le_of_ne between.2 notQuery
    have noCollision : ¬ CollisionAt epsilon certificate.trajectory r := by
      intro collision
      exact Set.disjoint_left.mp interval.2
        ⟨afterLeft, beforeQuery.trans_le timeIn.2⟩ collision
    have continuousVelocity (particle : Fin N) :
        VelocityContinuousAt certificate.trajectory particle r := by
      by_contra discontinuous
      exact noCollision (certificate.admissible.collisionLaw ⟨particle, discontinuous⟩)
    have subinterval : CollisionFreeInterval epsilon certificate.trajectory r b :=
      ⟨beforeQuery.trans_le timeIn.2, interval.2.mono_left (by
        intro u between
        exact ⟨afterLeft.trans between.1, between.2⟩)⟩
    obtain ⟨normal, contact⟩ :=
      (exists_contactAtNormal_iff_dist_eq certificate.diameter_positive _ _).2 radius
    have post := postcontact_of_no_pairCollision certificate different contact (by
      rintro ⟨actualNormal, collision⟩
      exact noCollision ⟨i, j, actualNormal, collision⟩)
    exact not_lt_of_ge (separated_from_continuous_postcontact certificate subinterval
      post (continuousVelocity i) (continuousVelocity j) ⟨beforeQuery.le, timeIn.2⟩) overlapped
  · have contact : ActiveContact epsilon (certificate.trajectory a) i j :=
      ⟨different, equal.symm⟩
    by_cases collision : ∃ normal : Velocity d,
        CollisionAtPair epsilon certificate.trajectory a i j normal
    · obtain ⟨normal, collision⟩ := collision
      exact certificate.separated_after_pairCollision collision interval timeIn
    · obtain ⟨normal, oriented⟩ :=
        (exists_contactAtNormal_iff_dist_eq certificate.diameter_positive _ _).2 contact.2
      have first :=
        certificate.velocityContinuousAt_of_contact_of_no_pairCollision_of_noThirdContact
          noThird contact collision
      have second :=
        certificate.velocityContinuousAt_of_contact_of_no_pairCollision_of_noThirdContact
          noThird (activeContact_symm contact) (by
            rintro ⟨otherNormal, other⟩
            exact collision ⟨-otherNormal, other.swap⟩)
      exact separated_from_continuous_postcontact certificate interval
        (postcontact_of_no_pairCollision certificate different oriented collision)
        first second timeIn

/-- Arbitrary-start non-strict pair separation through finitely many actual
E collisions. The only contact exclusion is attached to those actual events,
not to all contacts and not to unrelated spectator pairs. -/
theorem ExtendedDynamicsCertificate.separated_on_finite_horizon_of_noThirdContact
    {d N : ℕ} {epsilon : ℝ} {initial : Configuration d N}
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    {T s t : ℝ≥0} {i j : Fin N}
    (finite : (collisionTimesUpTo epsilon certificate.trajectory T).Finite)
    (noThird : ∀ a : ℝ≥0, a ≤ T → ∀ (first second third : Fin N) (normal : Velocity d),
      CollisionAtPair epsilon certificate.trajectory a first second normal →
      first ≠ third → second ≠ third →
        dist (position (certificate.trajectory a third))
          (position (certificate.trajectory a first)) ≠ epsilon ∧
        dist (position (certificate.trajectory a third))
          (position (certificate.trajectory a second)) ≠ epsilon)
    (different : i ≠ j) (ordered : s ≤ t) (timeBound : t ≤ T)
    (separated : epsilon ≤ dist (position (certificate.trajectory s i))
      (position (certificate.trajectory s j))) :
    epsilon ≤ dist (position (certificate.trajectory t i))
      (position (certificate.trajectory t j)) := by
  apply propagate_on_interval_of_finite_breaks
    (collisionTimesUpTo epsilon certificate.trajectory T) finite
    (fun u => epsilon ≤ dist (position (certificate.trajectory u i))
      (position (certificate.trajectory u j))) _ ordered timeBound separated
  intro a b before bounded noBreak leftSeparated
  have interval : CollisionFreeInterval epsilon certificate.trajectory a b := by
    refine ⟨before, Set.disjoint_left.mpr ?_⟩
    intro u between collision
    exact noBreak u between ⟨collision, between.2.le.trans bounded⟩
  exact certificate.separated_on_collisionFreeInterval_of_noThirdContact interval
    (noThird a (before.le.trans bounded)) different leftSeparated ⟨before.le, le_rfl⟩

end

end Boltzmann.HardSphere
