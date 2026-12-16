module

public import Boltzmann.HardSphere.ExtendedSeparationFreeFlight
public import Boltzmann.HardSphere.CollisionQuotient

/-!
# Separation on an actual nonsingular E free-flight interval

The geometric exclusion of shared-particle multiple contacts is used only at
the incoming left endpoint. All motion, collision gates and outgoing signs
are derived from the original extended-dynamics certificate. In particular,
the contact case retains the source's non-strict separation inequality.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Filter Set
open scoped NNReal InnerProductSpace Topology

noncomputable section

private theorem separated_from_continuous_postcontact
    {d N : ℕ} {epsilon : ℝ} {z0 : Boltzmann.Configuration d N}
    (certificate : ExtendedDynamicsCertificate epsilon z0)
    {a b t : ℝ≥0} {i j : Fin N} {omega : Boltzmann.Velocity d}
    (interval : CollisionFreeInterval epsilon certificate.trajectory a b)
    (post : PostcollisionalAtNormal epsilon
      (certificate.trajectory a i) (certificate.trajectory a j) omega)
    (first : VelocityContinuousAt certificate.trajectory i a)
    (second : VelocityContinuousAt certificate.trajectory j a)
    (ht : t ∈ Icc a b) :
    epsilon ≤ dist (Boltzmann.position (certificate.trajectory t i))
      (Boltzmann.position (certificate.trajectory t j)) := by
  have firstOutgoing : HasOutgoingVelocityAt certificate.trajectory i a
      (Boltzmann.velocity (certificate.trajectory a i)) :=
    first.continuousWithinAt
  have secondOutgoing : HasOutgoingVelocityAt certificate.trajectory j a
      (Boltzmann.velocity (certificate.trajectory a j)) :=
    second.continuousWithinAt
  have firstPosition :=
    (certificate.freeFlightTrajectory i (interval.particle i)).position_eq_from_outgoing
      interval.1 (certificate.admissible.positionContinuous i) firstOutgoing ht
  have secondPosition :=
    (certificate.freeFlightTrajectory j (interval.particle j)).position_eq_from_outgoing
      interval.1 (certificate.admissible.positionContinuous j) secondOutgoing ht
  have separated := post.freeTransport_separated
    (sub_nonneg.mpr (show (a : ℝ) ≤ t from ht.1))
  change epsilon ≤ dist (trajectoryPosition certificate.trajectory i t)
    (trajectoryPosition certificate.trajectory j t)
  rw [firstPosition, secondPosition]
  exact separated

private theorem postcontact_of_no_pairCollision
    {d N : ℕ} {epsilon : ℝ} {z0 : Boltzmann.Configuration d N}
    (certificate : ExtendedDynamicsCertificate epsilon z0)
    {a : ℝ≥0} {i j : Fin N} {omega : Boltzmann.Velocity d}
    (hij : i ≠ j)
    (contact : ContactAtNormal epsilon
      (Boltzmann.position (certificate.trajectory a i))
      (Boltzmann.position (certificate.trajectory a j)) omega)
    (noCollision : ¬ ∃ nu : Boltzmann.Velocity d,
      CollisionAtPair epsilon certificate.trajectory a i j nu) :
    PostcollisionalAtNormal epsilon
      (certificate.trajectory a i) (certificate.trajectory a j) omega := by
  refine ⟨contact, le_of_lt ?_⟩
  apply lt_of_not_ge
  intro incoming
  apply noCollision
  exact (certificate.exists_collisionAtPair_iff_precollisional a hij).2
    ⟨omega, hij, contact, incoming⟩

private theorem continuous_at_matched_contact_of_no_pairCollision
    {d N : ℕ} {epsilon : ℝ} {z0 : Boltzmann.Configuration d N}
    (certificate : ExtendedDynamicsCertificate epsilon z0)
    {a : ℝ≥0} {i j : Fin N}
    (matching : ActiveContactsFormMatching epsilon (certificate.trajectory a))
    (contact : ActiveContact epsilon (certificate.trajectory a) i j)
    (noCollision : ¬ ∃ nu : Boltzmann.Velocity d,
      CollisionAtPair epsilon certificate.trajectory a i j nu) :
    VelocityContinuousAt certificate.trajectory i a := by
  by_contra discontinuous
  obtain ⟨k, l, omega, collision⟩ :=
    certificate.admissible.collisionLaw (show
      a ∈ velocityDiscontinuityTimes certificate.trajectory from ⟨i, discontinuous⟩)
  have otherContact : ActiveContact epsilon (certificate.trajectory a) k l :=
    ⟨collision.precollisional.1,
      contactAtNormal_dist certificate.diameter_positive.le collision.precollisional.2.1⟩
  rcases matching.eq_or_swap_or_disjoint contact otherContact with same | swapped | disjoint
  · rcases same with ⟨rfl, rfl⟩
    exact noCollision ⟨omega, collision⟩
  · rcases swapped with ⟨rfl, rfl⟩
    exact noCollision ⟨-omega, collision.swap⟩
  · rcases (collision.discontinuities.only i).mp discontinuous with hi | hi
    · exact disjoint.1 hi.symm
    · exact disjoint.2.2.1 hi.symm

private theorem separated_from_matched_contact
    {d N : ℕ} {epsilon : ℝ} {z0 : Boltzmann.Configuration d N}
    (certificate : ExtendedDynamicsCertificate epsilon z0)
    {a b t : ℝ≥0} {i j : Fin N}
    (interval : CollisionFreeInterval epsilon certificate.trajectory a b)
    (matching : ActiveContactsFormMatching epsilon (certificate.trajectory a))
    (contact : ActiveContact epsilon (certificate.trajectory a) i j)
    (ht : t ∈ Icc a b) :
    epsilon ≤ dist (Boltzmann.position (certificate.trajectory t i))
      (Boltzmann.position (certificate.trajectory t j)) := by
  by_cases collision : ∃ omega : Boltzmann.Velocity d,
      CollisionAtPair epsilon certificate.trajectory a i j omega
  · obtain ⟨omega, collision⟩ := collision
    exact certificate.separated_after_pairCollision collision interval ht
  · obtain ⟨omega, normal⟩ :=
      (exists_contactAtNormal_iff_dist_eq certificate.diameter_positive _ _).2 contact.2
    have first := continuous_at_matched_contact_of_no_pairCollision
      certificate matching contact collision
    have second := continuous_at_matched_contact_of_no_pairCollision
      certificate matching (activeContact_symm contact) (by
        rintro ⟨nu, other⟩
        exact collision ⟨-nu, other.swap⟩)
    exact separated_from_continuous_postcontact certificate interval
      (postcontact_of_no_pairCollision certificate contact.1 normal collision) first second ht

/-- Non-strict separation is preserved on each actual collision-free open
interval, including both closed endpoints, when its incoming left state has
no shared-particle multiple contact. The motion and boundary radial signs
come entirely from the same original E certificate. -/
theorem ExtendedDynamicsCertificate.separated_on_collisionFreeInterval
    {d N : ℕ} {epsilon : ℝ} {z0 : Boltzmann.Configuration d N}
    (certificate : ExtendedDynamicsCertificate epsilon z0)
    {a b t : ℝ≥0} {i j : Fin N}
    (interval : CollisionFreeInterval epsilon certificate.trajectory a b)
    (matching : ActiveContactsFormMatching epsilon (certificate.trajectory a))
    (hij : i ≠ j)
    (initial : epsilon ≤ dist (Boltzmann.position (certificate.trajectory a i))
      (Boltzmann.position (certificate.trajectory a j)))
    (ht : t ∈ Icc a b) :
    epsilon ≤ dist (Boltzmann.position (certificate.trajectory t i))
      (Boltzmann.position (certificate.trajectory t j)) := by
  rcases lt_or_eq_of_le initial with strict | equal
  · by_contra failed
    have overlapped := lt_of_not_ge failed
    let distance : ℝ≥0 → ℝ := fun u =>
      dist (trajectoryPosition certificate.trajectory i u)
        (trajectoryPosition certificate.trajectory j u)
    have continuous : Continuous distance :=
      (certificate.admissible.positionContinuous i).dist
        (certificate.admissible.positionContinuous j)
    obtain ⟨r, hr, radius⟩ := intermediate_value_Icc' ht.1 continuous.continuousOn
      (show epsilon ∈ Icc (distance t) (distance a) from ⟨overlapped.le, initial⟩)
    have hneA : r ≠ a := by
      intro equal
      subst r
      exact (ne_of_gt strict) radius
    have hneT : r ≠ t := by
      intro equal
      subst r
      exact (ne_of_lt overlapped) radius
    have har : a < r := lt_of_le_of_ne hr.1 hneA.symm
    have hrt : r < t := lt_of_le_of_ne hr.2 hneT
    have noCollision : ¬ CollisionAt epsilon certificate.trajectory r := by
      intro collision
      exact Set.disjoint_left.mp interval.2 ⟨har, hrt.trans_le ht.2⟩ collision
    have continuousVelocity (particle : Fin N) :
        VelocityContinuousAt certificate.trajectory particle r := by
      by_contra discontinuous
      exact noCollision (certificate.admissible.collisionLaw ⟨particle, discontinuous⟩)
    have subinterval : CollisionFreeInterval epsilon certificate.trajectory r b :=
      ⟨hrt.trans_le ht.2, interval.2.mono_left (by
        intro u hu
        exact ⟨har.trans hu.1, hu.2⟩)⟩
    obtain ⟨omega, normal⟩ :=
      (exists_contactAtNormal_iff_dist_eq certificate.diameter_positive _ _).2 radius
    have post := postcontact_of_no_pairCollision certificate hij normal (by
      rintro ⟨nu, collision⟩
      exact noCollision ⟨i, j, nu, collision⟩)
    have separated := separated_from_continuous_postcontact certificate subinterval
      post (continuousVelocity i) (continuousVelocity j) ⟨hrt.le, ht.2⟩
    exact not_lt_of_ge separated overlapped
  · exact separated_from_matched_contact certificate interval matching ⟨hij, equal.symm⟩ ht

end

end Boltzmann.HardSphere
