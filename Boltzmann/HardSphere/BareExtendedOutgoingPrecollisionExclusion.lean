module

public import Boltzmann.HardSphere.ExtendedDynamics
public import Boltzmann.HardSphere.CollisionQuotient

/-!
# Full non-strict pre-collision exclusion after one actual E-collision

Locked source: arXiv:2408.07818v3, equation (1.2), Definitions 3.7
and 4.1, Remark 4.2 and Appendix A, printed pages 27, 35 and 186--188.
At an actual collision of a supplied E-certificate, assume explicitly
that no third particle is in radius contact with either active particle.
Then the EXISTING full physical configuration collision update has no
pre-collisional distinct pair, for ANY normal, including the non-strict
sign convention of Definition 3.7.

The active pair has strictly positive outgoing normal-velocity scalar:
actual velocity discontinuity forces a strictly negative incoming scalar,
and the genuine reflection reverses it. This scalar argument handles any
candidate contact normal and either orientation. A shared-particle pair
is excluded by its unchanged positions and the explicit no-third-contact
premise. A disjoint pair has unchanged entire phases; its pre-collision
would trigger a different actual E-collision at the SAME time, contrary
to the exactly-two-discontinuities law.

No associated reduction, finite history, separation, initial non-overlap,
genericity, Alexander input, trajectory existence or global flow claim is
used. The third-contact premise remains pointwise and explicit; its later
almost-everywhere discharge is a separate theorem. The incoming path value
is not identified with this outgoing configuration.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ExtendedDynamicsCertificate

open scoped NNReal

noncomputable section

/-- After an actual E-collision with no third-particle radius contact,
the exact physical post-collision configuration has NO non-strict
pre-collisional distinct pair, with every candidate normal quantified. -/
theorem configurationCollisionUpdate_not_precollisional_of_noThirdContact
    {d N : ℕ} {epsilon : ℝ} {initial : Configuration d N}
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    {time : ℝ≥0} {first second : Fin N} {normal : Velocity d}
    (collision : CollisionAtPair epsilon certificate.trajectory time first second normal)
    (noThird : ∀ third : Fin N, third ≠ first → third ≠ second →
      dist (position (certificate.trajectory time third))
        (position (certificate.trajectory time first)) ≠ epsilon ∧
      dist (position (certificate.trajectory time third))
        (position (certificate.trajectory time second)) ≠ epsilon) :
    ∀ (left right : Fin N), left ≠ right → ∀ candidateNormal : Velocity d,
      ¬ PrecollisionalAtNormal epsilon
        (configurationCollisionUpdate (certificate.trajectory time) first second normal left)
        (configurationCollisionUpdate (certificate.trajectory time) first second normal right)
        candidateNormal := by
  let original := certificate.trajectory time
  let outgoing := configurationCollisionUpdate original first second normal
  have distinct : first ≠ second := collision.discontinuities.distinct
  have contact : ContactAtNormal epsilon
      (position (original first)) (position (original second)) normal :=
    collision.precollisional.2.1
  have activePositive : 0 < contactNormalVelocityScalar outgoing first second := by
    change 0 < contactNormalVelocityScalar
      (configurationCollisionUpdate original first second normal) first second
    rw [contactNormalVelocityScalar_configurationCollisionUpdate_same
      original first second normal distinct contact]
    apply neg_pos.mpr
    rw [contactNormalVelocityScalar_eq_mul_collisionCoefficient
      original first second normal contact]
    exact mul_neg_of_pos_of_neg certificate.diameter_positive
      (collisionCoefficient_lt_zero_of_collisionAtPair certificate.admissible collision)
  have positions (particle : Fin N) :
      position (outgoing particle) = position (original particle) :=
    position_configurationCollisionUpdate original first second particle normal distinct
  have unchanged (particle : Fin N) (notFirst : particle ≠ first)
      (notSecond : particle ≠ second) : outgoing particle = original particle :=
    configurationCollisionUpdate_apply_other
      original first second particle normal notFirst notSecond
  intro left right different candidateNormal pre
  change PrecollisionalAtNormal epsilon (outgoing left) (outgoing right) candidateNormal at pre
  have scalarNonpositive : contactNormalVelocityScalar outgoing left right ≤ 0 := by
    rw [contactNormalVelocityScalar_eq_mul_collisionCoefficient
      outgoing left right candidateNormal pre.1]
    exact mul_nonpos_of_nonneg_of_nonpos certificate.diameter_positive.le pre.2
  have originalDistance : dist (position (original left)) (position (original right)) = epsilon := by
    have radius := contactAtNormal_dist certificate.diameter_positive.le pre.1
    rw [positions left, positions right] at radius
    exact radius
  by_cases leftFirst : left = first
  · subst left
    by_cases rightSecond : right = second
    · subst right
      exact (not_le_of_gt activePositive) scalarNonpositive
    · have excluded := (noThird right different.symm rightSecond).1
      exact excluded ((dist_comm _ _).trans originalDistance)
  by_cases leftSecond : left = second
  · subst left
    by_cases rightFirst : right = first
    · subst right
      rw [contactNormalVelocityScalar_swap] at scalarNonpositive
      exact (not_le_of_gt activePositive) scalarNonpositive
    · have excluded := (noThird right rightFirst different.symm).2
      exact excluded ((dist_comm _ _).trans originalDistance)
  by_cases rightFirst : right = first
  · subst right
    exact (noThird left leftFirst leftSecond).1 originalDistance
  by_cases rightSecond : right = second
  · subst right
    exact (noThird left leftFirst leftSecond).2 originalDistance
  have physical : PrecollisionalAt epsilon certificate.trajectory time
      left right candidateNormal := by
    refine ⟨different, ?_⟩
    simpa only [unchanged left leftFirst leftSecond,
      unchanged right rightFirst rightSecond] using pre
  obtain ⟨_otherNormal, otherCollision⟩ :=
    (certificate.exists_collisionAtPair_iff_precollisional time different).mpr
      ⟨candidateNormal, physical⟩
  rcases otherCollision.eq_or_swap collision with same | swapped
  · exact leftFirst same.1
  · exact leftSecond swapped.1

end

end Boltzmann.HardSphere.ExtendedDynamicsCertificate
