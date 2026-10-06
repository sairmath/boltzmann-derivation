module

public import Boltzmann.HardSphere.ModifiedDynamics
public import Boltzmann.HardSphere.CollisionQuotient

/-!
# Generic actual outgoing exclusion with every other radius contact removed

Source: arXiv:2408.07818v3, equation (1.2), Definitions 3.7 and
3.15, and Appendix A, printed pages 27, 29--30 and 187--188. The active
pair's actual velocity discontinuity makes its incoming scalar strictly
negative, hence its outgoing scalar strictly positive under reflection.
This excludes even the NON-STRICT pre-collisional sign for either
orientation and every candidate normal. Every other unordered pair is
excluded by unchanged positions and its explicit absent radius contact.

Unlike the E-only no-third-contact theorem, this result also requires
absence of contacts of DISJOINT other pairs. Such a pair may be disabled
by a truncated governing rule and must not be made into an E-collision.
The proof uses only an admissible actual collision and positive diameter;
the certificate wrapper consequently works for EVERY governing property.

No other-pair exclusion is inferred from finiteness, admissibility or an
AE theorem. Its measure-theoretic discharge is separate. The existing
physical configuration update and all particle/normal quantifiers are
unchanged; no realization, global flow or physical error is constructed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open scoped NNReal
noncomputable section

/-- An actual admissible collision has no outgoing pre-collisional pair
if all OTHER unordered pairs lack incoming radius contact. Shared and
disjoint other pairs are both explicitly covered by the same hypothesis. -/
theorem AdmissibleTrajectory.section15_configurationCollisionUpdate_not_precollisional_of_noOtherContact
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    (admissible : AdmissibleTrajectory epsilon gamma) (positive : 0 < epsilon)
    {time : ℝ≥0} {first second : Fin N} {normal : Velocity d}
    (collision : CollisionAtPair epsilon gamma time first second normal)
    (noOther : ∀ left right : Fin N, left ≠ right →
      Sym2.mk left right ≠ Sym2.mk first second →
      dist (position (gamma time left)) (position (gamma time right)) ≠ epsilon) :
    ∀ (left right : Fin N), left ≠ right → ∀ candidateNormal : Velocity d,
      ¬ PrecollisionalAtNormal epsilon
        (configurationCollisionUpdate (gamma time) first second normal left)
        (configurationCollisionUpdate (gamma time) first second normal right)
        candidateNormal := by
  let original := gamma time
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
    exact mul_neg_of_pos_of_neg positive
      (collisionCoefficient_lt_zero_of_collisionAtPair admissible collision)
  have positions (particle : Fin N) :
      position (outgoing particle) = position (original particle) :=
    position_configurationCollisionUpdate original first second particle normal distinct
  intro left right different candidateNormal pre
  change PrecollisionalAtNormal epsilon (outgoing left) (outgoing right) candidateNormal at pre
  have scalarNonpositive : contactNormalVelocityScalar outgoing left right ≤ 0 := by
    rw [contactNormalVelocityScalar_eq_mul_collisionCoefficient outgoing left right candidateNormal pre.1]
    exact mul_nonpos_of_nonneg_of_nonpos positive.le pre.2
  by_cases same : Sym2.mk left right = Sym2.mk first second
  · rcases Sym2.eq_iff.mp same with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (not_le_of_gt activePositive) scalarNonpositive
    · rw [contactNormalVelocityScalar_swap] at scalarNonpositive
      exact (not_le_of_gt activePositive) scalarNonpositive
  · have radius := contactAtNormal_dist positive.le pre.1
    rw [positions left, positions right] at radius
    exact noOther left right different same radius

/-- The same exact outgoing exclusion is available for an arbitrary
modified-dynamics certificate, without an E-specific collision trigger. -/
theorem ModifiedDynamicsCertificate.section15_outgoing_not_precollisional_of_noOtherContact
    {d N : ℕ} {epsilon : ℝ} {Pro : ModifiedGoverningProperty d N epsilon}
    {initial : Configuration d N} (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
    {time : ℝ≥0} {first second : Fin N} {normal : Velocity d}
    (collision : CollisionAtPair epsilon certificate.trajectory time first second normal)
    (noOther : ∀ left right : Fin N, left ≠ right →
      Sym2.mk left right ≠ Sym2.mk first second →
      dist (position (certificate.trajectory time left))
        (position (certificate.trajectory time right)) ≠ epsilon) :
    ∀ (left right : Fin N), left ≠ right → ∀ candidateNormal : Velocity d,
      ¬ PrecollisionalAtNormal epsilon
        (configurationCollisionUpdate (certificate.trajectory time) first second normal left)
        (configurationCollisionUpdate (certificate.trajectory time) first second normal right)
        candidateNormal :=
  certificate.admissible.section15_configurationCollisionUpdate_not_precollisional_of_noOtherContact
    certificate.diameter_positive collision noOther

end
end Boltzmann.HardSphere
