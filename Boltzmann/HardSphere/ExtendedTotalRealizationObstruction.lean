module

public import Boltzmann.HardSphere.ExtendedDynamics

/-!
# An obstruction to universally certified E-realizations

Locked source: arXiv:2408.07818v3, Definitions 3.7 and 3.15,
Remark 3.16, Definition 4.1, Proposition 4.5(1) and Appendix A,
printed pages 27, 29--30, 35 and 186--187. The paper asserts admissible
E-dynamics only OUTSIDE a Lebesgue-null exceptional set. The existing
`ExtendedDynamicsRealization`, in contrast, asks for an E-certificate at
EVERY initial configuration, including exceptional contacts.

Two incompatible initial pre-collisional pairs cannot admit such a
certificate: the E-gate forces both collisions at zero, contradicting
the exact two-particle velocity-discontinuity law. A second elementary
obstruction is a pre-collisional contact with equal velocities. Its
non-strict sign triggers the E-gate, while every realized collision has
strictly negative coefficient, impossible for zero relative velocity.

The latter gives a fully explicit example with dimension two, two
particles, unit diameter, positions zero and the first unit coordinate
vector, and both velocities zero. Hence the existing TOTAL certified
realization type is uninhabited at these parameters. No existing definition
is changed. This disproves that implementation totality requirement, NOT
the paper's almost-everywhere existence assertion. It supplies no claim
against existence or uniqueness away from exceptional configurations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open scoped NNReal

noncomputable section

/-- Two initial pre-collisional pairs not related by orientation reversal
exclude an E-certificate, since BOTH exact E-gates act already at zero. -/
theorem not_nonempty_extendedDynamicsCertificate_of_incompatible_initial_precollisions
    {d N : ℕ} {epsilon : ℝ} {initial : Configuration d N}
    {first second otherFirst otherSecond : Fin N}
    {normal otherNormal : Velocity d}
    (distinct : first ≠ second) (otherDistinct : otherFirst ≠ otherSecond)
    (firstPre : PrecollisionalAtNormal epsilon (initial first) (initial second) normal)
    (secondPre : PrecollisionalAtNormal epsilon
      (initial otherFirst) (initial otherSecond) otherNormal)
    (incompatible : ¬ ((first = otherFirst ∧ second = otherSecond) ∨
      (first = otherSecond ∧ second = otherFirst))) :
    ¬ Nonempty (ExtendedDynamicsCertificate epsilon initial) := by
  rintro ⟨certificate⟩
  have firstPhysical : PrecollisionalAt epsilon certificate.trajectory 0 first second normal := by
    refine ⟨distinct, ?_⟩
    simpa only [certificate.initial] using firstPre
  have secondPhysical : PrecollisionalAt epsilon certificate.trajectory 0
      otherFirst otherSecond otherNormal := by
    refine ⟨otherDistinct, ?_⟩
    simpa only [certificate.initial] using secondPre
  obtain ⟨_firstNormal, firstCollision⟩ :=
    (certificate.exists_collisionAtPair_iff_precollisional 0 distinct).mpr
      ⟨normal, firstPhysical⟩
  obtain ⟨_secondNormal, secondCollision⟩ :=
    (certificate.exists_collisionAtPair_iff_precollisional 0 otherDistinct).mpr
      ⟨otherNormal, secondPhysical⟩
  exact incompatible (firstCollision.eq_or_swap secondCollision)

/-- A non-strict initial contact with zero relative velocity also excludes
an E-certificate. The returned collision normal need not be identified. -/
theorem not_nonempty_extendedDynamicsCertificate_of_equalVelocity_initial_precollision
    {d N : ℕ} {epsilon : ℝ} {initial : Configuration d N}
    {first second : Fin N} {normal : Velocity d}
    (distinct : first ≠ second)
    (pre : PrecollisionalAtNormal epsilon (initial first) (initial second) normal)
    (sameVelocity : velocity (initial first) = velocity (initial second)) :
    ¬ Nonempty (ExtendedDynamicsCertificate epsilon initial) := by
  rintro ⟨certificate⟩
  have physical : PrecollisionalAt epsilon certificate.trajectory 0 first second normal := by
    refine ⟨distinct, ?_⟩
    simpa only [certificate.initial] using pre
  obtain ⟨actualNormal, collision⟩ :=
    (certificate.exists_collisionAtPair_iff_precollisional 0 distinct).mpr ⟨normal, physical⟩
  have same : velocity (certificate.trajectory 0 first) =
      velocity (certificate.trajectory 0 second) := by
    simpa only [certificate.initial] using sameVelocity
  have coefficientZero : collisionCoefficient (velocity (certificate.trajectory 0 first))
      (velocity (certificate.trajectory 0 second)) actualNormal = 0 := by
    rw [collisionCoefficient, same, sub_self, inner_zero_left]
  have strict := collisionCoefficient_lt_zero_of_collisionAtPair certificate.admissible collision
  rw [coefficientZero] at strict
  exact (lt_irrefl (0 : ℝ)) strict

/-- Explicit exceptional initial data: two stationary particles at unit
distance in dimension two. No trajectory or dynamics is defined here. -/
def extendedTotalRealizationGrazingInitial : Configuration 2 2 :=
  fun particle => if particle = 0 then (0, 0)
    else (EuclideanSpace.single (0 : Fin 2) (1 : ℝ), 0)

/-- The explicit two-particle stationary contact has NO E-certificate
under the unchanged non-strict gate and exact-discontinuity definitions. -/
theorem not_nonempty_extendedDynamicsCertificate_grazingInitial :
    ¬ Nonempty (ExtendedDynamicsCertificate 1 extendedTotalRealizationGrazingInitial) := by
  let unit : Velocity 2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have distinct : (0 : Fin 2) ≠ 1 := by decide
  have first : extendedTotalRealizationGrazingInitial 0 = ((0 : Position 2), (0 : Velocity 2)) := by
    simp [extendedTotalRealizationGrazingInitial]
  have second : extendedTotalRealizationGrazingInitial 1 = (unit, (0 : Velocity 2)) := by
    simp only [extendedTotalRealizationGrazingInitial, ite_eq_right distinct.symm, unit]
  have pre : PrecollisionalAtNormal 1
      (extendedTotalRealizationGrazingInitial 0)
      (extendedTotalRealizationGrazingInitial 1) (-unit) := by
    rw [first, second]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change (0 : Position 2) - unit = (1 : ℝ) • (-unit)
      simp only [zero_sub, one_smul]
    · simp only [norm_neg, unit, PiLp.norm_single, Real.norm_eq_abs, abs_one]
    · change collisionCoefficient (0 : Velocity 2) 0 (-unit) ≤ 0
      simp only [collisionCoefficient, sub_self, inner_zero_left, le_refl]
  have sameVelocity : velocity (extendedTotalRealizationGrazingInitial 0) =
      velocity (extendedTotalRealizationGrazingInitial 1) := by
    simp only [first, second, velocity]
  exact not_nonempty_extendedDynamicsCertificate_of_equalVelocity_initial_precollision
    distinct pre sameVelocity

/-- A total certified realization would have to certify the explicit
exceptional contact, so that EXISTING type is uninhabited at d=2,N=2,ε=1.
This is not a negation of almost-everywhere E-dynamics existence. -/
theorem not_nonempty_extendedDynamicsRealization_twoParticles_unitDiameter :
    ¬ Nonempty (ExtendedDynamicsRealization 2 2 1) := by
  rintro ⟨realization⟩
  exact not_nonempty_extendedDynamicsCertificate_grazingInitial
    ⟨realization.certificate extendedTotalRealizationGrazingInitial⟩

end

end Boltzmann.HardSphere
