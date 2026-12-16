module

public import Boltzmann.HardSphere.AlexanderOriginalLocalGap

/-!
# Matching contact graphs forced by the literal original dynamics

Two collisions sharing a first particle prescribe the same actual outgoing
velocity. Both collision coefficients are strictly negative by the literal
nonoverlap and free-flight laws. Equality of the two velocity impulses and
unit length of the oriented normals therefore identify their coefficients
and normals. The contact equations then identify the partner positions;
positive-diameter nonoverlap identifies the partner labels themselves.

Thus matching is a conclusion of the original source laws, not a consequence
requiring Proposition 1.2's stronger no-simultaneity assertion. Independent
simultaneous collisions on disjoint pairs remain possible. Every observation
time, including zero with its incoming value, is included. The existing
frozen ordinary-lift definitions are not changed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter
open scoped NNReal

/-- Two actual collision witnesses sharing their first particle have the
same partner and oriented normal. Unique outgoing velocity, strict incoming
coefficients, unit normals and positive-diameter nonoverlap prove this;
no no-simultaneity or matching hypothesis is supplied. -/
theorem OriginalHardSphereTrajectory.collisionPartner_and_normal_eq_of_shared_first
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε)
    {t : ℝ≥0} {i j k : Fin N} {ω η : Boltzmann.Velocity d}
    (first : OriginalCollisionAtPair ε γ t i j ω)
    (second : OriginalCollisionAtPair ε γ t i k η) :
    j = k ∧ ω = η := by
  have firstNegative := original.collisionCoefficient_lt_zero hε first
  have secondNegative := original.collisionCoefficient_lt_zero hε second
  have sameOutgoing :
      postVelocity (Boltzmann.velocity (γ t i)) (Boltzmann.velocity (γ t j)) ω =
        postVelocity (Boltzmann.velocity (γ t i)) (Boltzmann.velocity (γ t k)) η :=
    tendsto_nhds_unique first.hasOutgoingVelocity_first second.hasOutgoingVelocity_first
  have impulse :
      collisionCoefficient (Boltzmann.velocity (γ t i))
          (Boltzmann.velocity (γ t j)) ω • ω =
        collisionCoefficient (Boltzmann.velocity (γ t i))
          (Boltzmann.velocity (γ t k)) η • η := by
    exact sub_right_inj.mp sameOutgoing
  have sameNorm := congrArg norm impulse
  simp only [norm_smul, Real.norm_eq_abs, first.contact.2, second.contact.2,
    mul_one, abs_of_neg firstNegative, abs_of_neg secondNegative] at sameNorm
  have sameCoefficient :
      collisionCoefficient (Boltzmann.velocity (γ t i))
          (Boltzmann.velocity (γ t j)) ω =
        collisionCoefficient (Boltzmann.velocity (γ t i))
          (Boltzmann.velocity (γ t k)) η :=
    neg_injective sameNorm
  have sameNormal : ω = η := by
    apply smul_right_injective _ firstNegative.ne
    simpa only [← sameCoefficient] using impulse
  have samePosition : Boltzmann.position (γ t j) = Boltzmann.position (γ t k) := by
    apply sub_right_inj.mp
    calc
      Boltzmann.position (γ t i) - Boltzmann.position (γ t j) = ε • ω := first.contact.1
      _ = ε • η := by rw [sameNormal]
      _ = Boltzmann.position (γ t i) - Boltzmann.position (γ t k) := second.contact.1.symm
  refine ⟨?_, sameNormal⟩
  by_contra distinct
  have separated := original.remainsNonoverlapping t j k distinct
  have impossible : ε ≤ 0 := by
    simpa only [samePosition, dist_self] using separated
  exact (not_le_of_gt hε) impossible

/-- The active contacts of every literal original trajectory form a
matching. Shared-particle contacts are excluded by the actual binary jump
laws, while disjoint simultaneous contacts are not excluded. -/
theorem OriginalHardSphereTrajectory.activeContactsFormMatching_of_original
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε)
    (t : ℝ≥0) : ActiveContactsFormMatching ε (γ t) := by
  intro i j k firstContact secondContact
  obtain ⟨ω, first⟩ :=
    (original.exists_originalCollisionAtPair_iff_dist_eq hε).2 firstContact
  obtain ⟨η, second⟩ :=
    (original.exists_originalCollisionAtPair_iff_dist_eq hε).2 secondContact
  exact (original.collisionPartner_and_normal_eq_of_shared_first hε first second).1

/-- Every actual original state lies in Alexander's ordinary collision
locus. Matching is newly derived from the source laws, and non-grazing is
the existing consequence of the genuine incoming/outgoing discontinuity. -/
theorem OriginalHardSphereTrajectory.alexanderOrdinaryCollisionState_of_original
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε)
    (t : ℝ≥0) : AlexanderOrdinaryCollisionState ε (γ t) :=
  alexanderOrdinaryCollisionState_iff.2
    ⟨original.activeContactsFormMatching_of_original hε t,
      original.hasNoGrazingContact hε t⟩

/-- Canonical ordinary-carrier lift of an arbitrary actual original path.
Both subtype properties are proved from the original laws; no exceptional
set, no-simultaneity, or replacement trajectory certificate is added. -/
def OriginalHardSphereTrajectory.alexanderOrdinaryConfigurationAtOfOriginal
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε)
    (t : ℝ≥0) : AlexanderOrdinaryConfiguration d N ε :=
  ⟨⟨γ t, original.remainsNonoverlapping t⟩,
    original.alexanderOrdinaryCollisionState_of_original hε t⟩

/-- The new premise-free ordinary lift retains the literal incoming
configuration at every time. -/
@[simp]
theorem OriginalHardSphereTrajectory.coe_alexanderOrdinaryConfigurationAtOfOriginal
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε)
    (t : ℝ≥0) :
    (original.alexanderOrdinaryConfigurationAtOfOriginal hε t).1.1 = γ t := rfl

/-- The actual original path in the existing ordinary collision quotient,
now defined without a no-simultaneity premise. Its later continuity must
identify the full outgoing matching reflection through genuine gluing. -/
def OriginalHardSphereTrajectory.alexanderCollisionQuotientTrajectoryOfOriginal
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε) :
    ℝ≥0 → AlexanderCollisionQuotient d N ε hε :=
  fun t => alexanderCollisionQuotientMk hε
    (original.alexanderOrdinaryConfigurationAtOfOriginal hε t)

end Boltzmann.HardSphere
