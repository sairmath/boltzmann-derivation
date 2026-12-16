module

public import Boltzmann.HardSphere.AlexanderOrdinaryIncomingNormalForm
public import Boltzmann.HardSphere.AlexanderOriginalLocalGap

/-!
# Genuine incoming representatives of the ordinary collision quotient

The existing projection restricts to a bijection from the all-strict-incoming
ordinary carrier to the actual reflection quotient. Its inverse is justified
by normalization through genuine gluing steps and equality invariants, never
by cardinalities. This is a set-level equivalence, not a homeomorphism from
the incoming carrier's Euclidean subtype topology.

Literal original trajectories have strictly incoming active contacts by
their physical nonoverlap and reflected right-limit laws. Thus quotient
equality of two such ordinary incoming states recovers the actual labeled
configuration, with all disjoint simultaneous contact edges retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open scoped NNReal

/-- The all-strict-incoming part of the genuine ordinary carrier, retaining
all active contacts of its matching rather than selecting a single pair. -/
def AlexanderIncomingOrdinaryConfiguration (d N : ℕ) (ε : ℝ) :=
  {z : AlexanderOrdinaryConfiguration d N ε // AllActiveContactsStrictIncoming ε z.1.1}

/-- The actual quotient projection is bijective on strictly incoming
ordinary representatives. Existence and uniqueness come from genuine
reflection normalization in the pre-existing gluing relation. -/
theorem bijective_alexanderCollisionQuotientMk_incoming
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Function.Bijective (fun z : AlexanderIncomingOrdinaryConfiguration d N ε =>
      alexanderCollisionQuotientMk hε z.1) := by
  constructor
  · intro z w equal
    apply Subtype.ext
    exact alexanderCollisionQuotientMk_injOn_strictIncoming hε z.2 w.2 equal
  · intro q
    obtain ⟨z, representative⟩ := Quotient.exists_rep q
    obtain ⟨w, related, incoming⟩ := exists_strictIncoming_eqvGen hε z
    refine ⟨⟨w, incoming⟩, ?_⟩
    exact ((alexanderCollisionQuotientMk_eq_iff z w).mpr related).symm.trans representative

/-- The set-level equivalence from literal incoming ordinary configurations
to the actual elastic collision quotient. Its forward map is the existing
projection; no new equivalence relation or topology is substituted. -/
def alexanderIncomingOrdinaryEquivQuotient
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    AlexanderIncomingOrdinaryConfiguration d N ε ≃ AlexanderCollisionQuotient d N ε hε :=
  Equiv.ofBijective (fun z => alexanderCollisionQuotientMk hε z.1)
    (bijective_alexanderCollisionQuotientMk_incoming hε)

/-- The genuine incoming equivalence has exactly the canonical quotient
value, so subsequent physical pullbacks use the actual quotient map. -/
theorem alexanderIncomingOrdinaryEquivQuotient_apply
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (z : AlexanderIncomingOrdinaryConfiguration d N ε) :
    alexanderIncomingOrdinaryEquivQuotient hε z = alexanderCollisionQuotientMk hε z.1 := rfl

/-- Every active contact of a literal original trajectory is strictly
incoming. The sign follows from the actual free right interval and
nonoverlap; neither nonsimultaneity nor a sign certificate is assumed. -/
theorem OriginalHardSphereTrajectory.allActiveContactsStrictIncoming
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε) (t : ℝ≥0) :
    AllActiveContactsStrictIncoming ε (γ t) := by
  intro i j active
  obtain ⟨ω, collision⟩ := (original.exists_originalCollisionAtPair_iff_dist_eq hε).mpr active
  rw [contactNormalVelocityScalar_eq_mul_collisionCoefficient (γ t) i j ω collision.contact]
  exact mul_neg_of_pos_of_neg hε (original.collisionCoefficient_lt_zero hε collision)

end Boltzmann.HardSphere
