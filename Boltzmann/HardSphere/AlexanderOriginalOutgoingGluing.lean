module

public import Boltzmann.HardSphere.AlexanderOriginalMatching
public import Boltzmann.HardSphere.AlexanderOrdinaryIncomingNormalForm
public import Boltzmann.HardSphere.AlexanderOriginalOutgoingConfiguration

/-!
# Actual outgoing states in the genuine ordinary collision-gluing class

The incoming and actual strict-right configuration limits of a literal
original trajectory differ by the composite of the real elastic reflections
on its active matching. All label-disjoint simultaneous contacts are retained.
There is no nonsimultaneity or assumed gluing certificate in the conclusions.

The finite reflection construction is the proved strict-incoming normal-form
algorithm. Applied to the actual outgoing state, it returns the original
incoming state: each active ordered phase pair is identified by the genuine
reflection involution, while every inactive label is unchanged. Equality is
proved label by label, not inferred from the size of a collision carrier.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open scoped NNReal

private theorem outgoing_activeContact_iff
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (a : ℝ≥0) (i j : Fin N) :
    ActiveContact ε (original.outgoingConfiguration a) i j ↔
      ActiveContact ε (γ a) i j := by
  simp only [ActiveContact, Boltzmann.position,
    original.outgoingConfiguration_position a i,
    original.outgoingConfiguration_position a j]

private theorem outgoing_contactScalar_eq_neg
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ)
    {a : ℝ≥0} {i j : Fin N} {ω : Boltzmann.Velocity d}
    (collision : OriginalCollisionAtPair ε γ a i j ω) :
    contactNormalVelocityScalar (original.outgoingConfiguration a) i j =
      -contactNormalVelocityScalar (γ a) i j := by
  have pair := original.outgoingConfiguration_pair collision
  have first : original.outgoingConfiguration a i =
      (phaseCollisionMap (γ a i) (γ a j) ω).1 := congrArg Prod.fst pair
  have second : original.outgoingConfiguration a j =
      (phaseCollisionMap (γ a i) (γ a j) ω).2 := congrArg Prod.snd pair
  calc
    contactNormalVelocityScalar (original.outgoingConfiguration a) i j =
        contactNormalVelocityScalar (configurationCollisionUpdate (γ a) i j ω) i j := by
      simp only [contactNormalVelocityScalar, first, second,
        configurationCollisionUpdate_apply_first (γ a) i j ω collision.distinct,
        configurationCollisionUpdate_apply_second (γ a) i j ω]
    _ = -contactNormalVelocityScalar (γ a) i j :=
      contactNormalVelocityScalar_configurationCollisionUpdate_same
        (γ a) i j ω collision.distinct collision.contact

private theorem outgoing_ordinary
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε) (a : ℝ≥0) :
    AlexanderOrdinaryCollisionState ε (original.outgoingConfiguration a) := by
  apply alexanderOrdinaryCollisionState_iff.mpr
  constructor
  · intro i j k first second
    exact original.activeContactsFormMatching_of_original hε a
      ((outgoing_activeContact_iff original a i j).mp first)
      ((outgoing_activeContact_iff original a i k).mp second)
  · intro i j active
    have incoming := (outgoing_activeContact_iff original a i j).mp active
    obtain ⟨ω, collision⟩ :=
      (original.exists_originalCollisionAtPair_iff_dist_eq hε).mpr incoming
    rw [outgoing_contactScalar_eq_neg original collision]
    exact neg_ne_zero.mpr (original.hasNoGrazingContact hε a incoming)

/-- The actual full strict-right limit belongs to the ordinary carrier.
Matching is derived from the original physical laws, and non-grazing follows
by the actual pairwise reflection. No simultaneous disjoint edge is removed. -/
def OriginalHardSphereTrajectory.alexanderOrdinaryOutgoingConfigurationAt
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε) (a : ℝ≥0) :
    AlexanderOrdinaryConfiguration d N ε :=
  ⟨⟨original.outgoingConfiguration a, original.outgoingConfiguration_nonoverlap a⟩,
    outgoing_ordinary original hε a⟩

/-- The ordinary outgoing lift keeps the literal actual right-limit phase. -/
@[simp]
theorem OriginalHardSphereTrajectory.coe_alexanderOrdinaryOutgoingConfigurationAt
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε) (a : ℝ≥0) :
    (original.alexanderOrdinaryOutgoingConfigurationAt hε a).1.1 =
      original.outgoingConfiguration a := rfl

private theorem outgoing_incomingContactPair
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε)
    {a : ℝ≥0} {i j : Fin N} (active : ActiveContact ε (γ a) i j) :
    ordinaryIncomingContactPair ε (original.outgoingConfiguration a) i j =
      (γ a i, γ a j) := by
  classical
  obtain ⟨ω, collision⟩ :=
    (original.exists_originalCollisionAtPair_iff_dist_eq hε).mpr active
  have incoming : contactNormalVelocityScalar (γ a) i j < 0 := by
    rw [contactNormalVelocityScalar_eq_mul_collisionCoefficient
      (γ a) i j ω collision.contact]
    exact mul_neg_of_pos_of_neg hε (original.collisionCoefficient_lt_zero hε collision)
  have notIncoming : ¬ contactNormalVelocityScalar
      (original.outgoingConfiguration a) i j < 0 := by
    rw [outgoing_contactScalar_eq_neg original collision]
    exact not_lt.mpr (neg_nonneg.mpr incoming.le)
  have normal : ε⁻¹ •
      (Boltzmann.position (original.outgoingConfiguration a i) -
        Boltzmann.position (original.outgoingConfiguration a j)) = ω := by
    simp only [Boltzmann.position, original.outgoingConfiguration_position a i,
      original.outgoingConfiguration_position a j]
    change ε⁻¹ • (Boltzmann.position (γ a i) - Boltzmann.position (γ a j)) = ω
    rw [collision.contact.1, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
  unfold ordinaryIncomingContactPair
  rw [ite_eq_right notIncoming]
  change phaseCollisionMap (original.outgoingConfiguration a i)
    (original.outgoingConfiguration a j)
      (ε⁻¹ • (Boltzmann.position (original.outgoingConfiguration a i) -
        Boltzmann.position (original.outgoingConfiguration a j))) = (γ a i, γ a j)
  rw [normal]
  have pair := original.outgoingConfiguration_pair collision
  have first : original.outgoingConfiguration a i =
      (phaseCollisionMap (γ a i) (γ a j) ω).1 := congrArg Prod.fst pair
  have second : original.outgoingConfiguration a j =
      (phaseCollisionMap (γ a i) (γ a j) ω).2 := congrArg Prod.snd pair
  rw [first, second]
  exact phaseCollisionMap_twice (γ a i) (γ a j) ω collision.contact.2

/-- The genuine incoming and full actual outgoing configurations are related
by finitely many ordinary collision-boundary reflection steps. The normal-form
construction reflects every active matching edge as needed; its returned
incoming representative is proved equal to the actual source state. -/
theorem OriginalHardSphereTrajectory.outgoingConfiguration_eqvGen
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε) (a : ℝ≥0) :
    Relation.EqvGen (AlexanderCollisionBoundaryGluingStep ε hε)
      (original.alexanderOrdinaryConfigurationAtOfOriginal hε a)
      (original.alexanderOrdinaryOutgoingConfigurationAt hε a) := by
  classical
  let incoming := original.alexanderOrdinaryConfigurationAtOfOriginal hε a
  let outgoing := original.alexanderOrdinaryOutgoingConfigurationAt hε a
  obtain ⟨w, related, strictlyIncoming⟩ := exists_strictIncoming_eqvGen hε outgoing
  have equal : w = incoming := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    by_cases partner : ∃ j, ActiveContact ε (γ a) i j
    · obtain ⟨j, active⟩ := partner
      have activeOutgoing : ActiveContact ε outgoing.1.1 i j :=
        (outgoing_activeContact_iff original a i j).mpr active
      have activeNormalForm : ActiveContact ε w.1.1 i j := by
        refine ⟨active.1, ?_⟩
        rw [← alexanderOrdinary_position_eq_of_eqvGen related i,
          ← alexanderOrdinary_position_eq_of_eqvGen related j]
        exact activeOutgoing.2
      have pair := ordinaryIncomingContactPair_eq_of_eqvGen related i j activeOutgoing
      calc
        w.1.1 i = (ordinaryIncomingContactPair ε w.1.1 i j).1 := by
          simp only [ordinaryIncomingContactPair, ite_eq_left (strictlyIncoming activeNormalForm)]
        _ = (ordinaryIncomingContactPair ε outgoing.1.1 i j).1 :=
          congrArg Prod.fst pair.symm
        _ = γ a i := congrArg Prod.fst (outgoing_incomingContactPair original hε active)
    · have inactive : ∀ j, ¬ ActiveContact ε outgoing.1.1 i j := by
        intro j contact
        exact partner ⟨j, (outgoing_activeContact_iff original a i j).mp contact⟩
      have unchanged := alexanderOrdinary_apply_eq_of_eqvGen_of_noActiveContact
        related i inactive
      calc
        w.1.1 i = outgoing.1.1 i := unchanged.symm
        _ = γ a i := by
          apply original.outgoingConfiguration_apply_eq_of_not_particleCollision
          rintro ⟨j, ω, collision⟩
          exact partner ⟨j, collision.distinct,
            contactAtNormal_dist hε.le collision.contact⟩
  simpa only [equal] using Relation.EqvGen.symm _ _ related

/-- The actual strict-right phase limit and incoming phase value have the
same projection under Alexander's genuine collision gluing, including any
number of simultaneous label-disjoint contacts. -/
theorem OriginalHardSphereTrajectory.alexanderCollisionQuotientMk_outgoingConfiguration
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε) (a : ℝ≥0) :
    alexanderCollisionQuotientMk hε
        (original.alexanderOrdinaryOutgoingConfigurationAt hε a) =
      alexanderCollisionQuotientMk hε
        (original.alexanderOrdinaryConfigurationAtOfOriginal hε a) := by
  symm
  exact (alexanderCollisionQuotientMk_eq_iff _ _).mpr
    (original.outgoingConfiguration_eqvGen hε a)

end Boltzmann.HardSphere
