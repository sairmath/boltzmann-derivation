module

public import Boltzmann.HardSphere.AlexanderClosedIncomingEventEquiv
public import Boltzmann.HardSphere.AlexanderTruncatedUnconditionalBound
public import Boltzmann.HardSphere.AlexanderPrescribedHistoryGate

/-!
# An incoming history as an EARLIER closed physical event window

For a finite strict incoming event carrier, a collision-free cut can be
chosen between any prescribed earlier lower bound and the observation.
Its closed collision carrier is exactly the incoming carrier at the original
observation. In particular a collision AT the original observation is
excluded, whereas time zero is retained at every positive observation.

This direction is different from the previous later-cut lemma, which retains
a closed endpoint event. Actual truncated and parsed-prescribed certificates
supply finiteness by their proved rules, without an exceptional-set premise.
The event equivalence fixes times and all oriented witnesses; it is not a
claim that the two observation histories or their phase endpoints are equal.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set Boltzmann.Molecule
open scoped NNReal

/-- A finite INCOMING event carrier admits an earlier closed cut above
any specified lower bound. No event at the incoming observation is included,
even when that observation is itself a genuine collision time. -/
theorem alexander_exists_incomingClosedCut
    {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N} {T lower : ℝ≥0}
    (finite : (collisionTimes ε γ ∩ Iio T).Finite) (before : lower < T) :
    ∃ U : ℝ≥0, lower < U ∧ U < T ∧ ¬ CollisionAt ε γ U ∧
      ∀ t : ℝ≥0, CollisionAt ε γ t → (t < T ↔ t ≤ U) := by
  by_cases nonempty : (collisionTimes ε γ ∩ Iio T).Nonempty
  · obtain ⟨last, member, maximal⟩ :=
      Set.exists_max_image (collisionTimes ε γ ∩ Iio T) id finite nonempty
    obtain ⟨U, after, earlier⟩ := exists_between (max_lt before member.2)
    have lastBefore : last < U := (le_max_right lower last).trans_lt after
    have law : ∀ t : ℝ≥0, CollisionAt ε γ t → (t < T ↔ t ≤ U) := by
      intro t collision
      exact ⟨fun incoming => (maximal t ⟨collision, incoming⟩).trans lastBefore.le,
        fun closed => closed.trans_lt earlier⟩
    refine ⟨U, (le_max_left lower last).trans_lt after, earlier, ?_, law⟩
    intro collision
    exact (not_le_of_gt lastBefore) (maximal U ⟨collision, earlier⟩)
  · obtain ⟨U, after, earlier⟩ := exists_between before
    refine ⟨U, after, earlier, fun collision => nonempty ⟨U, collision, earlier⟩, ?_⟩
    intro t collision
    exact ⟨fun incoming => (nonempty ⟨t, collision, incoming⟩).elim,
      fun closed => closed.trans_lt earlier⟩

/-- The earlier-cut event equivalence fixes every physical time and
every ordered colliding pair and normal. Its source is CLOSED at the earlier
cut; its target is STRICTLY before the original observation. -/
theorem alexander_exists_incomingClosedCut_eventEquiv
    {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N} {T lower : ℝ≥0}
    (finite : (collisionTimes ε γ ∩ Iio T).Finite) (before : lower < T) :
    ∃ U : ℝ≥0, lower < U ∧ U < T ∧ ¬ CollisionAt ε γ U ∧
      collisionTimes ε γ ∩ Iic U = collisionTimes ε γ ∩ Iio T ∧
      ∃ equiv : CollisionOccurrenceOn ε γ U ≃ AlexanderIncomingCollisionTime ε γ T,
        (∀ event, (equiv event).1 = event.time) ∧
        ∀ (event : CollisionOccurrenceOn ε γ U) (i j : Fin N) (ω : Boltzmann.Velocity d),
          CollisionAtPair ε γ (equiv event).1 i j ω ↔ CollisionAtPair ε γ event.time i j ω := by
  obtain ⟨U, after, earlier, free, exactLaw⟩ := alexander_exists_incomingClosedCut finite before
  exact ⟨U, after, earlier, free, alexander_closedIncoming_timeSet_eq exactLaw,
    alexanderClosedIncomingEventEquiv exactLaw, alexanderClosedIncomingEventEquiv_time exactLaw,
    alexanderClosedIncomingEventEquiv_collisionAtPair_iff exactLaw⟩

/-- Every ACTUAL truncated certificate supplies the finite carrier
needed for an earlier incoming cut. No regular-initial-state, collision-count
or reduction-oracle hypothesis is added to the physical certificate. -/
theorem ModifiedDynamicsCertificate.truncated_exists_incomingClosedCut
    {d N Λ Γ : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (certificate : ModifiedDynamicsCertificate ε (alexanderTruncatedHistoryGoverningProperty Λ Γ) Z)
    (particleCap : 1 ≤ Λ) {T lower : ℝ≥0} (before : lower < T) :
    ∃ U : ℝ≥0, lower < U ∧ U < T ∧ ¬ Boltzmann.HardSphere.CollisionAt ε certificate.trajectory U ∧
      ∀ t : ℝ≥0, Boltzmann.HardSphere.CollisionAt ε certificate.trajectory t → (t < T ↔ t ≤ U) :=
  alexander_exists_incomingClosedCut
    ((certificate.truncatedCollisionCount_le_without_exceptionalPremise particleCap).1.inter_of_left (Iio T))
    before

/-- The actual parsed-prescribed rule likewise supplies the earlier
cut without a finite-count, regular-initial-state or semantic-oracle premise.
The lower bound can be the original layer boundary, preserving that band. -/
theorem ModifiedDynamicsCertificate.parsedPrescribed_exists_incomingClosedCut
    {d : ℕ} {ε : ℝ} {data : MoleculeData}
    {labels : NormalizedLineLabeling data.incidence}
    {Z : Boltzmann.Configuration d data.incidence.lineCount}
    (certificate : ModifiedDynamicsCertificate ε
      (alexanderPrescribedHistoryGoverningProperty data labels) Z)
    {T lower : ℝ≥0} (before : lower < T) :
    ∃ U : ℝ≥0, lower < U ∧ U < T ∧ ¬ Boltzmann.HardSphere.CollisionAt ε certificate.trajectory U ∧
      ∀ t : ℝ≥0, Boltzmann.HardSphere.CollisionAt ε certificate.trajectory t → (t < T ↔ t ≤ U) :=
  alexander_exists_incomingClosedCut
    (certificate.parsedPrescribedCollisionCount_le_without_exceptionalPremise.1.inter_of_left (Iio T)) before

end Boltzmann.HardSphere
