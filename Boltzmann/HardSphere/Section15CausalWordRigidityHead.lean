module

public import Boltzmann.HardSphere.Section15CausalCanonicalWord

/-!
# A matched causal head is the same actual event up to orientation

Source: arXiv:2408.07818v3, Definitions 3.7, 3.15 and 4.3,
and Appendix A, printed pages 27, 29--30, 35 and 187--188. A candidate
strict contact at the already matched actual time is enabled on the SAME
preceding original word. The supplied causal certificate therefore makes
it a genuine collision. Exact two-particle discontinuity identifies its
UNORDERED pair with the canonical event; its own full branch update gives
the genuine outgoing limit. No ordered pair equality is asserted.

The lower-boundary helper retains precisely the explicit post-collision
pre-collision exclusion used in BareExtendedFiniteHistoryWordRigidity.
It derives a strict affine contact exclusion by uniqueness of actual full
right limits. Finiteness does not discharge that boundary condition.
These are local pointwise steps, not a whole rigidity or AE theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate
open Boltzmann.Molecule Filter Set
open scoped NNReal Topology
noncomputable section

variable {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
  {initial : Configuration d M.lineCount}
  (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
  (certificate : ModifiedDynamicsCertificate epsilon
    (section15CausalHistoryGoverning reading Lambda Gamma) initial)
  (labels : NormalizedLineLabeling M)
  {query : ℝ≥0} (regular : RegularTrajectoryOn epsilon certificate.trajectory query)

/-- Matching the actual clock and the SAME prior gate turns this candidate
head into a genuine collision of the original certified trajectory. -/
theorem section15_causal_matchedHead_collision
    (index : Fin regular.strictPastCollisionCount)
    (phases : Definition73LinePhaseConfiguration d M)
    (reader : ∀ line,
      certificate.trajectory (regular.strictPastCollisionTime index) (labels line) =
        Kinetic.freeTransport (regular.strictPastCollisionTime index : ℝ) (phases line))
    (head : {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (enabled : section15LineWordPairEnabled reading Lambda Gamma
      ((regular.strictPastCanonicalCollisionLineWord labels).take index.val) head.1.1 head.1.2)
    (member : (phases head.1.1, phases head.1.2) ∈ definition73StrictIncomingContactDomain epsilon)
    (selected : definition73ActualCollisionContactTime epsilon (phases head.1.1, phases head.1.2) =
      (regular.strictPastCollisionTime index : ℝ)) :
    ∃ normal : Velocity d,
      CollisionAtPair epsilon certificate.trajectory (regular.strictPastCollisionTime index)
        (labels head.1.1) (labels head.1.2) normal := by
  have contact := definition73ActualCollisionContactTime_spec epsilon
    (z := (phases head.1.1, phases head.1.2)) member
  rw [selected] at contact
  have physical : PrecollisionalAt epsilon certificate.trajectory
      (regular.strictPastCollisionTime index) (labels head.1.1) (labels head.1.2)
      (definition73ContactNormal epsilon
        ((regular.strictPastCollisionTime index : ℝ), (phases head.1.1, phases head.1.2))) := by
    refine ⟨labels.injective.ne head.2, ?_⟩
    rw [reader head.1.1, reader head.1.2]
    exact precollisionalAtNormal_freeTransport_of_strictIncomingContact
      certificate.diameter_positive (phases head.1.1, phases head.1.2)
      (regular.strictPastCollisionTime index : ℝ) contact.1 contact.2
  rw [regular.section15_canonicalWord_prefix_at_event labels index,
    section15LineWordPairEnabled_actual_iff labels] at enabled
  let earlier := regular.mono (regular.strictPastCollisionTime_spec index).2.le
  have guard : section15CausalHistoryGoverning reading Lambda Gamma
      (regular.strictPastCollisionTime index) (certificate.history (regular.strictPastCollisionTime index))
      (distinctParticlePair (labels head.1.1) (labels head.1.2) physical.1) = true :=
    (section15CausalHistoryGoverning_actual_iff earlier reading Lambda Gamma _).mpr
      ((earlier.section15FiniteHistoryPairGate_mk reading Lambda Gamma _ _ physical.1).mpr enabled)
  exact (certificate.exists_collisionAtPair_iff (regular.strictPastCollisionTime index) physical.1).mpr
    ⟨⟨_, physical⟩, guard⟩

/-- The candidate pair may be reversed. Its unordered event identity and
its OWN actual branch's full outgoing limit are nevertheless both proved. -/
theorem section15_causal_matchedHead_update
    (index : Fin regular.strictPastCollisionCount)
    (phases : Definition73LinePhaseConfiguration d M)
    (reader : ∀ line,
      certificate.trajectory (regular.strictPastCollisionTime index) (labels line) =
        Kinetic.freeTransport (regular.strictPastCollisionTime index : ℝ) (phases line))
    (head : {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (enabled : section15LineWordPairEnabled reading Lambda Gamma
      ((regular.strictPastCanonicalCollisionLineWord labels).take index.val) head.1.1 head.1.2)
    (member : (phases head.1.1, phases head.1.2) ∈ definition73StrictIncomingContactDomain epsilon)
    (selected : definition73ActualCollisionContactTime epsilon (phases head.1.1, phases head.1.2) =
      (regular.strictPastCollisionTime index : ℝ)) :
    Sym2.mk head.1.1 head.1.2 =
        Sym2.mk (regular.strictPastCollisionLinePair labels index).1.1
          (regular.strictPastCollisionLinePair labels index).1.2 ∧
      Tendsto certificate.trajectory
        (𝓝[Ioi (regular.strictPastCollisionTime index)] (regular.strictPastCollisionTime index))
        (𝓝 (fun particle => Kinetic.freeTransport (regular.strictPastCollisionTime index : ℝ)
          (definition73ActualCollisionBranch certificate.diameter_positive
            head.1.1 head.1.2 head.2 phases (labels.symm particle)))) := by
  obtain ⟨normal, collision⟩ := certificate.section15_causal_matchedHead_collision reading Lambda Gamma
    labels regular index phases reader head enabled member selected
  obtain ⟨actualNormal, actualCollision⟩ := regular.strictPastCollisionLinePair_collision labels index
  refine ⟨?_, ?_⟩
  · apply Sym2.map.injective (f := labels) labels.injective
    simp only [Sym2.map_mk]
    exact Sym2.eq_iff.mpr (collision.eq_or_swap actualCollision)
  · have outgoing := (actualCollision_selectedTime_and_twoLineUpdate_rightGerm
      certificate.diameter_positive certificate.admissible labels phases collision reader).2.2
    apply tendsto_pi_nhds.mpr
    intro particle
    simpa only [labels.apply_symm_apply, definition73ActualCollisionBranch_apply] using
      (tendsto_pi_nhds.mp outgoing) (labels.symm particle)

/-- The original explicit post-collision boundary condition excludes a
new strict contact at the lower endpoint of this actual outgoing gap. -/
theorem section15_causal_noLowerContact_of_outgoing
    (index : Fin regular.strictPastCollisionCount)
    (phases : Definition73LinePhaseConfiguration d M)
    (outgoing : Tendsto certificate.trajectory
      (𝓝[Ioi (regular.strictPastCollisionTime index)] (regular.strictPastCollisionTime index))
      (𝓝 (fun particle => Kinetic.freeTransport (regular.strictPastCollisionTime index : ℝ)
        (phases (labels.symm particle)))))
    (noPost : ∀ (first second : Fin M.lineCount) (normal : Velocity d),
      CollisionAtPair epsilon certificate.trajectory (regular.strictPastCollisionTime index)
        first second normal →
      ∀ (left right : Fin M.lineCount), left ≠ right → ∀ candidateNormal : Velocity d,
        ¬ PrecollisionalAtNormal epsilon
          (configurationCollisionUpdate (certificate.trajectory (regular.strictPastCollisionTime index))
            first second normal left)
          (configurationCollisionUpdate (certificate.trajectory (regular.strictPastCollisionTime index))
            first second normal right) candidateNormal) :
    ∀ left right : M.Line, left ≠ right →
      ¬ ((regular.strictPastCollisionTime index : ℝ) ∈ definition73IncomingTimes
          ((phases left).1 - (phases right).1) ((phases left).2 - (phases right).2) ∧
        ‖(phases left).1 - (phases right).1 +
          (regular.strictPastCollisionTime index : ℝ) •
            ((phases left).2 - (phases right).2)‖ = epsilon) := by
  obtain ⟨first, second, normal, collision⟩ := (regular.strictPastCollisionTime_spec index).1
  have actual := tendsto_nhds_unique outgoing
    (certificate.admissible.tendsto_configurationCollisionUpdate_of_collisionAtPair collision)
  have reader (line : M.Line) :
      Kinetic.freeTransport (regular.strictPastCollisionTime index : ℝ) (phases line) =
        configurationCollisionUpdate (certificate.trajectory (regular.strictPastCollisionTime index))
          first second normal (labels line) := by
    simpa only [labels.symm_apply_apply] using congrFun actual (labels line)
  intro left right different contact
  have physical := precollisionalAtNormal_freeTransport_of_strictIncomingContact
    certificate.diameter_positive (phases left, phases right)
    (regular.strictPastCollisionTime index : ℝ) contact.1 contact.2
  rw [reader left, reader right] at physical
  exact noPost first second normal collision (labels left) (labels right)
    (labels.injective.ne different) _ physical

end
end Boltzmann.HardSphere.ModifiedDynamicsCertificate
