module

public import Boltzmann.HardSphere.Section15ExtendedWordHeadIdentity

/-!
# Every admitted E suffix has the SAME original unordered event sequence

Source: Definitions 3.7 and 4.1 and Appendix A of arXiv:2408.07818v3.
An admitted word is matched event by event, not identified from its length
or endpoint output. Original list positions and repeated-pair multiplicity
are retained. The candidate's own outgoing update advances the induction.
Only pair orientation is forgotten, through the explicit Forall2 relation.

The actual finite E certificate and pointwise outgoing boundary exclusion
are explicit. Their AE application is separate. No global word converse,
bad-domain identification, molecular integral or error estimate is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ExtendedDynamicsCertificate

open Boltzmann.Molecule Filter Set
open scoped NNReal Topology

noncomputable section

/-- Exact original event identity for the remaining candidate suffix,
under the same explicit physical outgoing exclusion as finite-word rigidity. -/
theorem section15_extended_suffix_unordered_of_boundaryExclusion
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {initial : Configuration d M.lineCount}
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (labels : NormalizedLineLabeling M) {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
    (noOutgoing : ∀ (time : ℝ≥0), time ≤ query →
      ∀ (first second : Fin M.lineCount) (normal : Velocity d),
        CollisionAtPair epsilon certificate.trajectory time first second normal →
        ∀ (left right : Fin M.lineCount), left ≠ right → ∀ candidateNormal : Velocity d,
          ¬ PrecollisionalAtNormal epsilon
            (configurationCollisionUpdate (certificate.trajectory time) first second normal left)
            (configurationCollisionUpdate (certificate.trajectory time) first second normal right)
            candidateNormal)
    (remaining : ℕ) :
    ∀ (index : Fin regular.strictPastCollisionCount)
      (_finish : index.val + 1 + remaining = regular.strictPastCollisionCount)
      (phases : Definition73LinePhaseConfiguration d M)
      (_outgoing : Tendsto certificate.trajectory
        (𝓝[Ioi (regular.strictPastCollisionTime index)] (regular.strictPastCollisionTime index))
        (𝓝 (fun particle => Kinetic.freeTransport (regular.strictPastCollisionTime index : ℝ)
          (phases (labels.symm particle)))))
      (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}),
      definition73ActualCollisionWordOpenGapGate certificate.diameter_positive word
        (regular.strictPastCollisionTime index : ℝ) (query : ℝ) phases →
      Section15SameUnorderedLineWord word
        ((regular.strictPastCanonicalCollisionLineWord labels).drop (index.val + 1)) := by
  induction remaining with
  | zero =>
    intro index finish phases outgoing word admitted
    have isLast : index.val + 1 = regular.strictPastCollisionCount := by omega
    have interval := regular.collisionFreeInterval_strictPast_terminal index isLast
    have gap := (certificate.actualOpenGapGate_and_reader_of_outgoing labels phases interval outgoing).2
    have noLower := certificate.admissible.section15_noLowerContact_of_outgoing
      certificate.diameter_positive labels (regular.strictPastCollisionTime_spec index).1 phases outgoing
      (noOutgoing _ (regular.strictPastCollisionTime_spec index).2.le)
    have empty := definition73ActualCollisionWordOpenGapGate_eq_nil_of_no_contact
      certificate.diameter_positive phases (regular.strictPastCollisionTime index : ℝ)
      (query : ℝ) gap noLower word admitted
    subst word
    rw [isLast, ← regular.strictPastCanonicalCollisionLineWord_length labels, List.drop_length]
    exact List.Forall₂.nil
  | succ remaining induction =>
    intro index finish phases outgoing word admitted
    let next : Fin regular.strictPastCollisionCount := ⟨index.val + 1, by omega⟩
    have nextFinish : next.val + 1 + remaining = regular.strictPastCollisionCount := by
      dsimp only [next]
      omega
    have interval := regular.collisionFreeInterval_strictPast_adjacent index next rfl
    obtain ⟨reader, gap⟩ := certificate.actualOpenGapGate_and_reader_of_outgoing
      labels phases interval outgoing
    have incoming := reader (regular.strictPastCollisionTime next) ⟨interval.1, le_rfl⟩
    have event := certificate.actualCanonicalEvent_fullUpdate labels regular next phases incoming
    let pair := regular.strictPastCollisionLinePair labels next
    have contact := definition73ActualCollisionContactTime_spec epsilon
      (z := (phases pair.1.1, phases pair.1.2)) event.1
    rw [event.2.1] at contact
    have noLower := certificate.admissible.section15_noLowerContact_of_outgoing
      certificate.diameter_positive labels (regular.strictPastCollisionTime_spec index).1 phases outgoing
      (noOutgoing _ (regular.strictPastCollisionTime_spec index).2.le)
    obtain ⟨head, tail, rfl, selected⟩ := definition73ActualCollisionWordOpenGapGate_head_time_eq
      certificate.diameter_positive phases (regular.strictPastCollisionTime index : ℝ)
      (regular.strictPastCollisionTime next : ℝ) (query : ℝ)
      (NNReal.coe_lt_coe.mpr interval.1)
      (NNReal.coe_lt_coe.mpr (regular.strictPastCollisionTime_spec next).2)
      pair.1.1 pair.1.2 pair.2 contact.1 contact.2 gap noLower word admitted
    obtain ⟨samePair, nextOutgoing⟩ := certificate.section15_extended_matchedHead_update
      labels regular next phases incoming head admitted.1 selected
    have tailAdmitted := admitted.2.2.2.2
    rw [selected] at tailAdmitted
    have tailSame := induction next nextFinish
      (definition73ActualCollisionBranch certificate.diameter_positive head.1.1 head.1.2 head.2 phases)
      nextOutgoing tail tailAdmitted
    change Section15SameUnorderedLineWord (head :: tail)
      ((regular.strictPastCanonicalCollisionLineWord labels).drop next.val)
    rw [regular.section15_canonicalWord_drop_event labels next]
    exact List.Forall₂.cons samePair tailSame

end
end Boltzmann.HardSphere.ExtendedDynamicsCertificate
