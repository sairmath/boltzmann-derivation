module

public import Boltzmann.HardSphere.Section15CausalWordRigidityHead
public import Boltzmann.Molecule.Section15CausalHeadTimeMatching
public import Boltzmann.Molecule.Section15CausalWordHistoryCongruence

/-!
# Rigidity of a candidate causal suffix after an actual event

Source: arXiv:2408.07818v3, Definitions 3.7, 3.15 and 4.3,
and Appendix A, printed pages 27, 29--30, 35 and 187--188. Induction
matches every admitted candidate head to the next genuine event. The
candidate head may use the reverse orientation. Its newly appended past
is transported using equality of the unordered pair at that exact event
position; no ordered-word equality is assumed or concluded.

The complete outgoing right limit is propagated for the candidate's own
branch update. The terminal free reader fixes its full actual output.
The explicit post-collision boundary exclusion is precisely the pointwise
condition of BareExtendedFiniteHistoryWordRigidity; it is not inferred
from regularity or an AE input. No suffix length or output is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate
open Boltzmann.Molecule Filter Set
open scoped NNReal Topology
noncomputable section

/-- Every admitted candidate suffix has exactly the remaining number of
actual events and the actual incoming query output. Its phase is tied to
the original trajectory by a genuine full outgoing limit, not by a final
output correspondence hypothesis. -/
theorem section15_causal_suffix_length_output_of_boundaryExclusion
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {initial : Configuration d M.lineCount}
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (certificate : ModifiedDynamicsCertificate epsilon
      (section15CausalHistoryGoverning reading Lambda Gamma) initial)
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
      section15CausalWordGate certificate.diameter_positive reading Lambda Gamma word
        ((regular.strictPastCanonicalCollisionLineWord labels).take (index.val + 1))
        (regular.strictPastCollisionTime index : ℝ) (query : ℝ) phases →
      word.length = remaining ∧
        definition73ActualCollisionWordBranch certificate.diameter_positive word phases =
          definition73PhysicalLineClockMeasurableEquiv labels (query : ℝ)
            (certificate.trajectory query) := by
  induction remaining with
  | zero =>
    intro index finish phases outgoing word admitted
    have isLast : index.val + 1 = regular.strictPastCollisionCount := by omega
    have interval := regular.collisionFreeInterval_strictPast_terminal index isLast
    obtain ⟨reader, gap⟩ := certificate.section15_causalLineGap_and_reader_of_outgoing
      reading Lambda Gamma labels regular interval phases outgoing
    rw [← regular.section15_canonicalWord_eq_physicalLines labels] at gap
    have pastEq : (regular.strictPastCanonicalCollisionLineWord labels).take (index.val + 1) =
        regular.strictPastCanonicalCollisionLineWord labels := by
      rw [isLast, ← regular.strictPastCanonicalCollisionLineWord_length labels, List.take_length]
    rw [← pastEq] at gap
    have noLower := certificate.section15_causal_noLowerContact_of_outgoing reading Lambda Gamma
      labels regular index phases outgoing (noOutgoing _ (regular.strictPastCollisionTime_spec index).2.le)
    have empty := section15CausalWordGate_eq_nil_of_no_contact certificate.diameter_positive
      reading Lambda Gamma _ phases (regular.strictPastCollisionTime index : ℝ) (query : ℝ)
      gap noLower word admitted
    subst word
    refine ⟨rfl, ?_⟩
    funext line
    rw [definition73PhysicalLineClockMeasurableEquiv_apply,
      reader query ⟨interval.1, le_rfl⟩ line,
      ← Kinetic.freeTransport_add, neg_add_cancel, Kinetic.freeTransport_zero]
    rfl
  | succ remaining induction =>
    intro index finish phases outgoing word admitted
    let next : Fin regular.strictPastCollisionCount := ⟨index.val + 1, by omega⟩
    have nextFinish : next.val + 1 + remaining = regular.strictPastCollisionCount := by
      dsimp only [next]
      omega
    have interval := regular.collisionFreeInterval_strictPast_adjacent index next rfl
    obtain ⟨reader, gap⟩ := certificate.section15_causalLineGap_and_reader_of_outgoing
      reading Lambda Gamma labels (regular.mono (regular.strictPastCollisionTime_spec next).2.le)
      interval phases outgoing
    rw [← regular.section15_canonicalWord_prefix_at_event labels next] at gap
    have incoming := reader (regular.strictPastCollisionTime next) ⟨interval.1, le_rfl⟩
    have event := certificate.actualCanonicalEvent_fullUpdate labels regular next phases incoming
    let pair := regular.strictPastCollisionLinePair labels next
    have contact := definition73ActualCollisionContactTime_spec epsilon
      (z := (phases pair.1.1, phases pair.1.2)) event.1
    rw [event.2.1] at contact
    have noLower := certificate.section15_causal_noLowerContact_of_outgoing reading Lambda Gamma
      labels regular index phases outgoing (noOutgoing _ (regular.strictPastCollisionTime_spec index).2.le)
    obtain ⟨head, tail, rfl, selected⟩ := section15CausalWordGate_head_time_eq
      certificate.diameter_positive reading Lambda Gamma
      ((regular.strictPastCanonicalCollisionLineWord labels).take next.val) phases
      (regular.strictPastCollisionTime index : ℝ) (regular.strictPastCollisionTime next : ℝ)
      (query : ℝ) (NNReal.coe_lt_coe.mpr interval.1)
      (NNReal.coe_lt_coe.mpr (regular.strictPastCollisionTime_spec next).2)
      pair.1.1 pair.1.2 pair.2
      (certificate.section15_canonicalEvent_enabled reading Lambda Gamma regular labels next)
      contact.1 contact.2 gap noLower word admitted
    obtain ⟨samePair, nextOutgoing⟩ := certificate.section15_causal_matchedHead_update
      reading Lambda Gamma labels regular next phases incoming head admitted.1 admitted.2.1 selected
    have tailAdmitted := admitted.2.2.2.2.2
    rw [selected] at tailAdmitted
    have samePast := section15SameUnorderedLineWord_append_event
      (section15SameUnorderedLineWord_refl
        ((regular.strictPastCanonicalCollisionLineWord labels).take next.val)) head pair samePair
    have normalized := (section15CausalWordGate_congr_past certificate.diameter_positive
      reading Lambda Gamma tail samePast (regular.strictPastCollisionTime next : ℝ) (query : ℝ)
      (definition73ActualCollisionBranch certificate.diameter_positive
        head.1.1 head.1.2 head.2 phases)).mp tailAdmitted
    rw [← regular.section15_canonicalWord_take_succ_event labels next] at normalized
    obtain ⟨length, output⟩ := induction next nextFinish
      (definition73ActualCollisionBranch certificate.diameter_positive head.1.1 head.1.2 head.2 phases)
      nextOutgoing tail normalized
    refine ⟨?_, output⟩
    simpa only [List.length_cons] using congrArg Nat.succ length

end
end Boltzmann.HardSphere.ModifiedDynamicsCertificate
