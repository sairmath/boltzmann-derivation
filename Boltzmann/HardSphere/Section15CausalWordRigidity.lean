module

public import Boltzmann.HardSphere.Section15CausalWordRigiditySuffix

/-!
# Every admitted causal word has the actual finite-history length and output

Source: arXiv:2408.07818v3, Definitions 3.7, 3.15 and 4.3,
and Appendix A, printed pages 27, 29--30, 35 and 187--188. The pointwise
theorem keeps EXACTLY the explicit boundary conditions of the existing
BareExtendedFiniteHistoryWordRigidity theorem: no initial radius contact
and no pre-collisional pair in any actual full outgoing configuration
through the query. Their AE discharge is separate, not a consequence of
the finite regular horizon supplied here.

An arbitrary word admitted by the causal enabled-pair rule is matched
event by event to the actual trajectory. Opposite pair orientations remain
possible. The conclusion is the actual event count and FULL incoming query
output, not ordered-word equality. Empty histories and time zero are kept;
a possible query-time collision is not executed by the strict-past word.

There is no associated reduction, globally sound layered oracle, additional
phase alignment, assumed final count/output, AE strengthening or global
trajectory existence assertion. This is actual pointwise word rigidity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate
open Boltzmann.Molecule Set
open scoped NNReal
noncomputable section

/-- Every causally admitted candidate has the actual strict-event length
and physical output, under the original explicit pointwise boundary
exclusions. Ordered pair witnesses are never asserted equal. -/
theorem section15_causal_word_length_output_of_boundaryExclusion
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {initial : Configuration d M.lineCount}
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (certificate : ModifiedDynamicsCertificate epsilon
      (section15CausalHistoryGoverning reading Lambda Gamma) initial)
    (labels : NormalizedLineLabeling M) {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
    (noInitialContact : ∀ (first second : Fin M.lineCount), first ≠ second →
      dist (initial first).1 (initial second).1 ≠ epsilon)
    (noOutgoing : ∀ (time : ℝ≥0), time ≤ query →
      ∀ (first second : Fin M.lineCount) (normal : Velocity d),
        CollisionAtPair epsilon certificate.trajectory time first second normal →
        ∀ (left right : Fin M.lineCount), left ≠ right → ∀ candidateNormal : Velocity d,
          ¬ PrecollisionalAtNormal epsilon
            (configurationCollisionUpdate (certificate.trajectory time) first second normal left)
            (configurationCollisionUpdate (certificate.trajectory time) first second normal right)
            candidateNormal)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (admitted : section15CausalWordGate certificate.diameter_positive reading Lambda Gamma word
      [] 0 (query : ℝ) (fun line => initial (labels line))) :
    word.length = regular.strictPastCollisionCount ∧
      definition73ActualCollisionWordBranch certificate.diameter_positive word
          (fun line => initial (labels line)) =
        definition73PhysicalLineClockMeasurableEquiv labels (query : ℝ)
          (certificate.trajectory query) := by
  let phases : Definition73LinePhaseConfiguration d M := fun line => initial (labels line)
  have noCollision : ¬ Boltzmann.HardSphere.CollisionAt epsilon certificate.trajectory 0 := by
    rintro ⟨first, second, normal, collision⟩
    have contact := contactAtNormal_dist certificate.diameter_positive.le collision.precollisional.2.1
    rw [certificate.initial] at contact
    exact noInitialContact first second collision.discontinuities.distinct contact
  have noLower : ∀ left right : M.Line, left ≠ right →
      ¬ ((0 : ℝ) ∈ definition73IncomingTimes
          ((phases left).1 - (phases right).1) ((phases left).2 - (phases right).2) ∧
        ‖(phases left).1 - (phases right).1 +
          (0 : ℝ) • ((phases left).2 - (phases right).2)‖ = epsilon) := by
    intro left right different contact
    apply noInitialContact (labels left) (labels right) (labels.injective.ne different)
    simpa only [phases, zero_smul, add_zero, dist_eq_norm] using contact.2
  by_cases empty : regular.strictPastCollisionCount = 0
  · have gap := certificate.section15_canonical_empty_gap reading Lambda Gamma labels regular empty
    have wordEmpty := section15CausalWordGate_eq_nil_of_no_contact certificate.diameter_positive
      reading Lambda Gamma [] phases 0 (query : ℝ) gap noLower word admitted
    subst word
    have canonicalEmpty : regular.strictPastCanonicalCollisionLineWord labels = [] := by
      apply List.length_eq_zero_iff.mp
      rw [regular.strictPastCanonicalCollisionLineWord_length labels, empty]
    have output := (certificate.physicalQuery_canonicalCollisionWord_of_regularTrajectoryOn
      labels query regular).2.1
    rw [canonicalEmpty] at output
    exact ⟨empty.symm, output⟩
  · let first : Fin regular.strictPastCollisionCount := ⟨0, Nat.pos_of_ne_zero empty⟩
    have firstPositive : 0 < regular.strictPastCollisionTime first := by
      apply lt_of_le_of_ne (show (0 : ℝ≥0) ≤ regular.strictPastCollisionTime first from zero_le)
      intro equal
      apply noCollision
      simpa only [← equal] using (regular.strictPastCollisionTime_spec first).1
    have phaseEq := certificate.strictPastIncomingLinePhases_first_eq_initial labels regular first rfl
    have incoming := certificate.strictPastIncomingLinePhases_reader labels regular first
    have event := certificate.strictPastLinePhases_actualUpdate labels regular first
    have enabled := certificate.section15_canonicalEvent_enabled reading Lambda Gamma regular labels first
    have gap := certificate.section15_canonical_initial_gap reading Lambda Gamma labels regular first rfl
    rw [phaseEq] at incoming event gap
    simp only [first, List.take_zero] at enabled gap
    let pair := regular.strictPastCollisionLinePair labels first
    have contact := definition73ActualCollisionContactTime_spec epsilon
      (z := (phases pair.1.1, phases pair.1.2)) event.1
    rw [event.2.1] at contact
    obtain ⟨head, tail, rfl, selected⟩ := section15CausalWordGate_head_time_eq
      certificate.diameter_positive reading Lambda Gamma [] phases
      0 (regular.strictPastCollisionTime first : ℝ) (query : ℝ)
      (NNReal.coe_lt_coe.mpr firstPositive)
      (NNReal.coe_lt_coe.mpr (regular.strictPastCollisionTime_spec first).2)
      pair.1.1 pair.1.2 pair.2 enabled contact.1 contact.2 gap noLower word admitted
    obtain ⟨samePair, outgoing⟩ := certificate.section15_causal_matchedHead_update
      reading Lambda Gamma labels regular first phases incoming head admitted.1 admitted.2.1 selected
    have tailAdmitted := admitted.2.2.2.2.2
    rw [selected] at tailAdmitted
    have samePast := section15SameUnorderedLineWord_append_event
      (section15SameUnorderedLineWord_refl ([] : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}))
      head pair samePair
    have normalized := (section15CausalWordGate_congr_past certificate.diameter_positive
      reading Lambda Gamma tail samePast (regular.strictPastCollisionTime first : ℝ) (query : ℝ)
      (definition73ActualCollisionBranch certificate.diameter_positive
        head.1.1 head.1.2 head.2 phases)).mp tailAdmitted
    have pastEq := regular.section15_canonicalWord_take_succ_event labels first
    simp only [first, List.take_zero, List.nil_append] at pastEq
    rw [List.nil_append, ← pastEq] at normalized
    have finish : first.val + 1 + (regular.strictPastCollisionCount - 1) =
        regular.strictPastCollisionCount := by
      dsimp only [first]
      omega
    obtain ⟨length, output⟩ := certificate.section15_causal_suffix_length_output_of_boundaryExclusion
      reading Lambda Gamma labels regular noOutgoing (regular.strictPastCollisionCount - 1)
      first finish (definition73ActualCollisionBranch certificate.diameter_positive
        head.1.1 head.1.2 head.2 phases) outgoing tail normalized
    refine ⟨?_, output⟩
    change tail.length + 1 = regular.strictPastCollisionCount
    omega

end
end Boltzmann.HardSphere.ModifiedDynamicsCertificate
