module

public import Boltzmann.HardSphere.Section15PrescribedWordRigiditySuffix

/-!
# Every admitted prescribed word has the actual event count and full output

An arbitrary admitted word is matched to the same original certificate,
allowing opposite orientations of each collision pair. The pointwise
hypotheses retain precisely the physical lower-boundary exclusions:
no initial radius contact and no pre-collisional pair in an actual full
outgoing configuration. They are not inferred from finite regularity.
The strict-past word keeps the incoming query state even at collisions.

There is no assumed final event count, output alignment, associated
reduction or geometric governing oracle. Common AE boundary discharge
and selected-flow measurability are separate consumers.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate
open Boltzmann.Molecule Set
open scoped NNReal
noncomputable section

/-- Every prescribed admitted candidate has the actual strict-event length
and physical output, under the original explicit pointwise boundary
exclusions. Ordered pair witnesses are never asserted equal. -/
theorem section15_prescribed_word_length_output_of_boundaryExclusion
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
    {initial : Configuration d data.incidence.lineCount}
    (labels : NormalizedLineLabeling data.incidence)
    (certificate : ModifiedDynamicsCertificate epsilon
      (section15PrescribedHistoryGoverning labels) initial)
    {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
    (noInitialContact : ∀ (first second : Fin data.incidence.lineCount), first ≠ second →
      dist (initial first).1 (initial second).1 ≠ epsilon)
    (noOutgoing : ∀ (time : ℝ≥0), time ≤ query →
      ∀ (first second : Fin data.incidence.lineCount) (normal : Velocity d),
        CollisionAtPair epsilon certificate.trajectory time first second normal →
        ∀ (left right : Fin data.incidence.lineCount), left ≠ right → ∀ candidateNormal : Velocity d,
          ¬ PrecollisionalAtNormal epsilon
            (configurationCollisionUpdate (certificate.trajectory time) first second normal left)
            (configurationCollisionUpdate (certificate.trajectory time) first second normal right)
            candidateNormal)
    (word : List {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2})
    (admitted : definition73HistoryWordGate certificate.diameter_positive (section15PrescribedLineWordEnabled labels) word
      [] 0 (query : ℝ) (fun line => initial (labels line))) :
    word.length = regular.strictPastCollisionCount ∧
      definition73ActualCollisionWordBranch certificate.diameter_positive word
          (fun line => initial (labels line)) =
        definition73PhysicalLineClockMeasurableEquiv labels (query : ℝ)
          (certificate.trajectory query) := by
  let phases : Definition73LinePhaseConfiguration d data.incidence := fun line => initial (labels line)
  have noCollision : ¬ Boltzmann.HardSphere.CollisionAt epsilon certificate.trajectory 0 := by
    rintro ⟨first, second, normal, collision⟩
    have contact := contactAtNormal_dist certificate.diameter_positive.le collision.precollisional.2.1
    rw [certificate.initial] at contact
    exact noInitialContact first second collision.discontinuities.distinct contact
  have noLower : ∀ left right : data.incidence.Line, left ≠ right →
      ¬ ((0 : ℝ) ∈ definition73IncomingTimes
          ((phases left).1 - (phases right).1) ((phases left).2 - (phases right).2) ∧
        ‖(phases left).1 - (phases right).1 +
          (0 : ℝ) • ((phases left).2 - (phases right).2)‖ = epsilon) := by
    intro left right different contact
    apply noInitialContact (labels left) (labels right) (labels.injective.ne different)
    simpa only [phases, zero_smul, add_zero, dist_eq_norm] using contact.2
  by_cases empty : regular.strictPastCollisionCount = 0
  · have gap := certificate.section15_prescribed_canonical_empty_gap labels regular empty
    have wordEmpty := definition73HistoryWordGate_eq_nil_of_no_contact certificate.diameter_positive
      (section15PrescribedLineWordEnabled labels) [] phases 0 (query : ℝ) gap noLower word admitted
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
    have enabled := certificate.section15_prescribed_canonicalEvent_enabled labels regular first
    have gap := certificate.section15_prescribed_canonical_initial_gap labels regular first rfl
    rw [phaseEq] at incoming event gap
    simp only [first, List.take_zero] at enabled gap
    let pair := regular.strictPastCollisionLinePair labels first
    have contact := definition73ActualCollisionContactTime_spec epsilon
      (z := (phases pair.1.1, phases pair.1.2)) event.1
    rw [event.2.1] at contact
    obtain ⟨head, tail, rfl, selected⟩ := definition73HistoryWordGate_head_time_eq
      certificate.diameter_positive (section15PrescribedLineWordEnabled labels) [] phases
      0 (regular.strictPastCollisionTime first : ℝ) (query : ℝ)
      (NNReal.coe_lt_coe.mpr firstPositive)
      (NNReal.coe_lt_coe.mpr (regular.strictPastCollisionTime_spec first).2)
      pair.1.1 pair.1.2 pair.2 enabled contact.1 contact.2 gap noLower word admitted
    rw [definition73HistoryWordGate_cons_iff] at admitted
    obtain ⟨samePair, outgoing⟩ := certificate.section15_prescribed_matchedHead_update
      labels regular first phases incoming head admitted.1 admitted.2.1 selected
    have tailAdmitted := admitted.2.2.2.2.2
    rw [selected] at tailAdmitted
    have samePast := section15PrescribedPhysicalWordOfLines_append_event_eq labels
      (first := []) rfl head pair samePair
    have normalized := (section15PrescribedHistoryWordGate_congr_past certificate.diameter_positive
      labels tail samePast (regular.strictPastCollisionTime first : ℝ) (query : ℝ)
      (definition73ActualCollisionBranch certificate.diameter_positive
        head.1.1 head.1.2 head.2 phases)).mp tailAdmitted
    have pastEq := regular.section15_canonicalWord_take_succ_event labels first
    simp only [first, List.take_zero, List.nil_append] at pastEq
    rw [List.nil_append, ← pastEq] at normalized
    have finish : first.val + 1 + (regular.strictPastCollisionCount - 1) =
        regular.strictPastCollisionCount := by
      dsimp only [first]
      omega
    obtain ⟨length, output⟩ := certificate.section15_prescribed_suffix_length_output_of_boundaryExclusion
      labels regular noOutgoing (regular.strictPastCollisionCount - 1)
      first finish (definition73ActualCollisionBranch certificate.diameter_positive
        head.1.1 head.1.2 head.2 phases) outgoing tail normalized
    refine ⟨?_, output⟩
    change tail.length + 1 = regular.strictPastCollisionCount
    omega

end
end Boltzmann.HardSphere.ModifiedDynamicsCertificate
