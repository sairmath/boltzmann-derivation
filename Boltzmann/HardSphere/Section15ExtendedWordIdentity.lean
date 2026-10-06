module

public import Boltzmann.HardSphere.Section15ExtendedWordSuffixIdentity

/-!
# Genuine E-word identity on the original ordered event positions

Source: Definitions 3.7 and 4.1 and Appendix A of arXiv:2408.07818v3.
Every admitted all-pair open-gap word is the SAME actual canonical history,
up to the orientation of each pair. This is stronger than equal length or
endpoint output: event order, physical participants and multiplicity remain.

Initial and outgoing boundary exclusions remain explicit in this pointwise
statement. A separate theorem discharges them on one initial AE set. No
arbitrary trajectory inherits an AE assertion, and no physical error bound
or bad-domain converse is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ExtendedDynamicsCertificate
open Boltzmann.Molecule Set
open scoped NNReal
noncomputable section

/-- An admitted E word is the original actual unordered event sequence,
under explicit pointwise boundary exclusions. -/
theorem section15_extended_word_unordered_of_boundaryExclusion
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {initial : Configuration d M.lineCount}
    (certificate : ExtendedDynamicsCertificate epsilon initial)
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
    (admitted : definition73ActualCollisionWordOpenGapGate certificate.diameter_positive word
      0 (query : ℝ) (fun line => initial (labels line))) :
    Section15SameUnorderedLineWord word (regular.strictPastCanonicalCollisionLineWord labels) := by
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
  · have gap := certificate.section15_canonical_extended_empty_gap labels regular empty
    have wordEmpty := definition73ActualCollisionWordOpenGapGate_eq_nil_of_no_contact
      certificate.diameter_positive phases 0 (query : ℝ) gap noLower word admitted
    subst word
    have canonicalEmpty : regular.strictPastCanonicalCollisionLineWord labels = [] := by
      apply List.length_eq_zero_iff.mp
      rw [regular.strictPastCanonicalCollisionLineWord_length labels, empty]
    rw [canonicalEmpty]
    exact List.Forall₂.nil
  · let first : Fin regular.strictPastCollisionCount := ⟨0, Nat.pos_of_ne_zero empty⟩
    have firstPositive : 0 < regular.strictPastCollisionTime first := by
      apply lt_of_le_of_ne (show (0 : ℝ≥0) ≤ regular.strictPastCollisionTime first from zero_le)
      intro equal
      apply noCollision
      simpa only [← equal] using (regular.strictPastCollisionTime_spec first).1
    have phaseEq := certificate.strictPastIncomingLinePhases_first_eq_initial labels regular first rfl
    have incoming := certificate.strictPastIncomingLinePhases_reader labels regular first
    have event := certificate.strictPastLinePhases_actualUpdate labels regular first
    have gap := certificate.section15_canonical_extended_initial_gap labels regular first rfl
    rw [phaseEq] at incoming event gap
    let pair := regular.strictPastCollisionLinePair labels first
    have contact := definition73ActualCollisionContactTime_spec epsilon
      (z := (phases pair.1.1, phases pair.1.2)) event.1
    rw [event.2.1] at contact
    obtain ⟨head, tail, rfl, selected⟩ := definition73ActualCollisionWordOpenGapGate_head_time_eq
      certificate.diameter_positive phases 0 (regular.strictPastCollisionTime first : ℝ) (query : ℝ)
      (NNReal.coe_lt_coe.mpr firstPositive)
      (NNReal.coe_lt_coe.mpr (regular.strictPastCollisionTime_spec first).2)
      pair.1.1 pair.1.2 pair.2 contact.1 contact.2 gap noLower word admitted
    obtain ⟨samePair, outgoing⟩ := certificate.section15_extended_matchedHead_update
      labels regular first phases incoming head admitted.1 selected
    have tailAdmitted := admitted.2.2.2.2
    rw [selected] at tailAdmitted
    have finish : first.val + 1 + (regular.strictPastCollisionCount - 1) =
        regular.strictPastCollisionCount := by
      dsimp only [first]
      omega
    have tailSame := certificate.section15_extended_suffix_unordered_of_boundaryExclusion
      labels regular noOutgoing (regular.strictPastCollisionCount - 1) first finish
      (definition73ActualCollisionBranch certificate.diameter_positive head.1.1 head.1.2 head.2 phases)
      outgoing tail tailAdmitted
    have split := regular.section15_canonicalWord_drop_event labels first
    simp only [first, List.drop_zero] at split
    rw [split]
    exact List.Forall₂.cons samePair tailSame

end
end Boltzmann.HardSphere.ExtendedDynamicsCertificate
