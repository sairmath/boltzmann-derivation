module

public import Boltzmann.HardSphere.Section15PrescribedCanonicalWordGaps

/-!
# Actual canonical-word coverage of the prescribed measurable branches

The only new induction proves the extra history filter on the existing
actual canonical word. Its prefixes, times and full incoming/outgoing
phases are the already constructed physical ones. Each next enabled-pair
test and each free-gap test comes from the actual prescribed certificate.
The old chronological gate and complete query output are then reused.

No arbitrary matching word, final source membership, phase alignment or
geometric Definition-3.17 identity is assumed. Empty histories, zero-time
events and incoming terminal collisions are retained. This is pointwise
coverage, not rigidity of competing words or whole-flow measurability.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate
open Boltzmann.Molecule Set
open scoped NNReal
noncomputable section

variable {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
  {initial : Configuration d data.incidence.lineCount}
  (labels : NormalizedLineLabeling data.incidence)
  (certificate : ModifiedDynamicsCertificate epsilon
    (section15PrescribedHistoryGoverning labels) initial)
  {query : ℝ≥0} (regular : RegularTrajectoryOn epsilon certificate.trajectory query)

/-- The genuine outgoing state of a processed event admits the exact
remaining suffix, with its literal preceding original word as the past. -/
theorem section15_prescribed_canonical_suffix_filter (remaining : ℕ) :
    ∀ (index : Fin regular.strictPastCollisionCount)
      (_finish : index.val + 1 + remaining = regular.strictPastCollisionCount),
      definition73HistoryWordFilter certificate.diameter_positive (section15PrescribedLineWordEnabled labels)
        ((regular.strictPastCanonicalCollisionLineWord labels).drop (index.val + 1))
        ((regular.strictPastCanonicalCollisionLineWord labels).take (index.val + 1))
        (regular.strictPastCollisionTime index : ℝ) (query : ℝ)
        (certificate.strictPastOutgoingLinePhases labels regular index) := by
  induction remaining with
  | zero =>
    intro index finish
    have isLast : index.val + 1 = regular.strictPastCollisionCount := by omega
    have lengthEq : index.val + 1 =
        (regular.strictPastCanonicalCollisionLineWord labels).length :=
      isLast.trans (regular.strictPastCanonicalCollisionLineWord_length labels).symm
    rw [lengthEq, List.drop_length, List.take_length]
    exact certificate.section15_prescribed_canonical_terminal_gap labels regular index isLast
  | succ remaining induction =>
    intro index finish
    let next : Fin regular.strictPastCollisionCount := ⟨index.val + 1, by omega⟩
    have nextFinish : next.val + 1 + remaining = regular.strictPastCollisionCount := by
      dsimp only [next]
      omega
    have tail := induction next nextFinish
    have phaseEq := certificate.strictPastOutgoingLinePhases_eq_nextIncoming
      labels regular index next rfl
    have event := certificate.strictPastLinePhases_actualUpdate labels regular next
    have gap := certificate.section15_prescribed_canonical_adjacent_gap labels
      regular index next rfl
    rw [phaseEq] at gap
    change definition73HistoryWordFilter certificate.diameter_positive (section15PrescribedLineWordEnabled labels)
      ((regular.strictPastCanonicalCollisionLineWord labels).drop next.val)
      ((regular.strictPastCanonicalCollisionLineWord labels).take next.val)
      (regular.strictPastCollisionTime index : ℝ) (query : ℝ)
      (certificate.strictPastOutgoingLinePhases labels regular index)
    rw [regular.section15_canonicalWord_drop_event labels next, phaseEq]
    dsimp only [definition73HistoryWordFilter]
    rw [event.2.1]
    refine ⟨certificate.section15_prescribed_canonicalEvent_enabled labels regular next,
      gap, ?_⟩
    rw [← regular.section15_canonicalWord_take_succ_event labels next]
    exact tail

/-- EVERY supplied actual regular prescribed certificate admits its existing
canonical word, starting from the original phase tuple and the empty past. -/
theorem section15_prescribed_canonical_word_filter :
    definition73HistoryWordFilter certificate.diameter_positive (section15PrescribedLineWordEnabled labels)
      (regular.strictPastCanonicalCollisionLineWord labels) [] 0 (query : ℝ)
      (fun line => initial (labels line)) := by
  by_cases empty : regular.strictPastCollisionCount = 0
  · have wordEmpty : regular.strictPastCanonicalCollisionLineWord labels = [] := by
      apply List.length_eq_zero_iff.mp
      rw [regular.strictPastCanonicalCollisionLineWord_length labels, empty]
    rw [wordEmpty]
    exact certificate.section15_prescribed_canonical_empty_gap labels regular empty
  · let first : Fin regular.strictPastCollisionCount := ⟨0, Nat.pos_of_ne_zero empty⟩
    have finish : first.val + 1 + (regular.strictPastCollisionCount - 1) =
        regular.strictPastCollisionCount := by
      dsimp only [first]
      omega
    have tail := certificate.section15_prescribed_canonical_suffix_filter labels regular (regular.strictPastCollisionCount - 1) first finish
    have phaseEq := certificate.strictPastIncomingLinePhases_first_eq_initial labels regular first rfl
    have event := certificate.strictPastLinePhases_actualUpdate labels regular first
    have enabled := certificate.section15_prescribed_canonicalEvent_enabled labels regular first
    have gap := certificate.section15_prescribed_canonical_initial_gap labels regular first rfl
    have split := regular.section15_canonicalWord_drop_event labels first
    simp only [first, List.drop_zero] at split
    have pastEq := regular.section15_canonicalWord_take_succ_event labels first
    simp only [first, List.take_zero, List.nil_append] at pastEq enabled gap
    rw [split, ← phaseEq]
    dsimp only [definition73HistoryWordFilter]
    rw [event.2.1]
    refine ⟨enabled, gap, ?_⟩
    rw [List.nil_append, ← pastEq]
    exact tail

/-- The original chronological gate and the new proved filter together
admit the actual original word without a source-membership premise. -/
theorem section15_prescribed_canonical_word_gate :
    definition73HistoryWordGate certificate.diameter_positive
      (section15PrescribedLineWordEnabled labels)
      (regular.strictPastCanonicalCollisionLineWord labels) [] 0 (query : ℝ)
      (fun line => initial (labels line)) :=
  ⟨(certificate.physicalQuery_canonicalCollisionWord_of_regularTrajectoryOn
      labels query regular).2.2,
    certificate.section15_prescribed_canonical_word_filter labels regular⟩

/-- The precise measurable branch contains the original initial tuple
and keeps the complete actual incoming query output of the old branch. -/
theorem section15_prescribed_canonical_word_source_output :
    let word := regular.strictPastCanonicalCollisionLineWord labels
    let branch := definition73HistoryWordBranch certificate.diameter_positive
      (section15PrescribedLineWordEnabled labels) word [] 0 (query : ℝ)
    (fun line => initial (labels line)) ∈ branch.source ∧
      branch (fun line => initial (labels line)) =
        definition73PhysicalLineClockMeasurableEquiv labels (query : ℝ)
          (certificate.trajectory query) := by
  constructor
  · rw [definition73HistoryWordBranch_source]
    exact certificate.section15_prescribed_canonical_word_gate labels regular
  · exact (certificate.physicalQuery_canonicalCollisionWord_of_regularTrajectoryOn
      labels query regular).2.1

end
end Boltzmann.HardSphere.ModifiedDynamicsCertificate
