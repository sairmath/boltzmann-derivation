module

public import Boltzmann.HardSphere.Section15CausalCanonicalWordGaps
public import Boltzmann.Molecule.Section15CausalWordGate

/-!
# The SAME actual canonical collision word satisfies the causal word gate

Source: arXiv:2408.07818v3, Definitions 3.7, 3.15 and 4.3,
and Appendix A, printed pages 27, 29--30, 35 and 187--188. A gate-only
induction runs over the exact `drop` suffix and `take` prefix of the
existing canonical actual-event word. Each next event is enabled, its
source and selected time come from its real incoming phase, and the
already constructed outgoing phase becomes the next incoming phase.
Every intervening gap is the proved cap-qualified actual physical gap.

The complete physical output is NOT proved again: the existing canonical
word output theorem is reused for THIS same word. The causal restriction
keeps that original map. No arbitrary word, phase trace, final gate,
source membership, cap invariant or realization is an extra premise.
Both size readings are retained. Empty histories, time zero and incoming
query-time collisions are included without exceptional-case assumptions.

This is pointwise coverage for a supplied finite regular causal certificate,
not AE existence, branch disjointness, a global flow or an error identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate
open Boltzmann.Molecule Set
open scoped NNReal
noncomputable section

variable {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
  {initial : Configuration d M.lineCount}
  (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
  (certificate : ModifiedDynamicsCertificate epsilon
    (section15CausalHistoryGoverning reading Lambda Gamma) initial)
  (labels : NormalizedLineLabeling M)
  {query : ℝ≥0} (regular : RegularTrajectoryOn epsilon certificate.trajectory query)

/-- The genuine outgoing state of a processed event admits the exact
remaining suffix, with its literal preceding original word as the past. -/
theorem section15_canonical_causal_suffix_gate (remaining : ℕ) :
    ∀ (index : Fin regular.strictPastCollisionCount)
      (_finish : index.val + 1 + remaining = regular.strictPastCollisionCount),
      section15CausalWordGate certificate.diameter_positive reading Lambda Gamma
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
    exact certificate.section15_canonical_terminal_gap reading Lambda Gamma labels regular index isLast
  | succ remaining induction =>
    intro index finish
    let next : Fin regular.strictPastCollisionCount := ⟨index.val + 1, by omega⟩
    have nextFinish : next.val + 1 + remaining = regular.strictPastCollisionCount := by
      dsimp only [next]
      omega
    have tail := induction next nextFinish
    have interval := regular.collisionFreeInterval_strictPast_adjacent index next rfl
    have phaseEq := certificate.strictPastOutgoingLinePhases_eq_nextIncoming
      labels regular index next rfl
    have event := certificate.strictPastLinePhases_actualUpdate labels regular next
    have gap := certificate.section15_canonical_adjacent_gap reading Lambda Gamma labels
      regular index next rfl
    rw [phaseEq] at gap
    change section15CausalWordGate certificate.diameter_positive reading Lambda Gamma
      ((regular.strictPastCanonicalCollisionLineWord labels).drop next.val)
      ((regular.strictPastCanonicalCollisionLineWord labels).take next.val)
      (regular.strictPastCollisionTime index : ℝ) (query : ℝ)
      (certificate.strictPastOutgoingLinePhases labels regular index)
    rw [regular.section15_canonicalWord_drop_event labels next, phaseEq]
    dsimp only [section15CausalWordGate]
    rw [event.2.1]
    refine ⟨certificate.section15_canonicalEvent_enabled reading Lambda Gamma regular labels next,
      event.1, NNReal.coe_le_coe.mpr interval.1.le,
      NNReal.coe_lt_coe.mpr (regular.strictPastCollisionTime_spec next).2, gap, ?_⟩
    rw [← regular.section15_canonicalWord_take_succ_event labels next]
    exact tail

/-- EVERY supplied actual regular causal certificate admits its existing
canonical word, starting from the original phase tuple and the empty past. -/
theorem section15_canonical_causal_word_gate :
    section15CausalWordGate certificate.diameter_positive reading Lambda Gamma
      (regular.strictPastCanonicalCollisionLineWord labels) [] 0 (query : ℝ)
      (fun line => initial (labels line)) := by
  by_cases empty : regular.strictPastCollisionCount = 0
  · have wordEmpty : regular.strictPastCanonicalCollisionLineWord labels = [] := by
      apply List.length_eq_zero_iff.mp
      rw [regular.strictPastCanonicalCollisionLineWord_length labels, empty]
    rw [wordEmpty]
    exact certificate.section15_canonical_empty_gap reading Lambda Gamma labels regular empty
  · let first : Fin regular.strictPastCollisionCount := ⟨0, Nat.pos_of_ne_zero empty⟩
    have finish : first.val + 1 + (regular.strictPastCollisionCount - 1) =
        regular.strictPastCollisionCount := by
      dsimp only [first]
      omega
    have tail := certificate.section15_canonical_causal_suffix_gate reading Lambda Gamma
      labels regular (regular.strictPastCollisionCount - 1) first finish
    have phaseEq := certificate.strictPastIncomingLinePhases_first_eq_initial labels regular first rfl
    have event := certificate.strictPastLinePhases_actualUpdate labels regular first
    have enabled := certificate.section15_canonicalEvent_enabled reading Lambda Gamma regular labels first
    have gap := certificate.section15_canonical_initial_gap reading Lambda Gamma labels regular first rfl
    have split := regular.section15_canonicalWord_drop_event labels first
    simp only [first, List.drop_zero] at split
    have pastEq := regular.section15_canonicalWord_take_succ_event labels first
    simp only [first, List.take_zero, List.nil_append] at pastEq enabled gap
    rw [split, ← phaseEq]
    dsimp only [section15CausalWordGate]
    rw [event.2.1]
    refine ⟨enabled, event.1, NNReal.zero_le_coe,
      NNReal.coe_lt_coe.mpr (regular.strictPastCollisionTime_spec first).2, gap, ?_⟩
    rw [List.nil_append, ← pastEq]
    exact tail

/-- The exact causal restricted branch contains the original initial
tuple and has the SAME actual incoming query output. The output equality
is reused from the existing canonical-word realization theorem. -/
theorem section15_canonical_causal_word_source_output :
    let word := regular.strictPastCanonicalCollisionLineWord labels
    let branch := section15CausalWordBranch certificate.diameter_positive reading Lambda Gamma
      word [] 0 (query : ℝ)
    (fun line => initial (labels line)) ∈ branch.source ∧
      branch (fun line => initial (labels line)) =
        definition73PhysicalLineClockMeasurableEquiv labels (query : ℝ)
          (certificate.trajectory query) := by
  constructor
  · rw [section15CausalWordBranch_source]
    exact certificate.section15_canonical_causal_word_gate reading Lambda Gamma labels regular
  · exact (certificate.physicalQuery_canonicalCollisionWord_of_regularTrajectoryOn
      labels query regular).2.1

end
end Boltzmann.HardSphere.ModifiedDynamicsCertificate
