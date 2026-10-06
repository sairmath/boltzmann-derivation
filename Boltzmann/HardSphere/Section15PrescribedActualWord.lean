module

public import Boltzmann.Molecule.Section15PrescribedReplayReconciliation
public import Boltzmann.HardSphere.Section15CausalCollisionCaps
public import Boltzmann.HardSphere.Section5PrescribedReplaySubmolecule

/-!
# A genuine prescribed certificate has a successful original finite replay

Every actual collision satisfies the certificate's computed history gate.
The existing chronological-prefix identity reads that SAME strict history
as the preceding physical word. At the final strict event its accepted
prefix and actual next-atom witness construct success for the whole word;
the empty word is handled literally. No word-acceptance premise is added.
The established relational-replay cardinality law then bounds the actual
strict collision count by the original atom carrier.

Regularity of the queried horizon remains explicit for an arbitrary
certificate; the constructed finite selector already supplies it. Neither
an associated reduction nor the geometric Definition-3.17 oracle is
assumed or concluded by this finite-history computation.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate
open Classical Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
  {initial : Configuration d data.incidence.lineCount}
  (labels : NormalizedLineLabeling data.incidence)
  (certificate : ModifiedDynamicsCertificate epsilon
    (section15PrescribedHistoryGoverning labels) initial)
  {query : ℝ≥0} (regular : RegularTrajectoryOn epsilon certificate.trajectory query)

/-- The actual event's gate is evaluated on precisely its preceding word,
including repeated pairs and zero-time events, with no outgoing endpoint. -/
theorem section15_prescribed_actual_word_prefix_gate
    (index : Fin regular.strictPastCollisionCount) :
    ∃ completed : AtomSubmolecule data,
      section15PrescribedWordState labels
        (regular.section15PrescribedPhysicalWord.take index.val) = some completed ∧
      MoleculePrescribedGate data labels completed
        (distinctParticlePair (regular.strictPastCollisionOrderedPair index).1.1
          (regular.strictPastCollisionOrderedPair index).1.2
          (regular.strictPastCollisionOrderedPair index).2) := by
  let earlier := regular.mono (regular.strictPastCollisionTime_spec index).2.le
  have enabled := (certificate.exists_collisionAtPair_iff
    (regular.strictPastCollisionTime index) (regular.strictPastCollisionOrderedPair index).2).mp
      (regular.strictPastCollisionOrderedPair_collision index)
  have matched := (section15PrescribedHistoryGoverning_regular_iff labels earlier
    (certificate.history (regular.strictPastCollisionTime index)) rfl _).mp enabled.2
  change ∃ completed, section15PrescribedWordState labels
    earlier.section15PrescribedPhysicalWord = some completed ∧ _ at matched
  unfold RegularTrajectoryOn.section15PrescribedPhysicalWord at matched ⊢
  rw [show earlier.strictPastCollisionOrderedPairs = regular.strictPastCollisionOrderedPairs.take index.val
    from regular.section15_strictHistory_at_event_eq_take index, List.map_take] at matched
  exact matched

/-- Every finite actual strict word succeeds in the original matcher.
The last collision supplies its prefix witness; no separate acceptance,
assembled source or associated reduction is required. -/
theorem section15_prescribed_actual_word_success (wf : data.WellFormed) :
    ∃ completed : AtomSubmolecule data,
      section15PrescribedWordState labels regular.section15PrescribedPhysicalWord = some completed := by
  let word := regular.section15PrescribedPhysicalWord
  have length : word.length = regular.strictPastCollisionCount :=
    regular.section5DistinctCollisionWord_length
  by_cases empty : regular.strictPastCollisionCount = 0
  · have wordEmpty : word = [] := List.length_eq_zero_iff.mp (length.trans empty)
    exact ⟨∅, by change section15PrescribedWordState labels word = _; rw [wordEmpty]; rfl⟩
  · let index : Fin regular.strictPastCollisionCount :=
      ⟨regular.strictPastCollisionCount - 1, by omega⟩
    have bound : index.val < word.length := by rw [length]; exact index.isLt
    obtain ⟨completed, success, atom, ready, intersects⟩ :=
      certificate.section15_prescribed_actual_word_prefix_gate labels regular index
    have letter : word[index.val] = distinctParticlePair
        (regular.strictPastCollisionOrderedPair index).1.1
        (regular.strictPastCollisionOrderedPair index).1.2
        (regular.strictPastCollisionOrderedPair index).2 := by
      simp only [word, RegularTrajectoryOn.section15PrescribedPhysicalWord,
        RegularTrajectoryOn.strictPastCollisionOrderedPairs, List.getElem_map, List.getElem_ofFn]
    have whole : word.take (index.val + 1) = word := by
      rw [show index.val + 1 = word.length by dsimp [index]; omega]
      exact List.take_length
    rw [List.take_succ_eq_append_getElem bound] at whole
    refine ⟨insert atom completed, ?_⟩
    change section15PrescribedWordState labels word = _
    rw [← whole, section15PrescribedWordState, section15PrescribedWordConsume_append]
    change section15PrescribedWordConsume labels ∅ (word.take index.val) = some completed at success
    rw [success]
    change section15PrescribedWordConsume labels completed [word[index.val]] = _
    rw [letter, section15PrescribedWordConsume_cons_enabled labels wf completed _ [] atom ready intersects]
    rfl

/-- Existing replay cardinality applies to the actual certificate's word;
the completed ambient subset and its exact cardinality are constructed. -/
theorem section15_prescribed_actual_replay_card (wf : data.WellFormed) :
    ∃ completed : AtomSubmolecule data,
      regular.Section5ReplaysTo labels completed ∧
      completed.card = regular.strictPastCollisionCount := by
  obtain ⟨completed, success⟩ := certificate.section15_prescribed_actual_word_success labels regular wf
  have replay : regular.Section5ReplaysTo labels completed :=
    (section15PrescribedWordConsume_eq_some_iff_replay wf labels ∅ completed
      regular.section5DistinctCollisionWord).mp success
  exact ⟨completed, replay, RegularTrajectoryOn.section5ReplaysTo_card replay⟩

/-- Actual strict collisions cannot outnumber the original ambient atoms.
This uses the constructed replay, not an assumed reduction or catalogue. -/
theorem section15_prescribed_actual_collisionCount_le (wf : data.WellFormed) :
    regular.strictPastCollisionCount ≤ Fintype.card data.incidence.Atom := by
  obtain ⟨completed, _replay, count⟩ := certificate.section15_prescribed_actual_replay_card labels regular wf
  rw [← count]
  exact Finset.card_le_univ completed

end
end Boltzmann.HardSphere.ModifiedDynamicsCertificate
