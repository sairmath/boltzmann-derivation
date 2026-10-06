module

public import Boltzmann.Estimates.Prop1217ActualSparseWitnessCells

/-!
# Exact coverage of an unfilled actual sparse witness cell

An admissible code names distinct actual good steps, so its occupied count
cannot exceed the good count of that same physical datum. The existing
maximizing classifier therefore counts exactly min(k, actual goodCount).
Below capacity its fixed code covers every good step throughout its cell.
No rho budget, stopping estimate, or complete operation word is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private def actualGoodSteps {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) (T : M.proposition1217Tally)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    Finset (Finset M.Atom × Finset M.Atom) :=
  T.steps.toFinset.filter fun sa => M.IsGoodPiece sa.1 sa.2
    (q1217_actual_tally_splittingData (q1217PhysicalStateData D state) T)

private theorem actualGoodSteps_card {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) (T : M.proposition1217Tally)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    (actualGoodSteps D T state).card = T.goodCount
      (q1217_actual_tally_splittingData (q1217PhysicalStateData D state) T) := by
  let nativeD := q1217_actual_tally_splittingData (q1217PhysicalStateData D state) T
  have same : actualGoodSteps D T state =
      (T.steps.filter (fun sa => decide (M.IsGoodPiece sa.1 sa.2 nativeD))).toFinset := by
    ext sa
    simp only [actualGoodSteps, nativeD, Finset.mem_filter, List.mem_toFinset,
      List.mem_filter, decide_eq_true_eq]
  rw [same, List.toFinset_card_of_nodup
    (T.toproposition1217Run.steps_nodup.filter (fun sa => decide
      (M.IsGoodPiece sa.1 sa.2 nativeD))), ← List.countP_eq_length_filter]
  rfl

private theorem selected_actual_good_steps {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) (T : M.proposition1217Tally) {k : ℕ}
    (code : q1217ActualSparseWitnessCode T k)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (admissible : q1217SparseWitnessAdmissible D T code state) :
    ∃ selected : Finset (Finset M.Atom × Finset M.Atom),
      selected.card = q1217SparseWitnessCount code ∧
      selected ⊆ actualGoodSteps D T state ∧
      ∀ sa ∈ selected, ∃ (slot : Fin k) (step : T.steps.toFinset)
        (witness : q1217GoodWitness M), code slot = some (step, witness) ∧ step.val = sa := by
  let occupied := Finset.univ.filter (fun slot : Fin k => code slot ≠ none)
  have hasWitness (slot : occupied) :
      ∃ (step : T.steps.toFinset) (witness : q1217GoodWitness M),
        code slot.val = some (step, witness) := by
    have present : code slot.val ≠ none := (Finset.mem_filter.mp slot.property).2
    cases value : code slot.val with
    | none => exact (present value).elim
    | some pair => exact ⟨pair.1, pair.2, rfl⟩
  choose step witness selectedSlot using hasWitness
  let selectedStep : occupied → (Finset M.Atom × Finset M.Atom) :=
    fun slot => (step slot).val
  have injective : Function.Injective selectedStep := by
    intro first second same
    have sameStep : step first = step second := Subtype.ext same
    apply Subtype.ext
    apply admissible.1 first.val second.val (step first) (witness first) (witness second)
      (selectedSlot first)
    rw [sameStep]
    exact selectedSlot second
  let selected := occupied.attach.image selectedStep
  have cardinality : selected.card = occupied.card := by
    rw [Finset.card_image_of_injective _ injective, Finset.card_attach]
  refine ⟨selected, cardinality, ?_, ?_⟩
  · intro sa member
    obtain ⟨slot, _inside, rfl⟩ := Finset.mem_image.mp member
    apply Finset.mem_filter.mpr
    exact ⟨(step slot).property, q1217_good_of_witness _ _ _ (witness slot)
      (admissible.2 slot.val (step slot) (witness slot) (selectedSlot slot))⟩
  · intro sa member
    obtain ⟨slot, _inside, same⟩ := Finset.mem_image.mp member
    exact ⟨slot.val, step slot, witness slot, selectedSlot slot, same⟩

/-- Occupied slots inject into the actual good-step set of the SAME datum.
Only admissibility of the concrete code is required. -/
theorem q1217_sparse_witness_count_le_actual_good {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) (T : M.proposition1217Tally) {k : ℕ}
    (code : q1217ActualSparseWitnessCode T k)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (admissible : q1217SparseWitnessAdmissible D T code state) :
    q1217SparseWitnessCount code ≤ T.goodCount
      (q1217_actual_tally_splittingData (q1217PhysicalStateData D state) T) := by
  obtain ⟨selected, cardinality, subset, _witnesses⟩ :=
    selected_actual_good_steps D T code state admissible
  rw [← cardinality, ← actualGoodSteps_card D T state]
  exact Finset.card_le_card subset

/-- The published maximizing classifier has exact truncated coverage on
every state of its actual cell. No desired coverage bound is an input. -/
theorem q1217_actual_sparse_witness_part_count_eq_min {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) (T : M.proposition1217Tally) (k : ℕ)
    (index : Fin (q1217ActualSparseWitnessSplitting D T k).numCases)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (part : (q1217ActualSparseWitnessSplitting D T k).Part index state) :
    q1217SparseWitnessCount ((Fintype.equivFin (q1217ActualSparseWitnessCode T k)).symm index) =
      min k (T.goodCount (q1217_actual_tally_splittingData (q1217PhysicalStateData D state) T)) := by
  have coverage := q1217_actual_sparse_witness_part_coverage D T k index state part
  have belowGood := q1217_sparse_witness_count_le_actual_good D T
    ((Fintype.equivFin (q1217ActualSparseWitnessCode T k)).symm index) state
    (q1217_actual_sparse_witness_part_admissible D T k index state part)
  exact le_antisymm (le_min coverage.2 belowGood) coverage.1

/-- On an unfilled whole cell, raw good count equals the fixed decoded
count, and every actual good step occurs in that very code. The existing
cell-uniform witness API supplies its same witness at every cell state. -/
theorem q1217_actual_sparse_witness_unfilled_cell_coverage {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) (T : M.proposition1217Tally) (k : ℕ)
    (index : Fin (q1217ActualSparseWitnessSplitting D T k).numCases)
    (unfilled : q1217SparseWitnessCount
      ((Fintype.equivFin (q1217ActualSparseWitnessCode T k)).symm index) < k) :
    ∀ state : Definition73AllEdgeRealAssociatedVariables d M,
      (q1217ActualSparseWitnessSplitting D T k).Part index state →
      T.goodCount (q1217_actual_tally_splittingData (q1217PhysicalStateData D state) T) =
        q1217SparseWitnessCount ((Fintype.equivFin (q1217ActualSparseWitnessCode T k)).symm index) ∧
      ∀ sa ∈ T.steps,
        M.IsGoodPiece sa.1 sa.2
          (q1217_actual_tally_splittingData (q1217PhysicalStateData D state) T) →
        ∃ (slot : Fin k) (step : T.steps.toFinset) (witness : q1217GoodWitness M),
          ((Fintype.equivFin (q1217ActualSparseWitnessCode T k)).symm index) slot =
            some (step, witness) ∧ step.val = sa := by
  intro state part
  let code := (Fintype.equivFin (q1217ActualSparseWitnessCode T k)).symm index
  have exactCount := q1217_actual_sparse_witness_part_count_eq_min D T k index state part
  have belowCapacity : T.goodCount
      (q1217_actual_tally_splittingData (q1217PhysicalStateData D state) T) < k := by
    by_contra large
    have filled : q1217SparseWitnessCount code = k := by
      simpa only [min_eq_left (Nat.le_of_not_lt large)] using exactCount
    exact (Nat.ne_of_lt unfilled) filled
  have same : T.goodCount
      (q1217_actual_tally_splittingData (q1217PhysicalStateData D state) T) =
      q1217SparseWitnessCount code := by
    simpa only [min_eq_right belowCapacity.le] using exactCount.symm
  obtain ⟨selected, cardinality, subset, witnesses⟩ := selected_actual_good_steps D T code state
    (q1217_actual_sparse_witness_part_admissible D T k index state part)
  have allSelected : selected = actualGoodSteps D T state := by
    apply Finset.eq_of_subset_of_card_le subset
    rw [actualGoodSteps_card, cardinality]
    exact same.le
  refine ⟨same, ?_⟩
  intro sa member good
  have inGood : sa ∈ actualGoodSteps D T state :=
    Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr member, good⟩
  rw [← allSelected] at inGood
  exact witnesses sa inGood

end
end Boltzmann.HardSphere
