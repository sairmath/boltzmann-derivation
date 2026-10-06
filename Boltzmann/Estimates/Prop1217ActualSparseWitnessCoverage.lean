module

public import Boltzmann.Estimates.Prop1217ActualSparseWitnessRealization

/-!
# Actual sparse witnesses capture the first k genuine good steps

Take the first k good steps of the SAME literal tally list. The run laws
prove that these step identities are distinct, and the original predicate
gives actual finite witnesses for each. The proved sparse realization and
finite maximum then yield at least min(k, actual goodCount) valid distinct
witnesses, while the slot count is automatically at most k.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- Source construction from the literal actual good-step list realizes
min(k, actual goodCount) genuine original witnesses in k slots. -/
theorem q1217_actual_sparse_witness_good_coverage {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) (T : M.proposition1217Tally) (k : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    ∃ code : q1217ActualSparseWitnessCode T k, q1217SparseWitnessAdmissible D T code state ∧
      min k (T.goodCount (q1217_actual_tally_splittingData (q1217PhysicalStateData D state) T)) ≤
        q1217SparseWitnessCount code := by
  let nativeD := q1217_actual_tally_splittingData (q1217PhysicalStateData D state) T
  let isGood := fun sa : Finset M.Atom × Finset M.Atom => decide (M.IsGoodPiece sa.1 sa.2 nativeD)
  let chosenList := (T.steps.filter isGood).take k
  let selected := chosenList.toFinset
  have member (step : selected) : step.val ∈ T.steps ∧ M.IsGoodPiece step.val.1 step.val.2 nativeD := by
    have original := List.mem_of_mem_take (List.mem_toFinset.mp step.property)
    obtain ⟨inSteps, good⟩ := List.mem_filter.mp original
    exact ⟨inSteps, of_decide_eq_true good⟩
  let embedding : selected ↪ T.steps.toFinset :=
    ⟨fun step => ⟨step.val, List.mem_toFinset.mpr (member step).1⟩,
      fun first second same => Subtype.ext (congrArg (fun step : T.steps.toFinset => step.val) same)⟩
  let chosen := selected.attach.map embedding
  have count : chosen.card = min k (T.goodCount nativeD) := by
    rw [Finset.card_map, Finset.card_attach]
    change chosenList.toFinset.card = _
    rw [List.toFinset_card_of_nodup (T.toproposition1217Run.steps_nodup.filter isGood).take]
    rw [List.length_take, ← List.countP_eq_length_filter]
    rfl
  have fits : chosen.card ≤ k := by rw [count]; exact Nat.min_le_left _ _
  have good : ∀ step ∈ chosen, M.IsGoodPiece step.val.1 step.val.2 nativeD := by
    intro step present
    obtain ⟨original, _inside, rfl⟩ := Finset.mem_map.mp present
    exact (member original).2
  obtain ⟨code, valid, bound⟩ := q1217_actual_sparse_witness_realization D T k state chosen fits good
  exact ⟨code, valid, count ▸ bound⟩

/-- The actual measurable maximum contains enough genuine original
witnesses and never uses more occupied slots than its chosen budget. -/
theorem q1217_actual_sparse_witness_choice_coverage {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) (T : M.proposition1217Tally) (k : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    min k (T.goodCount (q1217_actual_tally_splittingData (q1217PhysicalStateData D state) T)) ≤
      q1217SparseWitnessCount (q1217ActualSparseWitnessChoice D T k state) ∧
      q1217SparseWitnessCount (q1217ActualSparseWitnessChoice D T k state) ≤ k := by
  obtain ⟨code, valid, count⟩ := q1217_actual_sparse_witness_good_coverage D T k state
  have maximal := (q1217_actual_sparse_witness_choice_spec D T k state).2 code valid
  refine ⟨count.trans maximal, ?_⟩
  unfold q1217SparseWitnessCount
  simpa only [Finset.card_univ, Fintype.card_fin] using
    Finset.card_filter_le (Finset.univ : Finset (Fin k))
      (fun slot => q1217ActualSparseWitnessChoice D T k state slot ≠ none)

end Boltzmann.HardSphere
