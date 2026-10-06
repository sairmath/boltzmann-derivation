module

public import Boltzmann.Estimates.Prop1217ActualSparseWitnessCost
public import Boltzmann.Estimates.Prop1217FiniteMeasurableMaximum

/-!
# Measurable maximal bounded-slot actual goodness witnesses

Among the fixed k-slot codes, select a code whose occupied slots carry
valid original witnesses on distinct actual steps, maximizing the number
of selected steps. The empty code proves the valid family nonempty. All
validity events use the SAME actual tally history and are measurable.
The classifier uses only the already bounded polynomial^k code family.
A separate construction is needed to show it captures min(k, actual good).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- Number of occupied slots of a concrete actual witness code. -/
noncomputable def q1217SparseWitnessCount {M : RawIncidence} {T : M.proposition1217Tally} {k : ℕ}
    (code : q1217ActualSparseWitnessCode T k) : ℕ :=
  (Finset.univ.filter (fun slot => code slot ≠ none)).card

/-- No actual step is counted twice, and each selected literal witness is
valid at the actual physical state with the same generated cutting history. -/
def q1217SparseWitnessAdmissible {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) (T : M.proposition1217Tally) {k : ℕ}
    (code : q1217ActualSparseWitnessCode T k)
    (state : Definition73AllEdgeRealAssociatedVariables d M) : Prop :=
  (∀ i j step first second, code i = some (step, first) → code j = some (step, second) → i = j) ∧
    ∀ i step witness, code i = some (step, witness) →
      q1217GoodWitnessValid step.val.1 step.val.2
        (q1217_actual_tally_splittingData (q1217PhysicalStateData D state) T) witness

private noncomputable def codeEquiv (M : RawIncidence) (T : M.proposition1217Tally) (k : ℕ) :=
  Fintype.equivFin (q1217ActualSparseWitnessCode T k)

private noncomputable def score {M : RawIncidence} {d : ℕ} (D : M.SplittingData d)
    (T : M.proposition1217Tally) (k : ℕ) (index : Fin (Fintype.card (q1217ActualSparseWitnessCode T k)))
    (state : Definition73AllEdgeRealAssociatedVariables d M) : ℝ :=
  let code := (codeEquiv M T k).symm index
  if q1217SparseWitnessAdmissible D T code state then (q1217SparseWitnessCount code : ℝ) else -1

private theorem nonempty (M : RawIncidence) (T : M.proposition1217Tally) (k : ℕ) :
    (Finset.univ : Finset (Fin (Fintype.card (q1217ActualSparseWitnessCode T k)))).Nonempty :=
  ⟨codeEquiv M T k (fun _ => none), Finset.mem_univ _⟩

/-- A concrete fixed finite classifier maximizing the number of distinct
actual good steps with fully specified original valid witnesses. -/
noncomputable def q1217ActualSparseWitnessSplitting {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) (T : M.proposition1217Tally) (k : ℕ) :
    Splitting (Definition73AllEdgeRealAssociatedVariables d M) where
  numCases := Fintype.card (q1217ActualSparseWitnessCode T k)
  subCase := q1217FiniteMaximumCode Finset.univ (nonempty M T k) (score D T k)

/-- The decoded actual selected bounded-slot witness code. -/
noncomputable def q1217ActualSparseWitnessChoice {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) (T : M.proposition1217Tally) (k : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d M) : q1217ActualSparseWitnessCode T k :=
  (codeEquiv M T k).symm ((q1217ActualSparseWitnessSplitting D T k).subCase state)

/-- Every fixed sparse-code validity event is measurable, directly from
its finite list of actual original clause-witness events. -/
theorem q1217_sparse_witness_admissible_measurable {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) (T : M.proposition1217Tally) {k : ℕ}
    (code : q1217ActualSparseWitnessCode T k) :
    MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M |
      q1217SparseWitnessAdmissible D T code state} := by
  have events (step : T.steps.toFinset) (witness : q1217GoodWitness M) :=
    q1217_actual_good_witness_measurable D T step.val.1 step.val.2 witness
  unfold q1217SparseWitnessAdmissible
  measurability

/-- The actual bounded-slot maximizing classifier is measurable. -/
theorem q1217_actual_sparse_witness_splitting_measurable {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) (T : M.proposition1217Tally) (k : ℕ) :
    Measurable (q1217ActualSparseWitnessSplitting D T k).subCase := by
  apply q1217_finite_maximum_code_measurable Finset.univ (nonempty M T k) (score D T k)
  intro index
  exact Measurable.ite (q1217_sparse_witness_admissible_measurable D T ((codeEquiv M T k).symm index))
    measurable_const measurable_const

/-- Actual finite optimization returns a valid distinct-step code and
at least as many witnessed steps as every other valid k-slot code. -/
theorem q1217_actual_sparse_witness_choice_spec {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) (T : M.proposition1217Tally) (k : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    q1217SparseWitnessAdmissible D T (q1217ActualSparseWitnessChoice D T k state) state ∧
      ∀ other : q1217ActualSparseWitnessCode T k, q1217SparseWitnessAdmissible D T other state →
        q1217SparseWitnessCount other ≤ q1217SparseWitnessCount (q1217ActualSparseWitnessChoice D T k state) := by
  let selected := q1217ActualSparseWitnessChoice D T k state
  have maximal := (q1217_finite_maximum_code_spec Finset.univ (nonempty M T k) (score D T k) state).2
  have bound (other : q1217ActualSparseWitnessCode T k) :
      (if q1217SparseWitnessAdmissible D T other state then (q1217SparseWitnessCount other : ℝ) else -1) ≤
      if q1217SparseWitnessAdmissible D T selected state then (q1217SparseWitnessCount selected : ℝ) else -1 := by
    simpa only [score, Equiv.symm_apply_apply, selected, q1217ActualSparseWitnessChoice,
      q1217ActualSparseWitnessSplitting] using maximal (codeEquiv M T k other) (Finset.mem_univ _)
  have emptyValid : q1217SparseWitnessAdmissible D T (fun _ : Fin k => none) state := by
    constructor
    · intro i j step first second impossible
      cases impossible
    · intro i step witness impossible
      cases impossible
  have valid : q1217SparseWitnessAdmissible D T selected state := by
    by_contra invalid
    have emptyBound := bound (fun _ => none)
    simp only [emptyValid, invalid, ↓reduceIte] at emptyBound
    have nonnegative : (0 : ℝ) ≤ (q1217SparseWitnessCount (T := T) (fun _ : Fin k => none) : ℝ) := Nat.cast_nonneg _
    linarith
  refine ⟨valid, ?_⟩
  intro other otherValid
  have comparison := bound other
  simp only [valid, otherValid, ↓reduceIte] at comparison
  exact_mod_cast comparison

/-- The concrete sparse classifier obeys the polynomial-to-k family cost
already proved from actual step, atom and port counts. -/
theorem q1217_actual_sparse_witness_splitting_cost {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) (T : M.proposition1217Tally) (k : ℕ) :
    (q1217ActualSparseWitnessSplitting D T k).numCases ≤
      (T.start.card * (30 * M.atomCount ^ 3 * M.portCount ^ 3) + 1) ^ k :=
  q1217_actual_sparse_witness_code_cost T k

end Boltzmann.HardSphere
