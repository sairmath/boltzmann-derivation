module

public import Boltzmann.Estimates.Prop1217ActualGoodWitness
public import Boltzmann.Estimates.Prop1217FiniteMeasurableWitness

/-!
# Actual measurable cells with one uniform original goodness witness

Apply the finite optional-witness selector to the literal original clause
witnesses and SAME actual tally history. A present cell fixes one clause,
its atom/port identities and all original physical inequalities throughout
the cell. Absence means the original piece is not good. This closes the
pointwise-versus-uniform-witness gap for one specified actual step.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

private def predicate {M : RawIncidence} {d : ℕ} (D : M.SplittingData d)
    (T : M.proposition1217Tally) (S A : Finset M.Atom)
    (state : Definition73AllEdgeRealAssociatedVariables d M) (witness : q1217GoodWitness M) : Prop :=
  q1217GoodWitnessValid S A (q1217_actual_tally_splittingData (q1217PhysicalStateData D state) T) witness

/-- A concrete measurable classifier selecting one original fixed
witness or absence, without changing physical metadata or actual history. -/
noncomputable def q1217ActualWitnessSplitting {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) (T : M.proposition1217Tally) (S A : Finset M.Atom) :
    Splitting (Definition73AllEdgeRealAssociatedVariables d M) where
  numCases := Fintype.card (Option (q1217GoodWitness M))
  subCase := q1217FiniteWitnessCode (predicate D T S A)

/-- All literal original witness events are measurable, so the actual
finite classifier is measurably constructed. -/
theorem q1217_actual_witness_splitting_measurable {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) (T : M.proposition1217Tally) (S A : Finset M.Atom) :
    Measurable (q1217ActualWitnessSplitting D T S A).subCase :=
  q1217_finite_witness_code_measurable (predicate D T S A)
    (q1217_actual_good_witness_measurable D T S A)

/-- The whole cell has the SAME specified original clause witness;
an absent code means original goodness fails throughout that cell. -/
theorem q1217_actual_witness_splitting_part_spec {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) (T : M.proposition1217Tally) (S A : Finset M.Atom)
    (code : Fin (q1217ActualWitnessSplitting D T S A).numCases)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (part : (q1217ActualWitnessSplitting D T S A).Part code state) :
    match (Fintype.equivFin (Option (q1217GoodWitness M))).symm code with
    | none => ¬ M.IsGoodPiece S A (q1217_actual_tally_splittingData (q1217PhysicalStateData D state) T)
    | some witness => q1217GoodWitnessValid S A
      (q1217_actual_tally_splittingData (q1217PhysicalStateData D state) T) witness := by
  have specification := q1217_finite_witness_choice_spec (predicate D T S A) state
  have same : q1217FiniteWitnessChoice (predicate D T S A) state =
      (Fintype.equivFin (Option (q1217GoodWitness M))).symm code := congrArg _ part
  rw [same] at specification
  cases choice : (Fintype.equivFin (Option (q1217GoodWitness M))).symm code with
  | none =>
      rw [choice] at specification
      intro good
      obtain ⟨witness, valid⟩ := q1217_good_exists_witness S A _ good
      exact specification witness valid
  | some witness =>
      rw [choice] at specification
      exact specification

/-- If one state of a cell is good, the SAME genuine original witness
works at every state of that cell, with all actual physical fields intact. -/
theorem q1217_actual_witness_splitting_uniform {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) (T : M.proposition1217Tally) (S A : Finset M.Atom)
    (code : Fin (q1217ActualWitnessSplitting D T S A).numCases)
    (reference : Definition73AllEdgeRealAssociatedVariables d M)
    (referencePart : (q1217ActualWitnessSplitting D T S A).Part code reference)
    (good : M.IsGoodPiece S A (q1217_actual_tally_splittingData (q1217PhysicalStateData D reference) T)) :
    ∃ witness : q1217GoodWitness M,
      ∀ state, (q1217ActualWitnessSplitting D T S A).Part code state →
        q1217GoodWitnessValid S A
          (q1217_actual_tally_splittingData (q1217PhysicalStateData D state) T) witness := by
  have specification := q1217_actual_witness_splitting_part_spec D T S A code reference referencePart
  cases choice : (Fintype.equivFin (Option (q1217GoodWitness M))).symm code with
  | none =>
      rw [choice] at specification
      exact False.elim (specification good)
  | some witness =>
      refine ⟨witness, ?_⟩
      intro state part
      have selected := q1217_actual_witness_splitting_part_spec D T S A code state part
      rwa [choice] at selected

end Boltzmann.HardSphere
