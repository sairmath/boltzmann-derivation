module

public import Boltzmann.Estimates.Prop1217ActualSparseWitnessCoverage

/-!
# Uniform actual original witnesses on bounded-cost sparse cells

Decode a sparse classifier cell once. Every occupied slot then names one
fixed actual step and one fixed original clause witness, valid throughout
the whole cell with SAME tally history. Distinctness prevents double
counting. Its occupied count dominates min(k, actual goodCount) at every
cell state, so the quantitative selection has genuine support-wide meaning.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- A cell's decoded witness code is admissible at every state of that
cell, including literal step distinctness and actual physical witnesses. -/
theorem q1217_actual_sparse_witness_part_admissible {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) (T : M.proposition1217Tally) (k : ℕ)
    (index : Fin (q1217ActualSparseWitnessSplitting D T k).numCases)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (part : (q1217ActualSparseWitnessSplitting D T k).Part index state) :
    q1217SparseWitnessAdmissible D T
      ((Fintype.equivFin (q1217ActualSparseWitnessCode T k)).symm index) state := by
  have valid := (q1217_actual_sparse_witness_choice_spec D T k state).1
  have same : q1217ActualSparseWitnessChoice D T k state =
      (Fintype.equivFin (q1217ActualSparseWitnessCode T k)).symm index := congrArg _ part
  rwa [same] at valid

/-- Each occupied cell slot carries ONE specified original witness that
works for every state in the entire actual classifier cell. -/
theorem q1217_actual_sparse_witness_cell_uniform {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) (T : M.proposition1217Tally) (k : ℕ)
    (index : Fin (q1217ActualSparseWitnessSplitting D T k).numCases)
    (slot : Fin k) (step : T.steps.toFinset) (witness : q1217GoodWitness M)
    (selected : ((Fintype.equivFin (q1217ActualSparseWitnessCode T k)).symm index) slot =
      some (step, witness)) :
    ∀ state, (q1217ActualSparseWitnessSplitting D T k).Part index state →
      q1217GoodWitnessValid step.val.1 step.val.2
        (q1217_actual_tally_splittingData (q1217PhysicalStateData D state) T) witness := by
  intro state part
  exact (q1217_actual_sparse_witness_part_admissible D T k index state part).2 slot step witness selected

/-- The SAME decoded cell count captures the first k actual good steps
at every cell state, with an automatic upper bound of k occupied slots. -/
theorem q1217_actual_sparse_witness_part_coverage {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) (T : M.proposition1217Tally) (k : ℕ)
    (index : Fin (q1217ActualSparseWitnessSplitting D T k).numCases)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (part : (q1217ActualSparseWitnessSplitting D T k).Part index state) :
    min k (T.goodCount (q1217_actual_tally_splittingData (q1217PhysicalStateData D state) T)) ≤
      q1217SparseWitnessCount ((Fintype.equivFin (q1217ActualSparseWitnessCode T k)).symm index) ∧
      q1217SparseWitnessCount ((Fintype.equivFin (q1217ActualSparseWitnessCode T k)).symm index) ≤ k := by
  have coverage := q1217_actual_sparse_witness_choice_coverage D T k state
  have same : q1217ActualSparseWitnessChoice D T k state =
      (Fintype.equivFin (q1217ActualSparseWitnessCode T k)).symm index := congrArg _ part
  rwa [same] at coverage

end Boltzmann.HardSphere
