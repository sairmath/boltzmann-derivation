module

public import Boltzmann.Molecule.Cutting.ToyCutExecutionReaders
public import Boltzmann.Molecule.Cutting.ToyCutMainExecution

/-!
# Common-source readers on the existing actual main execution

The reader decoration follows the same main action list, current original-atom
map, actual macro outputs, and saved outer fixed remainder. Empty bookkeeping
actions preserve the current reader. Every reader has the same source domain.
Forgetting the decoration recovers the exact existing output list and final
molecule. This construction does not assert output goodness or a count bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

/-- Attach literal composed readers to the existing actual main actions.
The actual state map and well-formedness used in recursion are unchanged. -/
def toyCutMainActionsReaders (M : RawIncidence) (hC : M.IsCMolecule)
    (S : Finset M.Atom) (data : MoleculeData) (hdata : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (ops : List (ToyMainAction M)) (source : RawIncidence) (d : ℕ)
    (currentReader : Definition73AllEdgeRealAssociatedVariables d source →
      Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    List (ToyCutReadOutput source d) × ToyCutReadOutput source d :=
  match ops with
  | [] => ([], ⟨data, currentReader⟩)
  | op :: rest =>
      if op.atoms = ∅ then
        M.toyCutMainActionsReaders hC S data hdata stateMap rest source d currentReader
      else
        let A := M.toyCutStateSelection S stateMap op.atoms
        let innerCuts := op.refinement.dropLast.map (M.toyCutStateSelection S stateMap)
        let branch := data.toyCutMacroExecution hdata A innerCuts
        let branchWF := data.toyCutMacroExecution_wellFormed hdata A innerCuts
        let branchReaders := data.toyCutMacroExecutionReaders hdata A innerCuts
          source d currentReader
        let nextMap := M.toyCutStateTransition S stateMap hC hdata op.atoms
        let later := M.toyCutMainActionsReaders hC (S \ op.atoms) branch.2 branchWF.2
          nextMap rest source d branchReaders.2.2
        (branchReaders.1 ++ later.1, later.2)
termination_by ops.length

private theorem result_cast_fields (M : RawIncidence) {S T : Finset M.Atom}
    (h : S = T) (ht : M.ToyCutMainResult T = M.ToyCutMainResult S)
    (result : M.ToyCutMainResult S) :
    (ht.mpr result).outputs = result.outputs ∧
      (ht.mpr result).remainder = result.remainder := by
  subst T
  exact ⟨rfl, rfl⟩

/-- Forgetting the common-source readers gives the complete existing
main output list in exactly its order and the same final actual molecule. -/
theorem toyCutMainActionsReaders_forget (M : RawIncidence) (hC : M.IsCMolecule)
    (S : Finset M.Atom) (data : MoleculeData) (hdata : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (ops : List (ToyMainAction M)) (source : RawIncidence) (d : ℕ)
    (currentReader : Definition73AllEdgeRealAssociatedVariables d source →
      Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    ((M.toyCutMainActionsReaders hC S data hdata stateMap ops source d currentReader).1.map
        Sigma.fst,
      (M.toyCutMainActionsReaders hC S data hdata stateMap ops source d currentReader).2.1) =
      ((M.toyCutMainActions hC S data hdata stateMap ops).outputs,
        (M.toyCutMainActions hC S data hdata stateMap ops).remainder) := by
  cases ops with
  | nil =>
      simp only [toyCutMainActionsReaders, toyCutMainActions, List.map_nil]
  | cons op rest =>
      by_cases hempty : op.atoms = ∅
      · have ih := M.toyCutMainActionsReaders_forget hC S data hdata stateMap rest
          source d currentReader
        have hfold : rest.foldl (fun T op => T \ op.atoms) S =
            (op :: rest).foldl (fun T op => T \ op.atoms) S := by
          simp only [List.foldl_cons, hempty, Finset.sdiff_empty]
        rw [toyCutMainActionsReaders, ite_eq_left hempty, toyCutMainActions, dite_eq_left hempty]
        have hfields := result_cast_fields M hfold
          (congrArg M.ToyCutMainResult hfold.symm)
          (M.toyCutMainActions hC S data hdata stateMap rest)
        rw [hfields.1, hfields.2]
        exact ih
      · let A := M.toyCutStateSelection S stateMap op.atoms
        let innerCuts := op.refinement.dropLast.map (M.toyCutStateSelection S stateMap)
        let branchReaders := data.toyCutMacroExecutionReaders hdata A innerCuts
          source d currentReader
        have ih := M.toyCutMainActionsReaders_forget hC (S \ op.atoms)
          (data.toyCutMacroExecution hdata A innerCuts).2
          (data.toyCutMacroExecution_wellFormed hdata A innerCuts).2
          (M.toyCutStateTransition S stateMap hC hdata op.atoms) rest source d
          branchReaders.2.2
        have hb := data.toyCutMacroExecutionReaders_forget hdata A innerCuts
          source d currentReader
        have hiOutputs := congrArg (fun result : List MoleculeData × MoleculeData => result.1) ih
        have hiFinal := congrArg (fun result : List MoleculeData × MoleculeData => result.2) ih
        have hbOutputs := congrArg (fun result : List MoleculeData × MoleculeData => result.1) hb
        rw [toyCutMainActionsReaders, ite_eq_right hempty, toyCutMainActions, dite_eq_right hempty]
        simp only [List.map_append]
        exact Prod.ext (congrArg₂ List.append hbOutputs hiOutputs) hiFinal
termination_by ops.length

end
end Boltzmann.Molecule.RawIncidence
