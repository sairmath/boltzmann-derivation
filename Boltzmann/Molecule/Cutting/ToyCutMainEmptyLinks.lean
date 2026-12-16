module

public import Boltzmann.Molecule.Cutting.ToyCutMainExecution
public import Boltzmann.Molecule.Cutting.ToyCutExecutionEmptyLinks

/-!
# Empty-edge and link exclusion along actual macro-first execution

Each nonempty main action cuts its actual free macro, refines that branch,
and continues only on the saved outer fixed remainder. The original absence
of empty edges or links survives every emitted output and the final remainder.
Empty actions retain the current molecule. No conclusion is inferred from an
atom count, and these invariants do not assert the shapes or counts of outputs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

private theorem result_cast_fields (M : RawIncidence) {S T : Finset M.Atom}
    (h : S = T) (ht : M.ToyCutMainResult T = M.ToyCutMainResult S)
    (result : M.ToyCutMainResult S) :
    (ht.mpr result).outputs = result.outputs ∧
      (ht.mpr result).remainder = result.remainder := by
  subst T
  exact ⟨rfl, rfl⟩

/-- No empty edges occur in any actual main output or final remainder when
the actual input has none. -/
theorem toyCutMainActions_emptyEndEdges (M : RawIncidence) (hC : M.IsCMolecule)
    (S : Finset M.Atom) (data : MoleculeData) (hdata : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (ops : List (ToyMainAction M))
    (hsource : data.incidence.emptyEndEdges = ∅) :
    (∀ output ∈ (M.toyCutMainActions hC S data hdata stateMap ops).outputs,
      output.incidence.emptyEndEdges = ∅) ∧
      (M.toyCutMainActions hC S data hdata stateMap ops).remainder.incidence.emptyEndEdges = ∅ := by
  cases ops with
  | nil =>
      rw [toyCutMainActions]
      refine ⟨?_, hsource⟩
      intro output member
      exact False.elim (List.not_mem_nil member)
  | cons op rest =>
      by_cases hempty : op.atoms = ∅
      · have ih := M.toyCutMainActions_emptyEndEdges hC S data hdata stateMap rest hsource
        have hfold : rest.foldl (fun T op => T \ op.atoms) S =
            (op :: rest).foldl (fun T op => T \ op.atoms) S := by
          simp only [List.foldl_cons, hempty, Finset.sdiff_empty]
        rw [toyCutMainActions, dite_eq_left hempty]
        have hfields := result_cast_fields M hfold
          (congrArg M.ToyCutMainResult hfold.symm)
          (M.toyCutMainActions hC S data hdata stateMap rest)
        rw [hfields.1, hfields.2]
        exact ih
      · let A := M.toyCutStateSelection S stateMap op.atoms
        let innerCuts := op.refinement.dropLast.map (M.toyCutStateSelection S stateMap)
        have hinner := (data.toyCutOutput hdata A true).toyCutExecution_emptyEndEdges
          (data.toyCutOutput_wellFormed hdata A true)
          (innerCuts.map (data.toyCutFreeSelection hdata A))
          (data.toyCutOutput_emptyEndEdges hdata A true hsource)
        have hmacro : ∀ output ∈ (data.toyCutMacroExecution hdata A innerCuts).1,
            output.incidence.emptyEndEdges = ∅ := by
          intro output member
          simp only [MoleculeData.toyCutMacroExecution, List.mem_append,
            List.mem_singleton] at member
          rcases member with member | rfl
          · exact hinner.1 output member
          · exact hinner.2
        have hfixed := data.toyCutOutput_emptyEndEdges hdata A false hsource
        have ih := M.toyCutMainActions_emptyEndEdges hC (S \ op.atoms)
          (data.toyCutMacroExecution hdata A innerCuts).2
          (data.toyCutMacroExecution_wellFormed hdata A innerCuts).2
          (M.toyCutStateTransition S stateMap hC hdata op.atoms) rest hfixed
        rw [toyCutMainActions, dite_eq_right hempty]
        refine ⟨?_, ih.2⟩
        intro output member
        rcases List.mem_append.mp member with member | member
        · exact hmacro output member
        · exact ih.1 output member
termination_by ops.length

/-- Zero input links remain absent from every actual main output and its
final remainder, including all internal fixed remainders. -/
theorem toyCutMainActions_linkCount (M : RawIncidence) (hC : M.IsCMolecule)
    (S : Finset M.Atom) (data : MoleculeData) (hdata : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (ops : List (ToyMainAction M))
    (hsource : data.incidence.linkCount = 0) :
    (∀ output ∈ (M.toyCutMainActions hC S data hdata stateMap ops).outputs,
      output.incidence.linkCount = 0) ∧
      (M.toyCutMainActions hC S data hdata stateMap ops).remainder.incidence.linkCount = 0 := by
  cases ops with
  | nil =>
      rw [toyCutMainActions]
      refine ⟨?_, hsource⟩
      intro output member
      exact False.elim (List.not_mem_nil member)
  | cons op rest =>
      by_cases hempty : op.atoms = ∅
      · have ih := M.toyCutMainActions_linkCount hC S data hdata stateMap rest hsource
        have hfold : rest.foldl (fun T op => T \ op.atoms) S =
            (op :: rest).foldl (fun T op => T \ op.atoms) S := by
          simp only [List.foldl_cons, hempty, Finset.sdiff_empty]
        rw [toyCutMainActions, dite_eq_left hempty]
        have hfields := result_cast_fields M hfold
          (congrArg M.ToyCutMainResult hfold.symm)
          (M.toyCutMainActions hC S data hdata stateMap rest)
        rw [hfields.1, hfields.2]
        exact ih
      · let A := M.toyCutStateSelection S stateMap op.atoms
        let innerCuts := op.refinement.dropLast.map (M.toyCutStateSelection S stateMap)
        have hinner := (data.toyCutOutput hdata A true).toyCutExecution_linkCount
          (data.toyCutOutput_wellFormed hdata A true)
          (innerCuts.map (data.toyCutFreeSelection hdata A))
          (data.toyCutOutput_linkCount hdata A true hsource)
        have hmacro : ∀ output ∈ (data.toyCutMacroExecution hdata A innerCuts).1,
            output.incidence.linkCount = 0 := by
          intro output member
          simp only [MoleculeData.toyCutMacroExecution, List.mem_append,
            List.mem_singleton] at member
          rcases member with member | rfl
          · exact hinner.1 output member
          · exact hinner.2
        have hfixed := data.toyCutOutput_linkCount hdata A false hsource
        have ih := M.toyCutMainActions_linkCount hC (S \ op.atoms)
          (data.toyCutMacroExecution hdata A innerCuts).2
          (data.toyCutMacroExecution_wellFormed hdata A innerCuts).2
          (M.toyCutStateTransition S stateMap hC hdata op.atoms) rest hfixed
        rw [toyCutMainActions, dite_eq_right hempty]
        refine ⟨?_, ih.2⟩
        intro output member
        rcases List.mem_append.mp member with member | member
        · exact hmacro output member
        · exact ih.1 output member
termination_by ops.length

end
end Boltzmann.Molecule.RawIncidence
