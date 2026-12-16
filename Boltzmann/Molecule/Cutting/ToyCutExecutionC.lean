module

public import Boltzmann.Molecule.Cutting.ToyCutMainExecution

/-!
# C atoms throughout actual residual and macro-first cuts

Actual cuts preserve the kind of each retained atom. This propagates to
all emitted molecules and final remainders, including the last fixed
piece of each macro. Main execution derives the actual input's C property
from its existing original-state incidence map.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

/-- Every emitted molecule and final remainder of actual residual cutting
has only C atoms when its input does. -/
theorem toyCutExecution_isCMolecule (data : MoleculeData) (hdata : data.WellFormed)
    (pieces : List (Finset data.incidence.Atom)) (hC : data.IsCMolecule) :
    (∀ output ∈ (data.toyCutExecution hdata pieces).1, output.IsCMolecule) ∧
      (data.toyCutExecution hdata pieces).2.IsCMolecule := by
  cases pieces with
  | nil =>
      rw [toyCutExecution]
      refine ⟨?_, hC⟩
      intro output member
      exact False.elim (List.not_mem_nil member)
  | cons A rest =>
      have ih := (data.toyCutOutput hdata A false).toyCutExecution_isCMolecule
        (data.toyCutOutput_wellFormed hdata A false)
        (rest.map (data.toyCutRemainingSelection hdata A))
        (data.toyCutOutput_isCMolecule hdata A false hC)
      rw [toyCutExecution]
      refine ⟨?_, ih.2⟩
      intro output member
      rcases List.mem_cons.mp member with rfl | member
      · exact data.toyCutOutput_isCMolecule hdata A true hC
      · exact ih.1 output member
termination_by pieces.length
decreasing_by simp

/-- All outputs inside the actual free macro, including its final fixed
piece, and the saved outer fixed remainder have only C atoms. -/
theorem toyCutMacroExecution_isCMolecule (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom) (internalCuts : List (Finset data.incidence.Atom))
    (hC : data.IsCMolecule) :
    (∀ output ∈ (data.toyCutMacroExecution hdata A internalCuts).1,
      output.IsCMolecule) ∧
      (data.toyCutMacroExecution hdata A internalCuts).2.IsCMolecule := by
  have hinner := (data.toyCutOutput hdata A true).toyCutExecution_isCMolecule
    (data.toyCutOutput_wellFormed hdata A true)
    (internalCuts.map (data.toyCutFreeSelection hdata A))
    (data.toyCutOutput_isCMolecule hdata A true hC)
  refine ⟨?_, data.toyCutOutput_isCMolecule hdata A false hC⟩
  intro output member
  simp only [toyCutMacroExecution, List.mem_append, List.mem_singleton] at member
  rcases member with member | rfl
  · exact hinner.1 output member
  · exact hinner.2

end Boltzmann.Molecule.MoleculeData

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

/-- Every actual main output and final remainder has only C atoms. The
actual input's C property follows from its original-state map. -/
theorem toyCutMainActions_isCMolecule (M : RawIncidence) (hC : M.IsCMolecule)
    (S : Finset M.Atom) (data : MoleculeData) (hdata : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (ops : List (ToyMainAction M)) :
    (∀ output ∈ (M.toyCutMainActions hC S data hdata stateMap ops).outputs,
      output.IsCMolecule) ∧
      (M.toyCutMainActions hC S data hdata stateMap ops).remainder.IsCMolecule := by
  have hsource : data.IsCMolecule :=
    stateMap.isCMolecule (M.toyRefinementPiece_isCMolecule hC S S)
  cases ops with
  | nil =>
      rw [toyCutMainActions]
      refine ⟨?_, hsource⟩
      intro output member
      exact False.elim (List.not_mem_nil member)
  | cons op rest =>
      by_cases hempty : op.atoms = ∅
      · have ih := M.toyCutMainActions_isCMolecule hC S data hdata stateMap rest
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
        have hmacro := data.toyCutMacroExecution_isCMolecule hdata A innerCuts hsource
        have ih := M.toyCutMainActions_isCMolecule hC (S \ op.atoms)
          (data.toyCutMacroExecution hdata A innerCuts).2
          (data.toyCutMacroExecution_wellFormed hdata A innerCuts).2
          (M.toyCutStateTransition S stateMap hC hdata op.atoms) rest
        rw [toyCutMainActions, dite_eq_right hempty]
        refine ⟨?_, ih.2⟩
        intro output member
        rcases List.mem_append.mp member with member | member
        · exact hmacro.1 output member
        · exact ih.1 output member
termination_by ops.length

end
end Boltzmann.Molecule.RawIncidence
