module

public import Boltzmann.Molecule.Cutting.ToyCutExecutionC
public import Boltzmann.Molecule.Cutting.ToyCutNoTwo

/-!
# No-two-segment preservation through the actual TRANS executor

Locked source: arXiv:2408.07818v3, Proposition 15.6, page 182.
The explicit source no-two-ov-segments input is propagated through each
actual free and fixed output, using the existing original-edge injections.
No condition is imposed on the already produced output collection.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

theorem section15CutExecution_noTwo (data : MoleculeData) (wf : data.WellFormed)
    (pieces : List (Finset data.incidence.Atom)) (hC : data.IsCMolecule)
    (h104 : data.incidence.NoTwoOvSegments) :
    (∀ output ∈ (data.toyCutExecution wf pieces).1, output.incidence.NoTwoOvSegments) ∧
      (data.toyCutExecution wf pieces).2.incidence.NoTwoOvSegments := by
  cases pieces with
  | nil =>
    rw [toyCutExecution]
    exact ⟨by simp, h104⟩
  | cons A rest =>
    have ih := (data.toyCutOutput wf A false).section15CutExecution_noTwo
      (data.toyCutOutput_wellFormed wf A false)
      (rest.map (data.toyCutRemainingSelection wf A))
      (data.toyCutOutput_isCMolecule wf A false hC)
      (data.toyCutOutput_noTwoOvSegments wf hC h104 A false)
    rw [toyCutExecution]
    refine ⟨?_, ih.2⟩
    intro output member
    rcases List.mem_cons.mp member with rfl | member
    · exact data.toyCutOutput_noTwoOvSegments wf hC h104 A true
    · exact ih.1 output member
termination_by pieces.length
decreasing_by simp

theorem section15CutMacroExecution_noTwo (data : MoleculeData) (wf : data.WellFormed)
    (A : Finset data.incidence.Atom) (internalCuts : List (Finset data.incidence.Atom))
    (hC : data.IsCMolecule) (h104 : data.incidence.NoTwoOvSegments) :
    (∀ output ∈ (data.toyCutMacroExecution wf A internalCuts).1,
      output.incidence.NoTwoOvSegments) ∧
      (data.toyCutMacroExecution wf A internalCuts).2.incidence.NoTwoOvSegments := by
  have inner := (data.toyCutOutput wf A true).section15CutExecution_noTwo
    (data.toyCutOutput_wellFormed wf A true)
    (internalCuts.map (data.toyCutFreeSelection wf A))
    (data.toyCutOutput_isCMolecule wf A true hC)
    (data.toyCutOutput_noTwoOvSegments wf hC h104 A true)
  refine ⟨?_, data.toyCutOutput_noTwoOvSegments wf hC h104 A false⟩
  intro output member
  simp only [toyCutMacroExecution, List.mem_append, List.mem_singleton] at member
  rcases member with member | rfl
  · exact inner.1 output member
  · exact inner.2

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

/-- The actual main executor preserves the explicit input no-two
condition through all outputs and its final saved fixed remainder. -/
theorem section15CutMainActions_noTwo (M : RawIncidence) (hC : M.IsCMolecule)
    (S : Finset M.Atom) (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (ops : List (ToyMainAction M)) (h104 : data.incidence.NoTwoOvSegments) :
    (∀ output ∈ (M.toyCutMainActions hC S data wf stateMap ops).outputs,
      output.incidence.NoTwoOvSegments) ∧
      (M.toyCutMainActions hC S data wf stateMap ops).remainder.incidence.NoTwoOvSegments := by
  have sourceC : data.IsCMolecule :=
    stateMap.isCMolecule (M.toyRefinementPiece_isCMolecule hC S S)
  cases ops with
  | nil =>
    rw [toyCutMainActions]
    exact ⟨by simp, h104⟩
  | cons op rest =>
    by_cases empty : op.atoms = ∅
    · have ih := M.section15CutMainActions_noTwo hC S data wf stateMap rest h104
      have fold : rest.foldl (fun T op => T \ op.atoms) S =
          (op :: rest).foldl (fun T op => T \ op.atoms) S := by
        simp only [List.foldl_cons, empty, Finset.sdiff_empty]
      rw [toyCutMainActions, dite_eq_left empty]
      have fields := result_cast_fields M fold
        (congrArg M.ToyCutMainResult fold.symm)
        (M.toyCutMainActions hC S data wf stateMap rest)
      rw [fields.1, fields.2]
      exact ih
    · let A := M.toyCutStateSelection S stateMap op.atoms
      let innerCuts := op.refinement.dropLast.map (M.toyCutStateSelection S stateMap)
      have hmacro := data.section15CutMacroExecution_noTwo wf A innerCuts sourceC h104
      have ih := M.section15CutMainActions_noTwo hC (S \ op.atoms)
        (data.toyCutMacroExecution wf A innerCuts).2
        (data.toyCutMacroExecution_wellFormed wf A innerCuts).2
        (M.toyCutStateTransition S stateMap hC wf op.atoms) rest hmacro.2
      rw [toyCutMainActions, dite_eq_right empty]
      refine ⟨?_, ih.2⟩
      intro output member
      rcases List.mem_append.mp member with member | member
      · exact hmacro.1 output member
      · exact ih.1 output member
termination_by ops.length

end
end Boltzmann.Molecule.RawIncidence
