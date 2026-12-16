module

public import Boltzmann.Molecule.Cutting.Section15NativeClassification

/-!
# Literal provenance through complete actual cut executions

Source: Definition 8.12, reused by Definition 9.4. Each construction below
uses the existing actual reader recursion and exact native cut decoders.
The complete outputs and retained final remainder remain in their original
order and on their original carriers. No support, native-component shape,
goodness, or initial-link factorization is postulated.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
noncomputable section
open Classical

namespace MoleculeData

theorem section15Native_execution_origins (data : MoleculeData) (wf : data.WellFormed)
    (pieces : List (Finset data.incidence.Atom)) (source : MoleculeData) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d source.incidence →
      Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (origin : Section15NativeReadOrigin source d ⟨data, reader⟩) :
    (∀ output ∈ (data.toyCutExecutionReaders wf pieces source.incidence d reader).1,
      Nonempty (Section15NativeReadOrigin source d output)) ∧
      Nonempty (Section15NativeReadOrigin source d
        (data.toyCutExecutionReaders wf pieces source.incidence d reader).2) := by
  cases pieces with
  | nil =>
      rw [toyCutExecutionReaders]
      exact ⟨by simp, ⟨origin⟩⟩
  | cons A rest =>
      have ih := (data.toyCutOutput wf A false).section15Native_execution_origins
        (data.toyCutOutput_wellFormed wf A false)
        (rest.map (data.toyCutRemainingSelection wf A)) source d
        (data.toyCutOutputReader wf A false d ∘ reader) (origin.cut wf A false)
      rw [toyCutExecutionReaders]
      refine ⟨?_, ih.2⟩
      intro output member
      rcases List.mem_cons.mp member with rfl | later
      · exact ⟨origin.cut wf A true⟩
      · exact ih.1 output later
termination_by pieces.length
decreasing_by simp

theorem section15Native_macro_origins (data : MoleculeData) (wf : data.WellFormed)
    (A : Finset data.incidence.Atom) (pieces : List (Finset data.incidence.Atom))
    (source : MoleculeData) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d source.incidence →
      Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (origin : Section15NativeReadOrigin source d ⟨data, reader⟩) :
    (∀ output ∈ (data.toyCutMacroExecutionReaders wf A pieces source.incidence d reader).1,
      Nonempty (Section15NativeReadOrigin source d output)) ∧
      Nonempty (Section15NativeReadOrigin source d
        (data.toyCutMacroExecutionReaders wf A pieces source.incidence d reader).2) := by
  have inner := (data.toyCutOutput wf A true).section15Native_execution_origins
    (data.toyCutOutput_wellFormed wf A true) (pieces.map (data.toyCutFreeSelection wf A))
    source d (data.toyCutOutputReader wf A true d ∘ reader) (origin.cut wf A true)
  refine ⟨?_, ⟨origin.cut wf A false⟩⟩
  intro output member
  rcases List.mem_append.mp member with member | member
  · exact inner.1 output member
  · exact List.mem_singleton.mp member ▸ inner.2

end MoleculeData

namespace RawIncidence

theorem section15Native_main_origins (M : RawIncidence) (allC : M.IsCMolecule)
    (S : Finset M.Atom) (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (ops : List (ToyMainAction M)) (source : MoleculeData) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d source.incidence →
      Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (origin : Section15NativeReadOrigin source d ⟨data, reader⟩) :
    (∀ output ∈ (M.toyCutMainActionsReaders allC S data wf stateMap ops source.incidence d reader).1,
      Nonempty (Section15NativeReadOrigin source d output)) ∧
      Nonempty (Section15NativeReadOrigin source d
        (M.toyCutMainActionsReaders allC S data wf stateMap ops source.incidence d reader).2) := by
  cases ops with
  | nil =>
      rw [toyCutMainActionsReaders]
      exact ⟨by simp, ⟨origin⟩⟩
  | cons op rest =>
      by_cases empty : op.atoms = ∅
      · simpa only [toyCutMainActionsReaders, ite_eq_left empty] using
          M.section15Native_main_origins allC S data wf stateMap rest source d reader origin
      · let A := M.toyCutStateSelection S stateMap op.atoms
        let innerCuts := op.refinement.dropLast.map (M.toyCutStateSelection S stateMap)
        have branch := data.section15Native_macro_origins wf A innerCuts source d reader origin
        let branchReaders := data.toyCutMacroExecutionReaders wf A innerCuts source.incidence d reader
        have ih := M.section15Native_main_origins allC (S \ op.atoms)
          (data.toyCutMacroExecution wf A innerCuts).2
          (data.toyCutMacroExecution_wellFormed wf A innerCuts).2
          (M.toyCutStateTransition S stateMap allC wf op.atoms) rest source d
          branchReaders.2.2 (Classical.choice branch.2)
        rw [toyCutMainActionsReaders, ite_eq_right empty]
        refine ⟨?_, ih.2⟩
        intro output member
        rcases List.mem_append.mp member with earlier | later
        · exact branch.1 output earlier
        · exact ih.1 output later
termination_by ops.length

end RawIncidence

/-- Attach the constructed original decoders without replacing, reordering
or dropping any actual output. Only a proof witness is selected. -/
def section15NativeDecorate {source : MoleculeData} {d : ℕ}
    (outputs : List (ToyCutReadOutput source.incidence d))
    (origins : ∀ output ∈ outputs, Nonempty (Section15NativeReadOrigin source d output)) :
    List (Section15NativeOutput source d) :=
  outputs.attach.map fun output => ⟨output.val, Classical.choice (origins output.val output.property)⟩

/-- Forgetting provenance gives the precise original decorated reader list. -/
theorem section15NativeDecorate_forget {source : MoleculeData} {d : ℕ}
    (outputs : List (ToyCutReadOutput source.incidence d))
    (origins : ∀ output ∈ outputs, Nonempty (Section15NativeReadOrigin source d output)) :
    (section15NativeDecorate outputs origins).map Sigma.fst = outputs := by
  simp only [section15NativeDecorate, List.map_map]
  change outputs.attach.map (fun output => output.val) = outputs
  simpa only [List.map_id, id_eq] using (List.attach_map_val (l := outputs) (f := id))

end
end Boltzmann.Molecule
