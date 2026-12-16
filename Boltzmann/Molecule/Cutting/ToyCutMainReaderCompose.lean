module

public import Boltzmann.Molecule.Cutting.ToyCutMainReaders

/-!
# Precomposition of the existing actual execution readers

Changing the common source by precomposing its reader preserves each actual
output molecule and its order. Every emitted reader and the saved final reader
are precomposed by the same map. The existing residual, macro and main
executors are used throughout; no new execution or output carrier is defined.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

private def precomposeOutput {source origin : RawIncidence} {d : ℕ}
    (f : Definition73AllEdgeRealAssociatedVariables d origin →
      Definition73AllEdgeRealAssociatedVariables d source)
    (out : ToyCutReadOutput source d) : ToyCutReadOutput origin d :=
  ⟨out.1, out.2 ∘ f⟩

namespace MoleculeData

/-- Changing the common source of a residual execution only precomposes
each actual output reader, including the final fixed remainder's reader. -/
theorem toyCutExecutionReaders_comp (data : MoleculeData) (hdata : data.WellFormed)
    (pieces : List (Finset data.incidence.Atom)) (source origin : RawIncidence) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d source →
      Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (f : Definition73AllEdgeRealAssociatedVariables d origin →
      Definition73AllEdgeRealAssociatedVariables d source) :
    let original := data.toyCutExecutionReaders hdata pieces source d reader
    data.toyCutExecutionReaders hdata pieces origin d (reader ∘ f) =
      (original.1.map (fun out => ⟨out.1, out.2 ∘ f⟩),
        ⟨original.2.1, original.2.2 ∘ f⟩) := by
  change data.toyCutExecutionReaders hdata pieces origin d (reader ∘ f) =
    ((data.toyCutExecutionReaders hdata pieces source d reader).1.map (precomposeOutput f),
      precomposeOutput f (data.toyCutExecutionReaders hdata pieces source d reader).2)
  cases pieces with
  | nil => rw [toyCutExecutionReaders, toyCutExecutionReaders]; rfl
  | cons A rest =>
      have ih := (data.toyCutOutput hdata A false).toyCutExecutionReaders_comp
        (data.toyCutOutput_wellFormed hdata A false)
        (rest.map (data.toyCutRemainingSelection hdata A)) source origin d
        (data.toyCutOutputReader hdata A false d ∘ reader) f
      simp only [Function.comp_assoc] at ih
      rw [toyCutExecutionReaders, toyCutExecutionReaders]
      rw [ih]
      rfl
termination_by pieces.length
decreasing_by simp

/-- Precomposition also preserves the macro's internal outputs and its
separately saved outer fixed remainder, in their existing order. -/
theorem toyCutMacroExecutionReaders_comp (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom) (internalCuts : List (Finset data.incidence.Atom))
    (source origin : RawIncidence) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d source →
      Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (f : Definition73AllEdgeRealAssociatedVariables d origin →
      Definition73AllEdgeRealAssociatedVariables d source) :
    let original := data.toyCutMacroExecutionReaders hdata A internalCuts source d reader
    data.toyCutMacroExecutionReaders hdata A internalCuts origin d (reader ∘ f) =
      (original.1.map (fun out => ⟨out.1, out.2 ∘ f⟩),
        ⟨original.2.1, original.2.2 ∘ f⟩) := by
  have hi := (data.toyCutOutput hdata A true).toyCutExecutionReaders_comp
    (data.toyCutOutput_wellFormed hdata A true)
    (internalCuts.map (data.toyCutFreeSelection hdata A)) source origin d
    (data.toyCutOutputReader hdata A true d ∘ reader) f
  simp only [Function.comp_assoc] at hi
  dsimp only
  rw [toyCutMacroExecutionReaders, toyCutMacroExecutionReaders, hi]
  simp only [List.map_append, List.map_cons, List.map_nil, Function.comp_assoc]

end MoleculeData

namespace RawIncidence

attribute [local instance] Classical.propDecidable

/-- The same actual main action list, state maps and saved remainders are
unchanged when the common source reader is precomposed. This identifies the
complete ordered output list pointwise, not only its count or forgotten data. -/
theorem toyCutMainActionsReaders_comp (M : RawIncidence) (hC : M.IsCMolecule)
    (S : Finset M.Atom) (data : MoleculeData) (hdata : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (ops : List (ToyMainAction M)) (source origin : RawIncidence) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d source →
      Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (f : Definition73AllEdgeRealAssociatedVariables d origin →
      Definition73AllEdgeRealAssociatedVariables d source) :
    let original := M.toyCutMainActionsReaders hC S data hdata stateMap ops source d reader
    M.toyCutMainActionsReaders hC S data hdata stateMap ops origin d (reader ∘ f) =
      (original.1.map (fun out => ⟨out.1, out.2 ∘ f⟩),
        ⟨original.2.1, original.2.2 ∘ f⟩) := by
  change M.toyCutMainActionsReaders hC S data hdata stateMap ops origin d (reader ∘ f) =
    ((M.toyCutMainActionsReaders hC S data hdata stateMap ops source d reader).1.map
      (precomposeOutput f), precomposeOutput f
        (M.toyCutMainActionsReaders hC S data hdata stateMap ops source d reader).2)
  cases ops with
  | nil => rw [toyCutMainActionsReaders, toyCutMainActionsReaders]; rfl
  | cons op rest =>
      by_cases hempty : op.atoms = ∅
      · have ih := M.toyCutMainActionsReaders_comp hC S data hdata stateMap rest
          source origin d reader f
        simp only [toyCutMainActionsReaders, ite_eq_left hempty]
        exact ih
      · let A := M.toyCutStateSelection S stateMap op.atoms
        let innerCuts := op.refinement.dropLast.map (M.toyCutStateSelection S stateMap)
        let branch := data.toyCutMacroExecution hdata A innerCuts
        let branchWF := data.toyCutMacroExecution_wellFormed hdata A innerCuts
        let branchReaders := data.toyCutMacroExecutionReaders hdata A innerCuts source d reader
        have hi := M.toyCutMainActionsReaders_comp hC (S \ op.atoms)
          branch.2 branchWF.2 (M.toyCutStateTransition S stateMap hC hdata op.atoms)
          rest source origin d branchReaders.2.2 f
        have hb := data.toyCutMacroExecutionReaders_comp hdata A innerCuts
          source origin d reader f
        have hbOutputs := congrArg (fun result :
          List (ToyCutReadOutput origin d) × ToyCutReadOutput origin d => result.1) hb
        have hiOutputs := congrArg (fun result :
          List (ToyCutReadOutput origin d) × ToyCutReadOutput origin d => result.1) hi
        have hiFinal := congrArg (fun result :
          List (ToyCutReadOutput origin d) × ToyCutReadOutput origin d => result.2) hi
        rw [toyCutMainActionsReaders, ite_eq_right hempty,
          toyCutMainActionsReaders, ite_eq_right hempty]
        dsimp only
        simp only [List.map_append]
        exact Prod.ext (congrArg₂ List.append hbOutputs hiOutputs) hiFinal
termination_by ops.length

end RawIncidence
end
end Boltzmann.Molecule
