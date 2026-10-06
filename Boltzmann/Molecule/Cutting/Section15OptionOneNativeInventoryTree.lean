module

public import Boltzmann.Molecule.Cutting.Section15OptionOneNativeInventoryCore

/-!
# Interleaved actual macro leaves in Definition 8.16 order

Source: Definition 15.9 Option 1. Each completed free sweep's residual
occurs BEFORE the subsequent fixed branch. Appending all residuals at the
end is only a permutation for accounting; it is not the cut order. The
tree uses the original actual executor's cuts and joint source readers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical

/-- The genuine macro tree, followed by the direct final sweep. -/
def section15NativeMacroFinishTree (M : RawIncidence) (allC : M.IsCMolecule)
    (S : Finset M.Atom) (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (macros : List (Finset M.Atom × Section15SweepDirection))
    (last : Section15SweepDirection) (source : RawIncidence) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d source →
      Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    Section15NativeCutTree source d ⟨data, reader⟩ :=
  match macros with
  | [] => data.section15NativeSweepTree wf
      (stateMap.isCMolecule (M.toyRefinementPiece_isCMolecule allC S S)) last source d reader
  | (A, direction) :: rest =>
    if S ∩ A = ∅ then
      M.section15NativeMacroFinishTree allC S data wf stateMap rest last source d reader
    else
      let selection := M.toyCutStateSelection S stateMap A
      let dataC := stateMap.isCMolecule (M.toyRefinementPiece_isCMolecule allC S S)
      .cut wf selection
        ((data.toyCutOutput wf selection true).section15NativeSweepTree
          (data.toyCutOutput_wellFormed wf selection true)
          (data.toyCutOutput_isCMolecule wf selection true dataC) direction source d
          (data.toyCutOutputReader wf selection true d ∘ reader))
        (M.section15NativeMacroFinishTree allC (S \ A)
          (data.toyCutOutput wf selection false) (data.toyCutOutput_wellFormed wf selection false)
          (M.toyCutStateTransition S stateMap allC wf A) rest last source d
          (data.toyCutOutputReader wf selection false d ∘ reader))
termination_by macros.length

/-- Actual emitted readers keep their order when native-empty residual
leaves are inserted at their correct free-before-fixed positions. -/
theorem section15NativeMacroFinishTree_outputs_sublist (M : RawIncidence) (allC : M.IsCMolecule)
    (S : Finset M.Atom) (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (macros : List (Finset M.Atom × Section15SweepDirection))
    (last : Section15SweepDirection) (source : RawIncidence) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d source →
      Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    (M.section15MacroFinishReaders allC S data wf stateMap macros last source d reader).outputs.Sublist
      (M.section15NativeMacroFinishTree allC S data wf stateMap macros last source d reader).leaves := by
  induction macros generalizing S data with
  | nil =>
    rw [section15MacroFinishReaders, section15NativeMacroFinishTree,
      MoleculeData.section15NativeSweepTree_leaves]
    exact List.sublist_append_left _ _
  | cons op rest ih =>
    obtain ⟨A, direction⟩ := op
    by_cases empty : S ∩ A = ∅
    · rw [section15MacroFinishReaders, ite_eq_left empty, section15NativeMacroFinishTree, ite_eq_left empty]
      exact ih S data wf stateMap reader
    · rw [section15MacroFinishReaders, ite_eq_right empty, section15NativeMacroFinishTree, ite_eq_right empty,
        Section15NativeCutTree.leaves, MoleculeData.section15NativeSweepTree_leaves]
      exact (List.sublist_append_left _ _).append
        (ih (S \ A) (data.toyCutOutput wf (M.toyCutStateSelection S stateMap A) false)
          (data.toyCutOutput_wellFormed wf _ false)
          (M.toyCutStateTransition S stateMap allC wf A) _)

private theorem residual_interleave_perm {α : Type*} (first later residuals : List α)
    (residual final : α) :
    ((first ++ [residual]) ++ (later ++ residuals ++ [final])).Perm
      ((first ++ later) ++ (residual :: residuals) ++ [final]) := by
  simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using
    (List.perm_middle (a := residual) (l₁ := later) (l₂ := residuals ++ [final])).symm.append_left first

/-- Exact multiplicity-preserving accounting of ALL original readers.
This permutation is not used to claim chronological prior witnesses. -/
theorem section15NativeMacroFinishTree_leaves_perm (M : RawIncidence) (allC : M.IsCMolecule)
    (S : Finset M.Atom) (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (macros : List (Finset M.Atom × Section15SweepDirection))
    (last : Section15SweepDirection) (source : RawIncidence) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d source →
      Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    let result := M.section15MacroFinishReaders allC S data wf stateMap macros last source d reader
    (M.section15NativeMacroFinishTree allC S data wf stateMap macros last source d reader).leaves.Perm
      (result.outputs ++ result.sweepRemainders ++ [result.remainder]) := by
  induction macros generalizing S data with
  | nil =>
    rw [section15NativeMacroFinishTree, MoleculeData.section15NativeSweepTree_leaves,
      section15MacroFinishReaders]
    simp only [List.append_nil]
    exact List.Perm.refl _
  | cons op rest ih =>
    obtain ⟨A, direction⟩ := op
    by_cases empty : S ∩ A = ∅
    · rw [section15MacroFinishReaders, ite_eq_left empty, section15NativeMacroFinishTree, ite_eq_left empty]
      exact ih S data wf stateMap reader
    · have later := ih (S \ A) (data.toyCutOutput wf (M.toyCutStateSelection S stateMap A) false)
        (data.toyCutOutput_wellFormed wf _ false)
        (M.toyCutStateTransition S stateMap allC wf A)
        (data.toyCutOutputReader wf (M.toyCutStateSelection S stateMap A) false d ∘ reader)
      rw [section15MacroFinishReaders, ite_eq_right empty, section15NativeMacroFinishTree, ite_eq_right empty,
        Section15NativeCutTree.leaves, MoleculeData.section15NativeSweepTree_leaves]
      exact (later.append_left _).trans (residual_interleave_perm _ _ _ _ _)

end
end Boltzmann.Molecule.RawIncidence
