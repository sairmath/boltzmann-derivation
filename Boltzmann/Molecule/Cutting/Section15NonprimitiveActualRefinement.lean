module

public import Boltzmann.Molecule.Cutting.Section15NonprimitiveMacroShapes
public import Boltzmann.Molecule.Cutting.ToyCutInitialSelection

/-!
# Actual complete binary outputs of the nonprimitive pair refinement

Source: Lemma 12.6 and Proposition 15.1. This executes the original pair
as a free macro, the first singleton as its inner free cut, and leaves
the second singleton as the genuine inner fixed output. The exact saved
outer remainder is retained by the existing macro executor. Shapes are
transported from original port forms, not counted from a supplied list.
This module does not yet assert native weak-goodness of the first output.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable (M : RawIncidence) (S : Finset M.Atom) {data : MoleculeData}
  (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
  (path : M.LinePathWellFormed) (allC : M.IsCMolecule) (wf : data.WellFormed)
  (A B : Finset M.Atom) (inside : A ⊆ S) (inner : B ⊆ A)

include path allC inside inner in
/-- The actual inner free output has the original current three shape. -/
theorem section15_nonprimitive_actual_inner_three :
    let free := data.toyCutOutput wf (M.toyCutStateSelection S stateMap A) true
    let freeWF := data.toyCutOutput_wellFormed wf (M.toyCutStateSelection S stateMap A) true
    let selected := data.toyCutFreeSelection wf (M.toyCutStateSelection S stateMap A)
      (M.toyCutStateSelection S stateMap B)
    (free.toyCutOutput freeWF selected true).incidence.PieceIsThree Finset.univ Finset.univ ↔
      M.PieceIsThree S B := by
  let free := data.toyCutOutput wf (M.toyCutStateSelection S stateMap A) true
  let freeWF := data.toyCutOutput_wellFormed wf (M.toyCutStateSelection S stateMap A) true
  let selected := data.toyCutFreeSelection wf (M.toyCutStateSelection S stateMap A)
    (M.toyCutStateSelection S stateMap B)
  have freeC := data.toyCutOutput_isCMolecule wf (M.toyCutStateSelection S stateMap A) true
    (stateMap.isCMolecule (M.toyRefinementPiece_isCMolecule allC S S))
  have actual := free.incidence.section15GrowthCut_actual_free_three Finset.univ
    free.incidence.toyCutInitialStateMap freeWF.linePathWellFormed freeC freeWF selected
    (Finset.subset_univ selected)
  rw [free.toyCutInitialStateSelection_eq] at actual
  exact actual.trans (M.section15_nonprimitive_macro_three S stateMap path allC wf A B inside inner)

include path allC inside inner in
/-- The actual inner fixed output has the original two shape after B,
without pretending it was an additional final free cut. -/
theorem section15_nonprimitive_actual_inner_two :
    let free := data.toyCutOutput wf (M.toyCutStateSelection S stateMap A) true
    let freeWF := data.toyCutOutput_wellFormed wf (M.toyCutStateSelection S stateMap A) true
    let selected := data.toyCutFreeSelection wf (M.toyCutStateSelection S stateMap A)
      (M.toyCutStateSelection S stateMap B)
    (free.toyCutOutput freeWF selected false).incidence.PieceIsTwo Finset.univ Finset.univ ↔
      M.PieceIsTwo (S \ B) (A \ B) := by
  let free := data.toyCutOutput wf (M.toyCutStateSelection S stateMap A) true
  let freeWF := data.toyCutOutput_wellFormed wf (M.toyCutStateSelection S stateMap A) true
  let selected := data.toyCutFreeSelection wf (M.toyCutStateSelection S stateMap A)
    (M.toyCutStateSelection S stateMap B)
  have freeC := data.toyCutOutput_isCMolecule wf (M.toyCutStateSelection S stateMap A) true
    (stateMap.isCMolecule (M.toyRefinementPiece_isCMolecule allC S S))
  have map := free.incidence.toyCutStateTransition Finset.univ free.incidence.toyCutInitialStateMap
    freeC freeWF selected
  rw [free.toyCutInitialStateSelection_eq, ← Finset.compl_eq_univ_sdiff] at map
  have actual := free.incidence.section15_current_whole_two selectedᶜ map freeWF.linePathWellFormed freeC
  exact actual.trans (M.section15_nonprimitive_macro_remaining_two S stateMap path allC wf A B inside inner)

include path allC in
/-- The chosen ordered pair refinement has precisely two actual outputs,
a three followed by a two, and retains its real outer fixed remainder. -/
theorem section15_nonprimitive_actual_binary_shapes
    {m n : M.Atom} (different : m ≠ n) (liveM : m ∈ S) (liveN : n ∈ S)
    (three : M.PieceIsThree S {m}) (two : M.PieceIsTwo (S.erase m) {n}) :
    ∃ first second : MoleculeData,
      (data.toyCutMacroExecution wf (M.toyCutStateSelection S stateMap {m, n})
        [M.toyCutStateSelection S stateMap {m}]).1 = [first, second] ∧
      first.incidence.PieceIsThree Finset.univ Finset.univ ∧
      second.incidence.PieceIsTwo Finset.univ Finset.univ := by
  have subset : ({m, n} : Finset M.Atom) ⊆ S := by
    intro a member
    rcases Finset.mem_insert.mp member with rfl | member
    · exact liveM
    · exact Finset.mem_singleton.mp member ▸ liveN
  have inner : ({m} : Finset M.Atom) ⊆ {m, n} := by simp
  have leftover : ({m, n} : Finset M.Atom) \ {m} = {n} := by
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    grind
  have first := (M.section15_nonprimitive_actual_inner_three S stateMap path allC wf
    {m, n} {m} subset inner).mpr three
  have second := (M.section15_nonprimitive_actual_inner_two S stateMap path allC wf
    {m, n} {m} subset inner).mpr (by simpa only [Finset.sdiff_singleton_eq_erase, leftover] using two)
  rw [data.toyCutMacroExecution_singleton]
  exact ⟨_, _, rfl, first, second⟩

end
end Boltzmann.Molecule.RawIncidence
