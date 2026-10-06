module

public import Boltzmann.Molecule.Cutting.Section15ResidualSweep
public import Boltzmann.Molecule.Cutting.Section15MacroSweeps

/-!
# Retained inner residuals of actual Section 15 macro sweeps

Locked source: arXiv:2408.07818v3, Definitions 15.5 and 15.9.
Empty selections are skipped by the existing executor. Every retained
inner residual therefore comes from a complete sweep on an actually
nonempty free molecule and has no native molecule component. Fixed outer
remainders lose all empty ends at their first performed cut. The final
direct sweep preserves this fact. The original residual values, layers,
links, and list positions are retained throughout these proofs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section
attribute [local instance] Classical.propDecidable

/-- A selected original atom gives its literal actual free-output atom. -/
theorem section15Residual_free_nonempty (data : MoleculeData) (wf : data.WellFormed)
    (A : Finset data.incidence.Atom) (nonempty : A.Nonempty) :
    (Finset.univ : Finset (data.toyCutOutput wf A true).incidence.Atom).Nonempty := by
  obtain ⟨a, member⟩ := nonempty
  exact ⟨(data.toyCutOutputAtoms wf A true).symm ⟨a, by simp only [member, decide_true]⟩,
    Finset.mem_univ _⟩

end
end Boltzmann.Molecule.MoleculeData

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

private theorem residual_macro_cast (M : RawIncidence) {S T : Finset M.Atom}
    (h : S = T) (ht : M.Section15MacroSweepResult T = M.Section15MacroSweepResult S)
    (result : M.Section15MacroSweepResult S) :
    (ht.mpr result).sweepRemainders = result.sweepRemainders ∧
      (ht.mpr result).remainder = result.remainder := by
  subst T
  exact ⟨rfl, rfl⟩

private theorem residual_sdiff_unchanged {M : RawIncidence} {S A : Finset M.Atom}
    (empty : S ∩ A = ∅) : S \ A = S := by
  ext a
  simp only [Finset.mem_sdiff]
  constructor
  · exact And.left
  · intro member
    refine ⟨member, fun selected => ?_⟩
    have bad := Finset.mem_inter.mpr ⟨member, selected⟩
    rw [empty] at bad
    exact Finset.notMem_empty _ bad

/-- Each retained inner residual has an empty native component quotient,
without any assumption on the input molecule's empty ends. -/
theorem section15Residual_macro_inner_components (M : RawIncidence) (allC : M.IsCMolecule)
    (S : Finset M.Atom) (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (macros : List (Finset M.Atom × Section15SweepDirection)) :
    ∀ residual ∈ (M.section15MacroSweeps allC S data wf stateMap macros).sweepRemainders,
      IsEmpty residual.incidence.MoleculeComponent := by
  cases macros with
  | nil =>
      rw [section15MacroSweeps]
      simp only [List.not_mem_nil, false_implies, implies_true]
  | cons op rest =>
      rcases op with ⟨A, direction⟩
      by_cases empty : S ∩ A = ∅
      · have unchanged := residual_sdiff_unchanged empty
        have fold : rest.foldl (fun T op => T \ op.1) S =
            ((A, direction) :: rest).foldl (fun T op => T \ op.1) S := by
          simp only [List.foldl_cons, unchanged]
        rw [section15MacroSweeps, dite_eq_left empty]
        rw [(residual_macro_cast M fold (congrArg M.Section15MacroSweepResult fold.symm) _).1]
        exact M.section15Residual_macro_inner_components allC S data wf stateMap rest
      · let selection := M.toyCutStateSelection S stateMap A
        have selected : selection.Nonempty := by
          apply Finset.nonempty_iff_ne_empty.mpr
          exact fun bad => empty ((M.section15MacroSelection_empty_iff S A stateMap).mp bad)
        have freeNonempty := data.section15Residual_free_nonempty wf selection selected
        have first := (data.toyCutOutput wf selection true).section15Residual_sweep_components
          (data.toyCutOutput_wellFormed wf selection true)
          (data.toyCutOutput_isCMolecule wf selection true
            (stateMap.isCMolecule (M.toyRefinementPiece_isCMolecule allC S S))) direction
          (Or.inr freeNonempty)
        have later := M.section15Residual_macro_inner_components allC (S \ A)
          (data.toyCutOutput wf selection false) (data.toyCutOutput_wellFormed wf selection false)
          (M.toyCutStateTransition S stateMap allC wf A) rest
        rw [section15MacroSweeps, dite_eq_right empty]
        intro residual member
        rcases List.mem_cons.mp member with rfl | member
        · exact first
        · exact later residual member
termination_by macros.length

/-- A previously fixed outer remainder keeps its no-empty property;
alternatively any genuine decrease of the exact surviving carrier proves
that the first fixed cut already removed every original empty end. -/
theorem section15Residual_macro_noEmpty (M : RawIncidence) (allC : M.IsCMolecule)
    (S : Finset M.Atom) (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (macros : List (Finset M.Atom × Section15SweepDirection))
    (active : data.incidence.emptyEndEdges = ∅ ∨
      macros.foldl (fun T op => T \ op.1) S ≠ S) :
    (M.section15MacroSweeps allC S data wf stateMap macros).remainder.incidence.emptyEndEdges = ∅ := by
  cases macros with
  | nil =>
      rw [section15MacroSweeps]
      exact active.elim id (fun bad => (bad rfl).elim)
  | cons op rest =>
      rcases op with ⟨A, direction⟩
      by_cases empty : S ∩ A = ∅
      · have unchanged := residual_sdiff_unchanged empty
        have fold : rest.foldl (fun T op => T \ op.1) S =
            ((A, direction) :: rest).foldl (fun T op => T \ op.1) S := by
          simp only [List.foldl_cons, unchanged]
        have tail : data.incidence.emptyEndEdges = ∅ ∨ rest.foldl (fun T op => T \ op.1) S ≠ S := by
          simpa only [List.foldl_cons, unchanged] using active
        rw [section15MacroSweeps, dite_eq_left empty]
        rw [(residual_macro_cast M fold (congrArg M.Section15MacroSweepResult fold.symm) _).2]
        exact M.section15Residual_macro_noEmpty allC S data wf stateMap rest tail
      · let selection := M.toyCutStateSelection S stateMap A
        have later := M.section15Residual_macro_noEmpty allC (S \ A)
          (data.toyCutOutput wf selection false) (data.toyCutOutput_wellFormed wf selection false)
          (M.toyCutStateTransition S stateMap allC wf A) rest
          (Or.inl (data.section15Residual_fixed_noEmpty wf selection))
        rw [section15MacroSweeps, dite_eq_right empty]
        exact later
termination_by macros.length

/-- Finishing sweeps the actual outer remainder directly. A proved
no-empty outer remainder makes its final native component carrier empty,
even when the final direct sweep has no atoms and performs no cuts. -/
theorem Section15MacroSweepResult.section15Residual_finish_components
    {M : RawIncidence} {S : Finset M.Atom} (result : M.Section15MacroSweepResult S)
    (allC : M.IsCMolecule) (direction : Section15SweepDirection)
    (noEmpty : result.remainder.incidence.emptyEndEdges = ∅) :
    IsEmpty (result.finish allC direction).remainder.incidence.MoleculeComponent := by
  exact result.remainder.section15Residual_sweep_components result.remainderWellFormed
    (result.stateMap.isCMolecule (M.toyRefinementPiece_isCMolecule allC S S)) direction
    (Or.inl noEmpty)

/-- This concerns every retained residual, not an altered output list. -/
def Section15ResidualsHaveNoComponents {M : RawIncidence} {S : Finset M.Atom}
    (result : M.Section15MacroSweepResult S) : Prop :=
  (∀ residual ∈ result.sweepRemainders, IsEmpty residual.incidence.MoleculeComponent) ∧
    IsEmpty result.remainder.incidence.MoleculeComponent

/-- The macro sweeps and final direct sweep retain only component-empty
residuals once a genuine outer cut has occurred or was already certified. -/
theorem section15Residual_macros_finish (M : RawIncidence) (allC : M.IsCMolecule)
    (S : Finset M.Atom) (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (macros : List (Finset M.Atom × Section15SweepDirection))
    (direction : Section15SweepDirection)
    (active : data.incidence.emptyEndEdges = ∅ ∨
      macros.foldl (fun T op => T \ op.1) S ≠ S) :
    Section15ResidualsHaveNoComponents
      ((M.section15MacroSweeps allC S data wf stateMap macros).finish allC direction) :=
  ⟨M.section15Residual_macro_inner_components allC S data wf stateMap macros,
    (M.section15MacroSweeps allC S data wf stateMap macros).section15Residual_finish_components
      allC direction (M.section15Residual_macro_noEmpty allC S data wf stateMap macros active)⟩

/-- A dependent original-carrier equality changes no retained molecule. -/
theorem section15Residual_cast_finish {M : RawIncidence} {S T : Finset M.Atom}
    (equal : S = T) (result : M.Section15MacroSweepResult S)
    (allC : M.IsCMolecule) (direction : Section15SweepDirection) :
    Section15ResidualsHaveNoComponents
      ((equal ▸ result : M.Section15MacroSweepResult T).finish allC direction) ↔
    Section15ResidualsHaveNoComponents (result.finish allC direction) := by
  subst T
  rfl

end
end Boltzmann.Molecule.RawIncidence
