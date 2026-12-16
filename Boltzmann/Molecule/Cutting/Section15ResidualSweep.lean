module

public import Boltzmann.Molecule.Cutting.Section15ActualSweep
public import Boltzmann.Molecule.Cutting.ToyCutEmptyOutputs
public import Boltzmann.Molecule.Cutting.ToyCutEmptyRemainder

/-!
# Native-component emptiness of actual complete-sweep residuals

Locked source: arXiv:2408.07818v3, Definition 15.5(4) and Definition
15.9 Option 1. All residual molecules remain literal values of the actual
executors. Definition 8.3 sends every empty end to the free branch, so a
performed fixed cut has no empty ends even if its input did. A complete
sweep on a nonempty atom carrier performs such a cut. Combining this
fact with its proved zero atom count eliminates the native component
carrier; atom count alone is never used to discard a residual.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

/-- No original-empty-edge assumption is required on a fixed output. -/
theorem section15Residual_fixed_noEmpty (data : MoleculeData) (wf : data.WellFormed)
    (A : Finset data.incidence.Atom) :
    (data.toyCutOutput wf A false).incidence.emptyEndEdges = ∅ :=
  data.incidence.toyCutOutput_fixed_emptyEndEdges A wf.emptyEndsHaveNoPorts
    (data.toyCutLayers wf A) (data.toyCutLinks wf A) (data.toyCutData_wellFormed wf A)

end Boltzmann.Molecule.MoleculeData

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

private theorem residual_cast_remainder (M : RawIncidence) {S T : Finset M.Atom}
    (h : S = T) (ht : M.ToyCutMainResult T = M.ToyCutMainResult S)
    (result : M.ToyCutMainResult S) : (ht.mpr result).remainder = result.remainder := by
  subst T
  rfl

private theorem residual_eq_cast_remainder (M : RawIncidence) {S T : Finset M.Atom}
    (h : S = T) (result : M.ToyCutMainResult S) :
    (h ▸ result : M.ToyCutMainResult T).remainder = result.remainder := by
  subst T
  rfl

/-- Empty ends cannot remain after any non-bookkeeping main action. If
there is no such action, the separately established input fact suffices. -/
theorem section15Residual_mainActions_noEmpty (M : RawIncidence) (allC : M.IsCMolecule)
    (S : Finset M.Atom) (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (ops : List (ToyMainAction M))
    (active : data.incidence.emptyEndEdges = ∅ ∨ ∃ op ∈ ops, op.atoms ≠ ∅) :
    (M.toyCutMainActions allC S data wf stateMap ops).remainder.incidence.emptyEndEdges = ∅ := by
  cases ops with
  | nil =>
      rw [toyCutMainActions]
      exact active.elim id (by simp)
  | cons op rest =>
      by_cases empty : op.atoms = ∅
      · have tail : data.incidence.emptyEndEdges = ∅ ∨ ∃ op ∈ rest, op.atoms ≠ ∅ := by
          rcases active with input | ⟨action, member, nonempty⟩
          · exact Or.inl input
          · rcases List.mem_cons.mp member with rfl | member
            · exact False.elim (nonempty empty)
            · exact Or.inr ⟨action, member, nonempty⟩
        have ih := M.section15Residual_mainActions_noEmpty allC S data wf stateMap rest tail
        have fold : rest.foldl (fun T op => T \ op.atoms) S =
            (op :: rest).foldl (fun T op => T \ op.atoms) S := by
          simp only [List.foldl_cons, empty, Finset.sdiff_empty]
        rw [toyCutMainActions, dite_eq_left empty]
        rw [residual_cast_remainder M fold (congrArg M.ToyCutMainResult fold.symm)]
        exact ih
      · let selection := M.toyCutStateSelection S stateMap op.atoms
        let innerCuts := op.refinement.dropLast.map (M.toyCutStateSelection S stateMap)
        have ih := M.section15Residual_mainActions_noEmpty allC (S \ op.atoms)
          (data.toyCutMacroExecution wf selection innerCuts).2
          (data.toyCutMacroExecution_wellFormed wf selection innerCuts).2
          (M.toyCutStateTransition S stateMap allC wf op.atoms) rest
          (Or.inl (data.section15Residual_fixed_noEmpty wf selection))
        rw [toyCutMainActions, dite_eq_right empty]
        exact ih
termination_by ops.length

/-- A genuinely changed surviving carrier forces a nonempty recorded
action; the argument uses the executor's literal surviving-set fold. -/
theorem section15Residual_exists_nonempty_action (M : RawIncidence)
    (S : Finset M.Atom) (ops : List (ToyMainAction M))
    (changed : ops.foldl (fun T op => T \ op.atoms) S ≠ S) :
    ∃ op ∈ ops, op.atoms ≠ ∅ := by
  by_contra none
  have empty : ∀ op ∈ ops, op.atoms = ∅ := by
    intro op member
    by_contra nonempty
    exact none ⟨op, member, nonempty⟩
  apply changed
  clear changed none
  induction ops generalizing S with
  | nil => rfl
  | cons op rest ih =>
      rw [List.foldl_cons, empty op (List.mem_cons_self), Finset.sdiff_empty]
      exact ih S (fun action member => empty action (List.mem_cons_of_mem _ member))

/-- Exact carrier change, without an assumption about input empty ends,
implies that the actual final fixed residual has no empty ends. -/
theorem section15Residual_mainActions_noEmpty_of_changed (M : RawIncidence)
    (allC : M.IsCMolecule) (S : Finset M.Atom) (data : MoleculeData)
    (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (ops : List (ToyMainAction M))
    (changed : ops.foldl (fun T op => T \ op.atoms) S ≠ S) :
    (M.toyCutMainActions allC S data wf stateMap ops).remainder.incidence.emptyEndEdges = ∅ :=
  M.section15Residual_mainActions_noEmpty allC S data wf stateMap ops
    (Or.inr (M.section15Residual_exists_nonempty_action S ops changed))

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

/-- A complete actual sweep preserves no-empty residuals, and a nonempty
input atom carrier supplies this conclusion without any no-empty input. -/
theorem section15Residual_sweep_noEmpty (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) (direction : RawIncidence.Section15SweepDirection)
    (active : data.incidence.emptyEndEdges = ∅ ∨
      (Finset.univ : Finset data.incidence.Atom).Nonempty) :
    (data.section15ActualSweep wf allC direction).remainder.incidence.emptyEndEdges = ∅ := by
  have input : data.incidence.emptyEndEdges = ∅ ∨
      ∃ op ∈ data.section15SweepActions wf direction, op.atoms ≠ ∅ := by
    rcases active with empty | nonempty
    · exact Or.inl empty
    · apply Or.inr
      apply data.incidence.section15Residual_exists_nonempty_action
      rw [(data.section15SweepActions_spec wf direction).2]
      exact Ne.symm (Finset.nonempty_iff_ne_empty.mp nonempty)
  have result := data.incidence.section15Residual_mainActions_noEmpty allC Finset.univ data wf
    data.incidence.toyCutInitialStateMap (data.section15SweepActions wf direction) input
  unfold section15ActualSweep
  rw [RawIncidence.residual_eq_cast_remainder]
  exact result

/-- The actual residual's native molecule-component quotient is empty,
not merely its atom carrier. No residual value is deleted or replaced. -/
theorem section15Residual_sweep_components (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) (direction : RawIncidence.Section15SweepDirection)
    (active : data.incidence.emptyEndEdges = ∅ ∨
      (Finset.univ : Finset data.incidence.Atom).Nonempty) :
    IsEmpty (data.section15ActualSweep wf allC direction).remainder.incidence.MoleculeComponent :=
  (data.section15ActualSweep wf allC direction).remainder.toy_emptyRemainder_moleculeComponent_isEmpty
    (data.section15ActualSweep wf allC direction).remainderWellFormed
    (data.section15ActualSweep_atomCount wf allC direction)
    (data.section15Residual_sweep_noEmpty wf allC direction active)

end
end Boltzmann.Molecule.MoleculeData
