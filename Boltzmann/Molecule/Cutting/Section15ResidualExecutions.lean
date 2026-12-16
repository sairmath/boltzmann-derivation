module

public import Boltzmann.Molecule.Cutting.Section15ResidualMacros
public import Boltzmann.Molecule.Cutting.Section15TransExecution
public import Boltzmann.Molecule.Cutting.Section15TransUpActual

/-!
# Completed TRANS and Option 1 retain no residual molecule components

Locked source: arXiv:2408.07818v3, Definitions 15.5 and 15.9 Option 1.
The initial nonempty base forces a genuine central cut. Its saved fixed
remainder has no empty ends, independently of original empty ends. Every
retained inner macro residual and the final direct-sweep residual then has
an empty native molecule-component carrier. This conclusion is on the
actual constructed execution, including its residual values, not a list
obtained by deleting atomless pieces. No physical goodness is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

private theorem residual_replay_cast {S T : Finset M.Atom}
    (equal : S = T) (result : M.ToyCutMainResult S) :
    (equal ▸ result).remainder = result.remainder := by
  subst T
  rfl

/-- A nontrivial central carrier decrease produces an actual fixed cut,
which already removes every empty end from the saved remainder. -/
theorem Section15TransDnRun.section15Residual_replay_noEmpty
    (allC : M.IsCMolecule) {A Q : Finset M.Atom} {st fin : M.Section15TransState}
    {steps : List (M.Section15TransState × Finset M.Atom)}
    (run : M.Section15TransDnRun A Q st steps fin)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece st.remaining st.remaining).ToyCutIncidenceMap data.incidence)
    (changed : fin.remaining ≠ st.remaining) :
    (M.section15TransDn_actual_replay allC run data wf stateMap).remainder.incidence.emptyEndEdges = ∅ := by
  unfold section15TransDn_actual_replay
  rw [residual_replay_cast]
  apply M.section15Residual_mainActions_noEmpty_of_changed
  have fold := run.remaining_fold
  rw [← (Classical.choose_spec run.exists_actual_actions).1, List.foldl_map] at fold
  exact fun unchanged => changed (fold.symm.trans unchanged)

/-- The dual control trace still cuts the original actual molecule; no
reversed output carrier is substituted in the no-empty conclusion. -/
theorem section15Residual_up_replay_noEmpty
    (allC : M.IsCMolecule) {A Q : Finset M.Atom} {st fin : M.toyReverse.Section15TransState}
    {steps : List (M.toyReverse.Section15TransState × Finset M.Atom)}
    (run : M.toyReverse.Section15TransDnRun A Q st steps fin)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece st.remaining st.remaining).ToyCutIncidenceMap data.incidence)
    (changed : fin.remaining ≠ st.remaining) :
    (M.section15TransUp_actual_replay allC run data wf stateMap).remainder.incidence.emptyEndEdges = ∅ := by
  unfold section15TransUp_actual_replay
  rw [residual_replay_cast]
  apply M.section15Residual_mainActions_noEmpty_of_changed
  have fold := run.remaining_fold
  rw [← (Classical.choose_spec (section15TransUpRun_exists_original_actions run)).1,
    List.foldl_map] at fold
  exact fun unchanged => changed (fold.symm.trans unchanged)

private theorem residual_exhaustion_changed {A S : Finset M.Atom}
    (nonempty : A.Nonempty) (exhausted : A ∩ S = ∅) : S ≠ Finset.univ := by
  intro full
  have empty : A = ∅ := by simpa only [full, Finset.inter_univ] using exhausted
  exact nonempty.ne_empty empty

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData

noncomputable section
attribute [local instance] Classical.propDecidable

/-- Every retained inner and final residual of the actual completed
TRANSDN execution has no native molecule component. -/
theorem section15Residual_transDn (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule)
    {A Q : Finset data.incidence.Atom}
    (w : data.incidence.Section15TransversalWitness A) (nonempty : A.Nonempty)
    {fin : data.incidence.Section15TransState}
    {steps : List (data.incidence.Section15TransState × Finset data.incidence.Atom)}
    (run : data.incidence.Section15TransDnRun A Q
      data.incidence.section15InitialTransState steps fin)
    (exhausted : A ∩ fin.remaining = ∅) :
    RawIncidence.Section15ResidualsHaveNoComponents
      (data.section15TransDnExecutionFromPrefix wf allC w run exhausted) := by
  let first := data.section15TransDn_initial_actual_replay wf allC run
  have noEmpty : first.remainder.incidence.emptyEndEdges = ∅ :=
    run.section15Residual_replay_noEmpty allC data wf data.incidence.toyCutInitialStateMap
      (RawIncidence.residual_exhaustion_changed nonempty exhausted)
  let last : data.incidence.Section15MacroSweepResult (fin.remaining \ w.plus) :=
    data.incidence.section15MacroSweeps allC fin.remaining
    first.remainder first.remainderWellFormed first.stateMap [(w.plus, .up)]
  have terminal := data.incidence.section15Residual_macros_finish allC fin.remaining
    first.remainder first.remainderWellFormed first.stateMap [(w.plus, .up)] .down
    (Or.inl noEmpty)
  change RawIncidence.Section15ResidualsHaveNoComponents
    (((RawIncidence.section15TransDnFinalMacro_remaining w exhausted) ▸ last :
      data.incidence.Section15MacroSweepResult (fin.remaining ∩ w.minus)).finish allC .down)
  exact (RawIncidence.section15Residual_cast_finish
    (RawIncidence.section15TransDnFinalMacro_remaining w exhausted) last allC .down).mpr terminal

/-- TRANSUP has the same residual conclusion on its unreversed actual
complete molecules and the literal lower-DOWN / upper-UP sweep order. -/
theorem section15Residual_transUp (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule)
    {A Q : Finset data.incidence.Atom}
    (w : data.incidence.Section15TransversalWitness A) (nonempty : A.Nonempty)
    {fin : data.incidence.toyReverse.Section15TransState}
    {steps : List (data.incidence.toyReverse.Section15TransState × Finset data.incidence.Atom)}
    (run : data.incidence.toyReverse.Section15TransDnRun A Q
      data.incidence.toyReverse.section15InitialTransState steps fin)
    (exhausted : A ∩ fin.remaining = ∅) :
    RawIncidence.Section15ResidualsHaveNoComponents
      (data.section15TransUpExecutionFromPrefix wf allC w run exhausted) := by
  let first := data.incidence.section15TransUp_actual_replay allC run data wf
    data.incidence.toyCutInitialStateMap
  have noEmpty : first.remainder.incidence.emptyEndEdges = ∅ :=
    RawIncidence.section15Residual_up_replay_noEmpty allC run data wf
      data.incidence.toyCutInitialStateMap
      (RawIncidence.residual_exhaustion_changed nonempty exhausted)
  let last : data.incidence.Section15MacroSweepResult (fin.remaining \ w.minus) :=
    data.incidence.section15MacroSweeps allC fin.remaining
    first.remainder first.remainderWellFormed first.stateMap [(w.minus, .down)]
  have terminal := data.incidence.section15Residual_macros_finish allC fin.remaining
    first.remainder first.remainderWellFormed first.stateMap [(w.minus, .down)] .up
    (Or.inl noEmpty)
  change RawIncidence.Section15ResidualsHaveNoComponents
    (((RawIncidence.section15TransUpFinalMacro_remaining w exhausted) ▸ last :
      data.incidence.Section15MacroSweepResult (fin.remaining ∩ w.plus)).finish allC .up)
  exact (RawIncidence.section15Residual_cast_finish
    (RawIncidence.section15TransUpFinalMacro_remaining w exhausted) last allC .up).mpr terminal

/-- Both Option 1 directions have no residual native components. The
nonempty base forces their first actual macro cut, independently of
source empty edges, NoTwo, fullness, or physical goodness. -/
theorem section15Residual_optionOne (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule)
    {A : Finset data.incidence.Atom}
    (w : data.incidence.Section15TransversalWitness A) (nonempty : A.Nonempty)
    (direction : RawIncidence.Section15SweepDirection) :
    RawIncidence.Section15ResidualsHaveNoComponents
      (data.section15MaintrOptionOneExecution wf allC w direction) := by
  have changed : (RawIncidence.section15MaintrOptionOneMacros w direction).foldl
      (fun T op => T \ op.1) Finset.univ ≠ Finset.univ := by
    rw [RawIncidence.section15MaintrOptionOneMacros_remaining]
    obtain ⟨a, base⟩ := nonempty
    have outside : ∀ b ∈ w.plus ∪ w.minus, b ∉ A := by
      intro b member
      rw [w.cover] at member
      exact (Finset.mem_sdiff.mp member).2
    cases direction with
    | up =>
        intro equal
        change w.minus = Finset.univ at equal
        have member : a ∈ w.minus := by rw [equal]; exact Finset.mem_univ a
        exact outside a (Finset.mem_union_right _ member) base
    | down =>
        intro equal
        change w.plus = Finset.univ at equal
        have member : a ∈ w.plus := by rw [equal]; exact Finset.mem_univ a
        exact outside a (Finset.mem_union_left _ member) base
  let opposite : RawIncidence.Section15SweepDirection :=
    match direction with | .up => .down | .down => .up
  have result := data.incidence.section15Residual_macros_finish allC Finset.univ data wf
    data.incidence.toyCutInitialStateMap (RawIncidence.section15MaintrOptionOneMacros w direction)
    opposite (Or.inr changed)
  unfold section15MaintrOptionOneExecution
  dsimp only
  rw [RawIncidence.section15Residual_cast_finish]
  cases direction <;> simpa only [opposite] using result

end
end Boltzmann.Molecule.MoleculeData
