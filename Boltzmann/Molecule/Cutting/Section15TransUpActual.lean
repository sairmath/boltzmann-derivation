module

public import Boltzmann.Molecule.Cutting.Section15TransInvariantDual
public import Boltzmann.Molecule.Cutting.Section15MacroSweeps
public import Boltzmann.Molecule.Cutting.Section15TransActual

/-!
# Actual TRANSUP execution on original, unreversed molecules

Locked source: arXiv:2408.07818v3, Definition 15.5, page 182.
Only the selection relation is reversed. Every executed free/fixed cut
still acts on the original complete molecule and its literal atom map.
The final free macro is the nonempty original lower part with DOWN, then
UP acts directly on the saved actual upper remainder. Empty macro
selections do nothing. All inner atomless residuals are retained.
Execution and exhaustion do not assert the Proposition 15.6 count bounds.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section

/-- Control reversal does not reverse the actual free/fixed cut operation. -/
def section15UnreverseAction (M : RawIncidence) :
    ToyMainAction M.toyReverse → ToyMainAction M
  | .bookkeeping => .bookkeeping
  | .upperSingle n => .upperSingle n
  | .upperPair n p => .upperPair n p
  | .upperSplitPair n p => .upperSplitPair n p
  | .lowerSingle n => .lowerSingle n
  | .lowerGreedy (.pair r s) => .lowerGreedy (.pair r s)
  | .lowerGreedy (.triple r s t) => .lowerGreedy (.triple r s t)

theorem section15UnreverseAction_atoms (M : RawIncidence)
    (op : ToyMainAction M.toyReverse) : (M.section15UnreverseAction op).atoms = op.atoms := by
  cases op with
  | lowerGreedy greedy => cases greedy <;> rfl
  | _ => rfl

theorem section15UnreverseAction_refinement (M : RawIncidence)
    (op : ToyMainAction M.toyReverse) :
    (M.section15UnreverseAction op).refinement = op.refinement := by
  cases op with
  | lowerGreedy greedy => cases greedy <;> rfl
  | _ => rfl

/-- Encode a reversed central control step as the same original free cut. -/
theorem section15TransUpStep_exists_original_action {M : RawIncidence}
    {A Q C : Finset M.Atom} {st next : M.toyReverse.Section15TransState}
    (step : M.toyReverse.Section15TransDnStep A Q st C next) :
    ∃ op : ToyMainAction M, op.atoms = C ∧
      (op = .bookkeeping ∨ op.refinement = [C]) := by
  obtain ⟨op, atoms, unsplit⟩ := step.exists_actual_action
  refine ⟨M.section15UnreverseAction op, (M.section15UnreverseAction_atoms op).trans atoms, ?_⟩
  rcases unsplit with rfl | refinement
  · exact Or.inl rfl
  · exact Or.inr ((M.section15UnreverseAction_refinement op).trans refinement)

theorem section15TransUpRun_exists_original_actions {M : RawIncidence}
    {A Q : Finset M.Atom} {st fin : M.toyReverse.Section15TransState}
    {steps : List (M.toyReverse.Section15TransState × Finset M.Atom)}
    (run : M.toyReverse.Section15TransDnRun A Q st steps fin) :
    ∃ ops : List (ToyMainAction M), ops.map ToyMainAction.atoms = steps.map Prod.snd ∧
      ∀ op ∈ ops, op = .bookkeeping ∨ op.refinement = [op.atoms] := by
  induction run with
  | nil => exact ⟨[], rfl, by simp⟩
  | @cons st next fin C steps step _ ih =>
      obtain ⟨op, atoms, unsplit⟩ := section15TransUpStep_exists_original_action step
      obtain ⟨ops, shapes, rest⟩ := ih
      refine ⟨op :: ops, by simp only [List.map_cons, atoms, shapes], ?_⟩
      intro action member
      rcases List.mem_cons.mp member with rfl | member
      · simpa only [atoms] using unsplit
      · exact rest action member

/-- The original carrier, not a reversed molecule, is used by execution.
For arbitrary control states this constructs the exact surviving-carrier
fold. Exact per-step selection also uses the proved focus invariant, as
stated separately below; it is not inferred from this final carrier. -/
def section15TransUp_actual_replay (M : RawIncidence) (allC : M.IsCMolecule)
    {A Q : Finset M.Atom} {st fin : M.toyReverse.Section15TransState}
    {steps : List (M.toyReverse.Section15TransState × Finset M.Atom)}
    (run : M.toyReverse.Section15TransDnRun A Q st steps fin)
    (data : MoleculeData) (wf : data.WellFormed)
    (initialMap : (M.toyRefinementPiece st.remaining st.remaining).ToyCutIncidenceMap
      data.incidence) : M.ToyCutMainResult fin.remaining := by
  let ops := Classical.choose (section15TransUpRun_exists_original_actions run)
  have atoms := (Classical.choose_spec (section15TransUpRun_exists_original_actions run)).1
  have finalCarrier : ops.foldl (fun S op => S \ op.atoms) st.remaining = fin.remaining := by
    have original := run.remaining_fold
    rw [← atoms, List.foldl_map] at original
    exact original
  exact finalCarrier ▸ M.toyCutMainActions allC st.remaining data wf initialMap ops

/-- The surviving original upper atoms after the final free lower macro
are precisely the carrier of the subsequent direct UP sweep. -/
theorem section15TransUpFinalMacro_remaining {M : RawIncidence} {A S : Finset M.Atom}
    (w : M.Section15TransversalWitness A) (centralEmpty : A ∩ S = ∅) :
    S \ w.minus = S ∩ w.plus := by
  classical
  ext a
  have cover := Finset.ext_iff.mp w.cover a
  have disjoint : ¬(a ∈ w.plus ∧ a ∈ w.minus) := fun h =>
    (Finset.disjoint_left.mp w.disjoint) h.1 h.2
  have central := Finset.ext_iff.mp centralEmpty a
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and] at cover
  simp only [Finset.mem_inter, Finset.notMem_empty, iff_false] at central
  simp only [Finset.mem_sdiff, Finset.mem_inter]
  tauto

/-- Every invariant-valid reversed-control selection decodes to exactly
the recorded original atoms on the actual unreversed molecule. -/
theorem section15TransUpRun_actual_selection_exact {M : RawIncidence}
    {A Q : Finset M.Atom} {st fin : M.toyReverse.Section15TransState}
    {steps : List (M.toyReverse.Section15TransState × Finset M.Atom)}
    (run : M.toyReverse.Section15TransDnRun A Q st steps fin)
    (inv : M.toyReverse.Section15TransInvariant A st)
    (entry : M.toyReverse.Section15TransState × Finset M.Atom) (member : entry ∈ steps)
    (data : MoleculeData)
    (stateMap : (M.toyRefinementPiece entry.1.remaining entry.1.remaining).ToyCutIncidenceMap
      data.incidence) :
    (M.toyCutStateSelection entry.1.remaining stateMap entry.2).image
      (fun a => (M.toyFreeAtomEquiv entry.1.remaining (stateMap.atoms.symm a)).1) = entry.2 :=
  M.toyCutStateSelection_original entry.1.remaining stateMap entry.2
    (run.cuts_live inv entry member)

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

/-- Complete the actual reversed-control prefix with the literal dual
terminal sweeps, without reversing the output molecule's data. -/
def section15TransUpExecutionFromPrefix (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule)
    {A Q : Finset data.incidence.Atom}
    (w : data.incidence.Section15TransversalWitness A)
    {fin : data.incidence.toyReverse.Section15TransState}
    {steps : List (data.incidence.toyReverse.Section15TransState × Finset data.incidence.Atom)}
    (run : data.incidence.toyReverse.Section15TransDnRun A Q
      data.incidence.toyReverse.section15InitialTransState steps fin)
    (centralEmpty : A ∩ fin.remaining = ∅) :
    data.incidence.Section15MacroSweepResult ∅ := by
  let first := data.incidence.section15TransUp_actual_replay allC run data wf
    data.incidence.toyCutInitialStateMap
  let last := data.incidence.section15MacroSweeps allC fin.remaining
    first.remainder first.remainderWellFormed first.stateMap
    [(w.minus, .down)]
  let upper : data.incidence.Section15MacroSweepResult (fin.remaining ∩ w.plus) :=
    RawIncidence.section15TransUpFinalMacro_remaining w centralEmpty ▸ last
  let terminal := upper.finish allC .up
  exact
    { outputs := first.outputs ++ terminal.outputs
      sweepRemainders := terminal.sweepRemainders
      remainder := terminal.remainder
      outputsWellFormed := by
        intro output member
        rcases List.mem_append.mp member with member | member
        · exact first.outputsWellFormed output member
        · exact terminal.outputsWellFormed output member
      sweepRemaindersWellFormed := terminal.sweepRemaindersWellFormed
      sweepRemaindersAtomless := terminal.sweepRemaindersAtomless
      remainderWellFormed := terminal.remainderWellFormed
      stateMap := terminal.stateMap }

theorem section15TransUp_exists_complete_execution (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule)
    (orientation : data.incidence.BondOrientationWellFormed)
    {A : Finset data.incidence.Atom}
    (w : data.incidence.Section15TransversalWitness A)
    (full : data.incidence.IsFull) :
    ∃ steps fin,
      ∃ run : data.incidence.Section15TransUpPrefixRun orientation A
        data.incidence.toyReverse.section15InitialTransState steps fin,
      ∃ exhausted : A ∩ fin.remaining = ∅,
      steps.length ≤ 2 * data.incidence.atomCount + 1 ∧
      (data.section15TransUpExecutionFromPrefix wf allC w run exhausted).remainder.incidence.atomCount = 0 := by
  obtain ⟨steps, fin, run, exhausted, length, _, _⟩ :=
    RawIncidence.section15TransUp_exists_complete_prefix wf.linePathWellFormed
      wf.parentAcyclic allC wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts
      orientation w full
  exact ⟨steps, fin, run, exhausted, length,
    (data.section15TransUpExecutionFromPrefix wf allC w run exhausted).remainder_atomCount⟩

end
end Boltzmann.Molecule.MoleculeData
