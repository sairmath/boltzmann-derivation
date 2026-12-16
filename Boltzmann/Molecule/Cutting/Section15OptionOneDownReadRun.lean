module

public import Boltzmann.Molecule.Cutting.Section15OptionOneWeakGoodReadRun
public import Boltzmann.Molecule.Cutting.Section15OptionOneFullWeakGain

/-!
# DOWN certificates on the original actual complete-output reader chain

Source: Definition 15.9 Option 1, dual sweep of Definition 12.1.
The reversed raw incidence is used only to express the existing DOWN
step relation and its live-set invariant. All maps, cuts, complete outputs,
and readers in this theorem belong to the ORIGINAL unreversed incidence
and complete molecule. No reversed complete output is substituted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical

theorem ToyDownRun.section15_actual_read_piece_certificates
    (M : RawIncidence) (path : M.LinePathWellFormed) (allC : M.IsCMolecule) (d : ℕ)
    {st fin : UpState M.toyReverse} {steps : List (UpState M.toyReverse × Finset M.Atom)}
    {ops : List (ToyMainAction M)} (run : M.ToyDownRun st steps fin)
    (paired : List.Forall₂ (fun entry op => op.atoms = entry.2 ∧
      op.refinement = (if entry.2 = ∅ then [] else [entry.2])) steps ops)
    (inv : M.toyReverse.UpInvariant st) (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece st.remaining st.remaining).ToyCutIncidenceMap data.incidence)
    (reader : Definition73AllEdgeRealAssociatedVariables d M →
      Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (hReader : ∀ (p : (M.toyRefinementPiece st.remaining st.remaining).Port)
      (z : Definition73AllEdgeRealAssociatedVariables d M),
      (reader z).1 (data.incidence.portEdge (stateMap.ports p)) =
        z.1 (M.portEdge (M.toyFreePortEquiv st.remaining p).val) ∧
      (reader z).2 (data.incidence.portAtom (stateMap.ports p)) =
        z.2 (M.portAtom (M.toyFreePortEquiv st.remaining p).val)) :
    List.Forall₂ (fun output entry =>
      Nonempty (M.Section15WeakReadPiece d (entry.1.remaining, entry.2) output))
      (M.toyCutMainActionsReaders allC st.remaining data wf stateMap ops M d reader).1
      (steps.filter fun entry => decide (entry.2 ≠ ∅)) := by
  revert data
  revert inv
  revert ops
  induction run with
  | nil st =>
    intro ops paired inv data wf stateMap reader hReader
    have equal := List.forall₂_nil_left_iff.mp paired
    subst ops
    simp only [toyCutMainActionsReaders, List.filter_nil]
    exact List.Forall₂.nil
  | @cons st next fin C steps step tail ih =>
    intro ops paired inv data wf stateMap reader hReader
    obtain ⟨op, ops, code, pairedTail, rfl⟩ := List.forall₂_cons_left_iff.mp paired
    have atoms : op.atoms = C := code.1
    have later := ih pairedTail (step.upInvariant inv)
    by_cases empty : C = ∅
    · have hop := atoms.trans empty
      have sameState : next.remaining = st.remaining := by
        simpa only [empty, Finset.sdiff_empty] using toyUpStep_remaining_eq_sdiff step
      rw [sameState] at later
      rw [toyCutMainActionsReaders, ite_eq_left hop]
      simpa [empty] using later data wf stateMap reader hReader
    · have hop : op.atoms ≠ ∅ := fun h => empty (atoms.symm.trans h)
      have refinement : op.refinement = [op.atoms] := by
        rw [atoms]
        simpa only [ite_eq_right empty] using code.2
      have inside : op.atoms ⊆ st.remaining := by rw [atoms]; exact toyUpStep_cut_subset step inv
      rw [toyUpStep_remaining_eq_sdiff step, ← atoms] at later
      let actualC := M.toyCutStateSelection st.remaining stateMap op.atoms
      let fixedReader := data.toyCutOutputReader wf actualC false d ∘ reader
      let freeReader := data.toyCutOutputReader wf actualC true d ∘ reader
      let nextMap := M.toyCutStateTransition st.remaining stateMap allC wf op.atoms
      have later' := later (data.toyCutOutput wf actualC false)
        (data.toyCutOutput_wellFormed wf actualC false) nextMap fixedReader
        (M.toyCutStateTransition_reader_port st.remaining stateMap d reader hReader allC wf op.atoms)
      have head : Nonempty (M.Section15WeakReadPiece d (st.remaining, op.atoms)
          ⟨data.toyCutOutput wf actualC true, freeReader⟩) := by
        exact ⟨⟨inside, M.toyCutStateFreeMap st.remaining stateMap path allC wf op.atoms inside,
          M.toyCutStateFreeMap_reader_port st.remaining stateMap d reader hReader path allC wf op.atoms inside⟩⟩
      have head' : Nonempty (M.Section15WeakReadPiece d (st.remaining, C)
          ⟨data.toyCutOutput wf actualC true, freeReader⟩) := by
        simpa only [atoms] using head
      rw [toyCutMainActionsReaders, ite_eq_right hop]
      simpa only [refinement, List.dropLast_singleton, List.map_nil,
        MoleculeData.toyCutMacroExecutionReaders, MoleculeData.toyCutExecutionReaders,
        List.nil_append, List.singleton_append, MoleculeData.toyCutMacroExecution,
        List.filter_cons, show decide (((st, C) : UpState M.toyReverse × Finset M.Atom).2 ≠ ∅) = true
          from decide_eq_true empty, ite_true, actualC, freeReader, fixedReader, nextMap]
        using List.Forall₂.cons head' later'

/-- Only the raw local witness is dualized; its source coordinates and
earlier records are identical. This is not a complete-output reversal. -/
theorem section15Reverse_weakGoodThree (M : RawIncidence) (allC : M.IsCMolecule)
    (d : ℕ) (epsilon : ℝ) (support : Set (Definition73AllEdgeRealAssociatedVariables d M))
    (prior : List (Finset M.Atom × Finset M.Atom)) (S : Finset M.Atom) (a : M.Atom) :
    M.toyReverse.Section15WeakGoodThree d epsilon support prior S a ↔
      M.Section15WeakGoodThree d epsilon support prior S a := by
  simp only [Section15WeakGoodThree, M.toyReverse_pieceIsThree allC,
    M.toyReverse_fixedPiecePortsAt allC, M.toyReverse_piecePortForm allC]

end
end Boltzmann.Molecule.RawIncidence
