module

public import Boltzmann.Molecule.Cutting.Section15OptionOneWeakGoodNativeTransport
public import Boltzmann.Molecule.Cutting.Section15ActualSweep

/-!
# The actual UP reader chain carries original piece certificates

Source: Definition 15.9 Option 1 and Proposition 15.10(1).
Each certificate is constructed from the actual current-state free map
and composed cut reader. Empty bookkeeping steps emit nothing. Forgetting
the readers recovers the existing actual output list without a new replay.
This generic UP-carrier result is later decoded to the original base.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

theorem ToyUpRun.section15_actual_read_piece_certificates
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule) (d : ℕ)
    {st fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    {ops : List (ToyMainAction M)} (run : M.ToyUpRun st steps fin)
    (paired : List.Forall₂ (fun entry op => op.atoms = entry.2 ∧
      op.refinement = (if entry.2 = ∅ then [] else [entry.2])) steps ops)
    (inv : M.UpInvariant st) (data : MoleculeData) (wf : data.WellFormed)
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
        List.filter_cons, show decide (((st, C) : UpState M × Finset M.Atom).2 ≠ ∅) = true
          from decide_eq_true empty, ite_true, actualC, freeReader, fixedReader, nextMap]
        using List.Forall₂.cons head' later'

end
end Boltzmann.Molecule.RawIncidence
