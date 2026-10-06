module

public import Boltzmann.Molecule.Cutting.ToyCutDownEncoding
public import Boltzmann.Molecule.Cutting.ToyCutMainActionShapes
public import Boltzmann.Molecule.Cutting.ToyCutMainExecution

/-!
# Actual DOWN outputs on the original incidence

Each supplied DOWN run selects atoms using the existing reversed UP relation.
The actual executor, state incidence map, port directions, and shape predicates
all use the original incidence `M`. No reversed `MoleculeData` is constructed.

The reversed algorithm's invariant proves membership of each actual cut and
is propagated along the supplied run. Empty selection steps are skipped;
each nonempty original cut yields one actual output in its recorded order.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

private theorem result_cast_outputs (M : RawIncidence) {S T : Finset M.Atom}
    (h : S = T) (ht : M.ToyCutMainResult T = M.ToyCutMainResult S)
    (result : M.ToyCutMainResult S) :
    (ht.mpr result).outputs = result.outputs := by
  subst T
  rfl

/-- The same encoded actual execution matches every nonempty original DOWN
entry in order, with equivalent elementary, four, and thirty-three shapes. -/
theorem ToyDownRun.toyCut_outputs_shapes (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {st fin : UpState M.toyReverse}
    {steps : List (UpState M.toyReverse × Finset M.Atom)}
    {ops : List (ToyMainAction M)} (run : M.ToyDownRun st steps fin)
    (paired : List.Forall₂ (fun entry op => op.atoms = entry.2 ∧
      op.refinement = (if entry.2 = ∅ then [] else [entry.2])) steps ops)
    (hinv : M.toyReverse.UpInvariant st)
    (data : MoleculeData) (hdata : data.WellFormed)
    (stateMap : (M.toyRefinementPiece st.remaining st.remaining).ToyCutIncidenceMap
      data.incidence) :
    List.Forall₂ (fun output entry =>
      (output.incidence.PieceIsElementary Finset.univ Finset.univ ↔
        M.PieceIsElementary entry.1.remaining entry.2) ∧
      (output.incidence.PieceIsFour Finset.univ Finset.univ ↔
        M.PieceIsFour entry.1.remaining entry.2) ∧
      (output.incidence.PieceIsThirtyThree Finset.univ Finset.univ ↔
        M.PieceIsThirtyThree entry.1.remaining entry.2))
      (M.toyCutMainActions hC st.remaining data hdata stateMap ops).outputs
      (steps.filter fun entry => decide (entry.2 ≠ ∅)) := by
  revert data
  revert hinv
  revert ops
  induction run with
  | nil st =>
      intro ops paired hinv data hdata stateMap
      have hops := List.forall₂_nil_left_iff.mp paired
      subst ops
      simp only [toyCutMainActions, List.filter_nil]
      exact List.Forall₂.nil
  | @cons st st' fin A steps step _ ih =>
      intro ops paired hinv data hdata stateMap
      obtain ⟨op, ops, hcode, hpaired, rfl⟩ := List.forall₂_cons_left_iff.mp paired
      have hatoms : op.atoms = A := hcode.1
      have ih' := ih hpaired (step.upInvariant hinv)
      by_cases hempty : A = ∅
      · have hopEmpty : op.atoms = ∅ := hcode.1.trans hempty
        have hremaining : st'.remaining = st.remaining := by
          simpa only [hempty, Finset.sdiff_empty] using toyUpStep_remaining_eq_sdiff step
        rw [hremaining] at ih'
        have hfold : ops.foldl (fun T op => T \ op.atoms) st.remaining =
            (op :: ops).foldl (fun T op => T \ op.atoms) st.remaining := by
          simp only [List.foldl_cons, hopEmpty, Finset.sdiff_empty]
        rw [toyCutMainActions, dite_eq_left hopEmpty]
        rw [result_cast_outputs M hfold (congrArg M.ToyCutMainResult hfold.symm)]
        simpa [hempty] using ih' data hdata stateMap
      · have hopNe : op.atoms ≠ ∅ := fun he => hempty (hcode.1.symm.trans he)
        have href : op.refinement = [A] := by
          simpa only [ite_eq_right hempty] using hcode.2
        have hpairwise : op.refinement.Pairwise Disjoint := by simp [href]
        have hcut : op.atoms ⊆ st.remaining := by
          rw [hcode.1]
          exact toyUpStep_cut_subset step hinv
        have hlocal := M.toyCutMainAction_shapes st.remaining stateMap hpath hC hdata
          st.focus st.anchor op hcut hpairwise
        rw [ite_eq_right hopNe] at hlocal
        have hlocal' : List.Forall₂ (fun output entry =>
            (output.incidence.PieceIsElementary Finset.univ Finset.univ ↔
              M.PieceIsElementary entry.1.remaining entry.2) ∧
            (output.incidence.PieceIsFour Finset.univ Finset.univ ↔
              M.PieceIsFour entry.1.remaining entry.2) ∧
            (output.incidence.PieceIsThirtyThree Finset.univ Finset.univ ↔
              M.PieceIsThirtyThree entry.1.remaining entry.2))
            (data.toyCutMacroExecution hdata
              (M.toyCutStateSelection st.remaining stateMap op.atoms)
              (op.refinement.dropLast.map
                (M.toyCutStateSelection st.remaining stateMap))).1
            [(st, A)] := by
          simpa only [ToyMainAction.entries, href, toyRefinementEntries,
            List.forall₂_cons_right_iff, List.forall₂_nil_right_iff] using hlocal
        rw [toyUpStep_remaining_eq_sdiff step, ← hatoms] at ih'
        let actualA := M.toyCutStateSelection st.remaining stateMap op.atoms
        let innerCuts := op.refinement.dropLast.map (M.toyCutStateSelection st.remaining stateMap)
        have hlater := ih' (data.toyCutMacroExecution hdata actualA innerCuts).2
          (data.toyCutMacroExecution_wellFormed hdata actualA innerCuts).2
          (M.toyCutStateTransition st.remaining stateMap hC hdata op.atoms)
        rw [toyCutMainActions, dite_eq_right hopNe]
        simpa [hempty] using List.rel_append hlocal' hlater

end
end Boltzmann.Molecule.RawIncidence
