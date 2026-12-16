module

public import Boltzmann.Molecule.Cutting.ToyTwoConnRun
public import Boltzmann.Molecule.Cutting.ToyCutMainActionShapes
public import Boltzmann.Molecule.Cutting.ToyCutMainExecution

/-!
# Actual Model III outputs through the existing main cut executor

Every supplied two-connection run and every position-preserving action
encoding are followed through their actual current remaining sets. The
existing carrier invariant supplies cut membership and propagates along the
same run. Empty control records are skipped; each nonempty cut has its one
original refinement, including the mixed lower/upper pair.

The actual outputs have the same elementary, four, and thirty-three shapes
as the nonempty original records, in order. The encoded actions need not
form a ToyMainRun, and no replacement run or numerical bound is asserted.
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

/-- The same encoded actual execution matches every nonempty original two-connection
entry in order, with equivalent elementary, four, and thirty-three shapes. -/
theorem ToyTwoConnRun.toyCut_outputs_shapes {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {U D : Finset M.Atom} {st fin : ToyTwoConnState M}
    {steps : List (ToyTwoConnState M × Finset M.Atom)}
    {ops : List (ToyMainAction M)} (run : M.ToyTwoConnRun U D st steps fin)
    (paired : List.Forall₂ (fun entry op => op.atoms = entry.2 ∧
      op.refinement = (if entry.2 = ∅ then [] else [entry.2])) steps ops)
    (hinv : M.ToyTwoConnCarrierInvariant U D st)
    (data : MoleculeData) (hdata : data.WellFormed)
    (stateMap : (M.toyRefinementPiece st.up.remaining st.up.remaining).ToyCutIncidenceMap
      data.incidence) :
    List.Forall₂ (fun output entry =>
      (output.incidence.PieceIsElementary Finset.univ Finset.univ ↔
        M.PieceIsElementary entry.1.remaining entry.2) ∧
      (output.incidence.PieceIsFour Finset.univ Finset.univ ↔
        M.PieceIsFour entry.1.remaining entry.2) ∧
      (output.incidence.PieceIsThirtyThree Finset.univ Finset.univ ↔
        M.PieceIsThirtyThree entry.1.remaining entry.2))
      (M.toyCutMainActions hC st.up.remaining data hdata stateMap ops).outputs
      ((steps.map fun entry => (entry.1.up, entry.2)).filter
        fun entry => decide (entry.2 ≠ ∅)) := by
  revert data
  revert hinv
  revert ops
  induction run with
  | nil st =>
      intro ops paired hinv data hdata stateMap
      have hops := List.forall₂_nil_left_iff.mp paired
      subst ops
      simp only [toyCutMainActions, List.map_nil, List.filter_nil]
      exact List.Forall₂.nil
  | @cons st st' fin A steps step _ ih =>
      intro ops paired hinv data hdata stateMap
      obtain ⟨op, ops, hcode, hpaired, rfl⟩ := List.forall₂_cons_left_iff.mp paired
      have hatoms : op.atoms = A := hcode.1
      have ih' := ih hpaired (step.carrierInvariant hinv)
      by_cases hempty : A = ∅
      · have hopEmpty : op.atoms = ∅ := hcode.1.trans hempty
        have hremaining : st'.up.remaining = st.up.remaining := by
          simpa only [hempty, Finset.sdiff_empty] using step.remaining_eq
        rw [hremaining] at ih'
        have hfold : ops.foldl (fun T op => T \ op.atoms) st.up.remaining =
            (op :: ops).foldl (fun T op => T \ op.atoms) st.up.remaining := by
          simp only [List.foldl_cons, hopEmpty, Finset.sdiff_empty]
        rw [toyCutMainActions, dite_eq_left hopEmpty]
        rw [result_cast_outputs M hfold (congrArg M.ToyCutMainResult hfold.symm)]
        simpa [hempty] using ih' data hdata stateMap
      · have hopNe : op.atoms ≠ ∅ := fun he => hempty (hcode.1.symm.trans he)
        have href : op.refinement = [A] := by
          simpa only [ite_eq_right hempty] using hcode.2
        have hpairwise : op.refinement.Pairwise Disjoint := by simp [href]
        have hcut : op.atoms ⊆ st.up.remaining := by
          rw [hcode.1]
          exact step.atoms_subset hinv
        have hentries : op.entries st.up = [(st.up, A)] := by
          simp only [ToyMainAction.entries, href, toyRefinementEntries]
        have hlocal := M.toyCutMainAction_shapes st.up.remaining stateMap hpath hC hdata
          st.up.focus st.up.anchor op hcut hpairwise
        change List.Forall₂ _ _ (op.entries st.up) at hlocal
        rw [ite_eq_right hopNe, hentries] at hlocal
        rw [step.remaining_eq, ← hatoms] at ih'
        let actualA := M.toyCutStateSelection st.up.remaining stateMap op.atoms
        let innerCuts := op.refinement.dropLast.map (M.toyCutStateSelection st.up.remaining stateMap)
        have hlater := ih' (data.toyCutMacroExecution hdata actualA innerCuts).2
          (data.toyCutMacroExecution_wellFormed hdata actualA innerCuts).2
          (M.toyCutStateTransition st.up.remaining stateMap hC hdata op.atoms)
        rw [toyCutMainActions, dite_eq_right hopNe]
        simpa [hempty] using List.rel_append hlocal hlater

end
end Boltzmann.Molecule.RawIncidence
