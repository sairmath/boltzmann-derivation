module

public import Boltzmann.Molecule.Cutting.ToyCutMainActionShapes
public import Boltzmann.Molecule.Cutting.ToyCutMainExecution
public import Boltzmann.Molecule.Cutting.ToyRefinementEntries

/-!
# Positional shape correspondence along the same actual main run

Every actual emitted molecule is matched, in execution order, to its original
refined entry. The proof follows the supplied legal run and the actual saved
fixed remainder, using the current original-atom map at each step. It proves
the three shape equivalences before any filtered counts are taken. It does
not choose a different run or assert a quantitative Model I bound.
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

/-- Actual macro-first outputs and original refined entries have the same
elementary, `{4}`, and `{33}` shapes, at every position of the supplied run. -/
theorem ToyMainRun.toyCut_outputs_shapes {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {kind : ToyMainKind} {U D X : Finset M.Atom} (hdis : Disjoint U D)
    {st fin : ToyMainState M} {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun kind U D X st steps fin)
    (hf : st.up.focus ⊆ st.up.remaining ∩ U)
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
      (M.toyCutMainActions hC st.up.remaining data hdata stateMap
        (steps.map Prod.snd)).outputs
      (toyMainEntries steps) := by
  revert data
  revert hf
  induction run with
  | nil st =>
      intro hf data hdata stateMap
      rw [List.map_nil, toyCutMainActions]
      simp only [toyMainEntries, List.flatMap_nil]
      exact List.Forall₂.nil
  | @cons st st' fin op steps step run ih =>
      intro hf data hdata stateMap
      have hlocal := M.toyCutMainAction_shapes st.up.remaining stateMap hpath hC hdata
        st.up.focus st.up.anchor op (step.atoms_subset hf) (step.refinement_pairwise hdis hf)
      have ih' := ih (step.focus_subset hdis hf)
      simp only [toyMainEntries, List.flatMap_cons]
      rw [List.map_cons]
      by_cases hempty : op.atoms = ∅
      · simp only [ite_eq_left hempty] at hlocal
        have hentries : op.entries st.up = [] := List.forall₂_nil_left_iff.mp hlocal
        rw [hentries, List.nil_append]
        have hremaining : st'.up.remaining = st.up.remaining := by
          simpa only [hempty, Finset.sdiff_empty] using step.remaining_eq
        rw [hremaining] at ih'
        have hfold : (steps.map Prod.snd).foldl (fun T op => T \ op.atoms) st.up.remaining =
            (op :: steps.map Prod.snd).foldl (fun T op => T \ op.atoms) st.up.remaining := by
          simp only [List.foldl_cons, hempty, Finset.sdiff_empty]
        rw [toyCutMainActions, dite_eq_left hempty]
        rw [result_cast_outputs M hfold (congrArg M.ToyCutMainResult hfold.symm)]
        exact ih' data hdata stateMap
      · simp only [ite_eq_right hempty] at hlocal
        rw [step.remaining_eq] at ih'
        let A := M.toyCutStateSelection st.up.remaining stateMap op.atoms
        let innerCuts := op.refinement.dropLast.map
          (M.toyCutStateSelection st.up.remaining stateMap)
        have hlater := ih' (data.toyCutMacroExecution hdata A innerCuts).2
          (data.toyCutMacroExecution_wellFormed hdata A innerCuts).2
          (M.toyCutStateTransition st.up.remaining stateMap hC hdata op.atoms)
        rw [toyCutMainActions, dite_eq_right hempty]
        exact List.rel_append hlocal hlater

end
end Boltzmann.Molecule.RawIncidence
