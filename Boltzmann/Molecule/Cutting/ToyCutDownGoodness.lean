module

public import Boltzmann.Molecule.Cutting.ToyCutDownEncoding
public import Boltzmann.Molecule.Cutting.ToyCutMainActionGoodness
public import Boltzmann.Molecule.Cutting.ToyCutMainReaders
public import Boltzmann.Molecule.Cutting.ToyCutStateLayers
public import Boltzmann.Molecule.Cutting.ToyCutStateReaders

/-!
# Original-direction goodness for actual DOWN outputs

Locked source: Definition 11.10, Proposition 11.12 and Remark 11.25(1),
printed pages 108--110 and 123. DOWN reverses the algorithm's parent-order
selection tests. The actual cuts here use the original complete molecule,
port directions, atom layers and associated-variable readers throughout.

Every nonempty recorded cut is related in order to its actual output on
one common original support. Empty control steps emit no molecule. The
saved fixed remainder and its literal composed reader are propagated at
each step; no goodness predicate is transported through direction reversal.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

/-- Replaying the exact encoded DOWN cuts carries the goodness of every
nonempty original entry to its actual complete output, in the same order. -/
theorem ToyDownRun.toyCut_outputs_goodThirtyThree {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {st fin : UpState M.toyReverse} {steps : List (UpState M.toyReverse × Finset M.Atom)}
    (run : M.ToyDownRun st steps fin) {ops : List (ToyMainAction M)}
    (paired : List.Forall₂ (fun entry op => op.atoms = entry.2 ∧
      op.refinement = (if entry.2 = ∅ then [] else [entry.2])) steps ops)
    (hinv : M.toyReverse.UpInvariant st)
    (data : MoleculeData) (hdata : data.WellFormed)
    (stateMap : (M.toyRefinementPiece st.remaining st.remaining).ToyCutIncidenceMap
      data.incidence)
    (layers : LayerData M) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d M →
      Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (hReader : ∀ (p : (M.toyRefinementPiece st.remaining st.remaining).Port)
      (z : Definition73AllEdgeRealAssociatedVariables d M),
      (reader z).1 (data.incidence.portEdge (stateMap.ports p)) =
        z.1 (M.portEdge (M.toyFreePortEquiv st.remaining p).val) ∧
      (reader z).2 (data.incidence.portAtom (stateMap.ports p)) =
        z.2 (M.portAtom (M.toyFreePortEquiv st.remaining p).val))
    (hLayer : ∀ a : (M.toyRefinementPiece st.remaining st.remaining).Atom,
      (data.layers.atomLayer (stateMap.atoms a)).val =
        (layers.atomLayer (M.toyFreeAtomEquiv st.remaining a).val).val)
    (epsilon : ℝ) (support : Set (Definition73AllEdgeRealAssociatedVariables d M)) :
    List.Forall₂ (fun (output : ToyCutReadOutput M d) entry =>
      output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
        (output.2 '' support) Finset.univ Finset.univ ↔
      M.ToyGoodThirtyThree layers d epsilon support entry.1.remaining entry.2)
      (M.toyCutMainActionsReaders hC st.remaining data hdata stateMap ops M d reader).1
      (steps.filter fun entry => decide (entry.2 ≠ ∅)) := by
  revert data
  revert hinv
  revert ops
  induction run with
  | nil st =>
      intro ops paired hinv data hdata stateMap reader hReader hLayer
      have hops : ops = [] := List.forall₂_nil_left_iff.mp paired
      subst ops
      simp only [toyCutMainActionsReaders, List.filter_nil]
      exact List.Forall₂.nil
  | @cons st st' fin A steps step run ih =>
      intro ops paired hinv data hdata stateMap reader hReader hLayer
      obtain ⟨op, rest, hhead, hpaired, hops⟩ := List.forall₂_cons_left_iff.mp paired
      subst ops
      obtain ⟨hatoms, hrefinement⟩ := hhead
      change op.atoms = A at hatoms
      change op.refinement = (if A = ∅ then [] else [A]) at hrefinement
      have hAS : op.atoms ⊆ st.remaining := hatoms ▸ toyUpStep_cut_subset step hinv
      have hdis : op.refinement.Pairwise Disjoint := by
        rw [hrefinement]
        split <;> simp
      have hlocal := M.toyCutMainAction_goodThirtyThree st.remaining stateMap
        hpath hC hdata layers d reader hReader hLayer epsilon support st.focus
        st.anchor op hAS hdis
      have ih' := ih hpaired (step.upInvariant hinv)
      by_cases hempty : A = ∅
      · have hop : op.atoms = ∅ := hatoms.trans hempty
        have hremaining : st'.remaining = st.remaining := by
          simpa only [hempty, Finset.sdiff_empty] using toyUpStep_remaining_eq_sdiff step
        rw [hremaining] at ih'
        simp only [List.filter_cons, hempty, ne_eq, not_true_eq_false, decide_false,
          Bool.false_eq_true, ↓reduceIte]
        rw [toyCutMainActionsReaders, ite_eq_left hop]
        exact ih' data hdata stateMap reader hReader hLayer
      · have hop : op.atoms ≠ ∅ := fun h => hempty (hatoms.symm.trans h)
        have hentries : op.entries (⟨st.remaining, st.focus, st.anchor⟩ : UpState M) =
            [(⟨st.remaining, st.focus, st.anchor⟩, A)] := by
          simp only [ToyMainAction.entries, hrefinement, ite_eq_right hempty,
            toyRefinementEntries]
        change List.Forall₂ _ _
          (op.entries (⟨st.remaining, st.focus, st.anchor⟩ : UpState M)) at hlocal
        simp only [ite_eq_right hop, hentries] at hlocal
        have hlocalDown : List.Forall₂ (fun (output : ToyCutReadOutput M d) entry =>
            output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
              (output.2 '' support) Finset.univ Finset.univ ↔
            M.ToyGoodThirtyThree layers d epsilon support entry.1.remaining entry.2)
            (data.toyCutMacroExecutionReaders hdata
              (M.toyCutStateSelection st.remaining stateMap op.atoms)
              (op.refinement.dropLast.map (M.toyCutStateSelection st.remaining stateMap))
              M d reader).1 [(st, A)] := by
          simpa only [List.forall₂_cons_right_iff, List.forall₂_nil_right_iff] using hlocal
        rw [toyUpStep_remaining_eq_sdiff step, ← hatoms] at ih'
        let B := M.toyCutStateSelection st.remaining stateMap op.atoms
        have hlater := ih' (data.toyCutOutput hdata B false)
          (data.toyCutOutput_wellFormed hdata B false)
          (M.toyCutStateTransition st.remaining stateMap hC hdata op.atoms)
          (data.toyCutOutputReader hdata B false d ∘ reader)
          (M.toyCutStateTransition_reader_port st.remaining stateMap d reader hReader
            hC hdata op.atoms)
          (M.toyCutStateTransition_atomLayer st.remaining layers stateMap hC hdata
            hLayer op.atoms)
        simp only [List.filter_cons, hempty, ne_eq, not_false_eq_true, decide_true,
          ↓reduceIte]
        rw [toyCutMainActionsReaders, ite_eq_right hop]
        exact List.rel_append hlocalDown hlater

end
end Boltzmann.Molecule.RawIncidence
