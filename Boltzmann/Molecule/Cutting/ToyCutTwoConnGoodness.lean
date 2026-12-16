module

public import Boltzmann.Molecule.Cutting.ToyTwoConnRun
public import Boltzmann.Molecule.Cutting.ToyCutMainActionGoodness
public import Boltzmann.Molecule.Cutting.ToyCutMainReaders
public import Boltzmann.Molecule.Cutting.ToyCutStateLayers
public import Boltzmann.Molecule.Cutting.ToyCutStateReaders

/-!
# Actual two-connection goodness from one original support

The original two-phase two-connection steps are replayed by the existing actual cut executor using
their exact atom sets and singleton refinements. Only empty administrative
records are omitted from the emitted outputs. At each step the saved fixed
remainder retains the original atom layers and the literal composed reader.
The result is pointwise Definition 9.4 equivalence on the same original
support, with no assumption about goodness of later outputs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

/-- Replaying every encoded lower cut and final UP cut carries the goodness of every
nonempty original entry to its actual complete output, in the same order. -/
theorem ToyTwoConnRun.toyCut_outputs_goodThirtyThree {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {U D : Finset M.Atom} {st fin : ToyTwoConnState M}
    {steps : List (ToyTwoConnState M × Finset M.Atom)}
    (run : M.ToyTwoConnRun U D st steps fin) {ops : List (ToyMainAction M)}
    (paired : List.Forall₂ (fun entry op => op.atoms = entry.2 ∧
      op.refinement = (if entry.2 = ∅ then [] else [entry.2])) steps ops)
    (hinv : M.ToyTwoConnCarrierInvariant U D st)
    (data : MoleculeData) (hdata : data.WellFormed)
    (stateMap : (M.toyRefinementPiece st.up.remaining st.up.remaining).ToyCutIncidenceMap
      data.incidence)
    (layers : LayerData M) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d M →
      Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (hReader : ∀ (p : (M.toyRefinementPiece st.up.remaining st.up.remaining).Port)
      (z : Definition73AllEdgeRealAssociatedVariables d M),
      (reader z).1 (data.incidence.portEdge (stateMap.ports p)) =
        z.1 (M.portEdge (M.toyFreePortEquiv st.up.remaining p).val) ∧
      (reader z).2 (data.incidence.portAtom (stateMap.ports p)) =
        z.2 (M.portAtom (M.toyFreePortEquiv st.up.remaining p).val))
    (hLayer : ∀ a : (M.toyRefinementPiece st.up.remaining st.up.remaining).Atom,
      (data.layers.atomLayer (stateMap.atoms a)).val =
        (layers.atomLayer (M.toyFreeAtomEquiv st.up.remaining a).val).val)
    (epsilon : ℝ) (support : Set (Definition73AllEdgeRealAssociatedVariables d M)) :
    List.Forall₂ (fun (output : ToyCutReadOutput M d) entry =>
      output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
        (output.2 '' support) Finset.univ Finset.univ ↔
      M.ToyGoodThirtyThree layers d epsilon support entry.1.remaining entry.2)
      (M.toyCutMainActionsReaders hC st.up.remaining data hdata stateMap ops M d reader).1
      ((steps.map fun entry => (entry.1.up, entry.2)).filter
        fun entry => decide (entry.2 ≠ ∅)) := by
  revert data
  revert hinv
  revert ops
  induction run with
  | nil st =>
      intro ops paired hinv data hdata stateMap reader hReader hLayer
      have hops : ops = [] := List.forall₂_nil_left_iff.mp paired
      subst ops
      simp only [toyCutMainActionsReaders, List.map_nil, List.filter_nil]
      exact List.Forall₂.nil
  | @cons st st' fin A steps step run ih =>
      intro ops paired hinv data hdata stateMap reader hReader hLayer
      obtain ⟨op, rest, hhead, hpaired, hops⟩ := List.forall₂_cons_left_iff.mp paired
      subst ops
      obtain ⟨hatoms, hrefinement⟩ := hhead
      change op.atoms = A at hatoms
      change op.refinement = (if A = ∅ then [] else [A]) at hrefinement
      have hAS : op.atoms ⊆ st.up.remaining := hatoms ▸ step.atoms_subset hinv
      have hdis : op.refinement.Pairwise Disjoint := by
        rw [hrefinement]
        split <;> simp
      have hlocal := M.toyCutMainAction_goodThirtyThree st.up.remaining stateMap
        hpath hC hdata layers d reader hReader hLayer epsilon support st.up.focus
        st.up.anchor op hAS hdis
      have ih' := ih hpaired (step.carrierInvariant hinv)
      by_cases hempty : A = ∅
      · have hop : op.atoms = ∅ := hatoms.trans hempty
        have hremaining : st'.up.remaining = st.up.remaining := by
          simpa only [hempty, Finset.sdiff_empty] using step.remaining_eq
        rw [hremaining] at ih'
        simp only [List.map_cons, List.filter_cons, hempty, ne_eq, not_true_eq_false, decide_false,
          Bool.false_eq_true, ↓reduceIte]
        rw [toyCutMainActionsReaders, ite_eq_left hop]
        exact ih' data hdata stateMap reader hReader hLayer
      · have hop : op.atoms ≠ ∅ := fun h => hempty (hatoms.symm.trans h)
        have hentries : op.entries st.up = [(st.up, A)] := by
          simp only [ToyMainAction.entries, hrefinement, ite_eq_right hempty,
            toyRefinementEntries]
        change List.Forall₂ _ _ (op.entries st.up) at hlocal
        simp only [ite_eq_right hop, hentries] at hlocal
        rw [step.remaining_eq, ← hatoms] at ih'
        let B := M.toyCutStateSelection st.up.remaining stateMap op.atoms
        have hlater := ih' (data.toyCutOutput hdata B false)
          (data.toyCutOutput_wellFormed hdata B false)
          (M.toyCutStateTransition st.up.remaining stateMap hC hdata op.atoms)
          (data.toyCutOutputReader hdata B false d ∘ reader)
          (M.toyCutStateTransition_reader_port st.up.remaining stateMap d reader hReader
            hC hdata op.atoms)
          (M.toyCutStateTransition_atomLayer st.up.remaining layers stateMap hC hdata
            hLayer op.atoms)
        simp only [List.map_cons, List.filter_cons, hempty, ne_eq, not_false_eq_true, decide_true,
          ↓reduceIte]
        rw [toyCutMainActionsReaders, ite_eq_right hop]
        exact List.rel_append hlocal hlater

end
end Boltzmann.Molecule.RawIncidence
