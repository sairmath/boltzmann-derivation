module

public import Boltzmann.Molecule.Cutting.ToyCutMainActionGoodness
public import Boltzmann.Molecule.Cutting.ToyCutMainReaders
public import Boltzmann.Molecule.Cutting.ToyCutStateLayers
public import Boltzmann.Molecule.Cutting.ToyCutStateReaders
public import Boltzmann.Molecule.Cutting.ToyRefinementEntries

/-!
# Definition 9.4 along the same actual macro-first run

The literal composed readers of the existing cut execution carry one
original support to every output. Their goodness is matched position by
position with the original legal run. The induction preserves original
atom layers and port variables in the saved outer fixed remainder. No
output support or goodness condition is assumed at a later state.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

/-- Each decorated actual output has exactly the Definition 9.4 goodness
of its corresponding original entry on the same original support. -/
theorem ToyMainRun.toyCut_outputs_goodThirtyThree {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {kind : ToyMainKind} {U D X : Finset M.Atom} (hdis : Disjoint U D)
    {st fin : ToyMainState M} {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun kind U D X st steps fin)
    (hf : st.up.focus ⊆ st.up.remaining ∩ U)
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
      (M.toyCutMainActionsReaders hC st.up.remaining data hdata stateMap
        (steps.map Prod.snd) M d reader).1
      (toyMainEntries steps) := by
  revert data
  revert hf
  induction run with
  | nil st =>
      intro hf data hdata stateMap reader hReader hLayer
      simp only [List.map_nil, toyCutMainActionsReaders, toyMainEntries, List.flatMap_nil]
      exact List.Forall₂.nil
  | @cons st st' fin op steps step run ih =>
      intro hf data hdata stateMap reader hReader hLayer
      have hlocal := M.toyCutMainAction_goodThirtyThree st.up.remaining stateMap
        hpath hC hdata layers d reader hReader hLayer epsilon support st.up.focus
        st.up.anchor op (step.atoms_subset hf) (step.refinement_pairwise hdis hf)
      have ih' := ih (step.focus_subset hdis hf)
      simp only [List.map_cons, toyMainEntries, List.flatMap_cons]
      by_cases hempty : op.atoms = ∅
      · simp only [ite_eq_left hempty] at hlocal
        have hentries : op.entries st.up = [] := List.forall₂_nil_left_iff.mp hlocal
        have hremaining : st'.up.remaining = st.up.remaining := by
          simpa only [hempty, Finset.sdiff_empty] using step.remaining_eq
        rw [hremaining] at ih'
        rw [hentries, List.nil_append, toyCutMainActionsReaders, ite_eq_left hempty]
        exact ih' data hdata stateMap reader hReader hLayer
      · simp only [ite_eq_right hempty] at hlocal
        rw [step.remaining_eq] at ih'
        let A := M.toyCutStateSelection st.up.remaining stateMap op.atoms
        have hlater := ih' (data.toyCutOutput hdata A false)
          (data.toyCutOutput_wellFormed hdata A false)
          (M.toyCutStateTransition st.up.remaining stateMap hC hdata op.atoms)
          (data.toyCutOutputReader hdata A false d ∘ reader)
          (M.toyCutStateTransition_reader_port st.up.remaining stateMap d reader hReader
            hC hdata op.atoms)
          (M.toyCutStateTransition_atomLayer st.up.remaining layers stateMap hC hdata
            hLayer op.atoms)
        rw [toyCutMainActionsReaders, ite_eq_right hempty]
        exact List.rel_append hlocal hlater

end
end Boltzmann.Molecule.RawIncidence
