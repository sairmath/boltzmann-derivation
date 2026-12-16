module

public import Boltzmann.Molecule.Cutting.ToyCutThreeCompGoodness
public import Boltzmann.Molecule.Cutting.ToyCutThreeCompShapes
public import Boltzmann.Molecule.Cutting.ToyGoodnessModelII

/-!
# Good actual 3COMPUP outputs from a saved current molecule

The supplied original three-component run is replayed on the supplied
actual current state. Both use the same surviving original atom carrier;
it can be the upper set after the initial Model II cut. Every output reader
has the original source domain, so all support images include the initial
cut and every subsequent sweep and cleanup cut in their actual order.

Original uniform goodness is applied at each chronological original cut.
Only after its pointwise shape and Definition 9.4 correspondence is proved
do we identify the actual good count with the original thirty-three count.
No initial-state restriction or target-goodness assumption is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

private theorem exists_related {α β : Type} {R : α → β → Prop}
    {xs : List α} {ys : List β} (paired : List.Forall₂ R xs ys) :
    ∀ x ∈ xs, ∃ y ∈ ys, R x y := by
  induction paired with
  | nil => simp
  | @cons x y xs ys h _ ih =>
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨y, List.mem_cons_self .., h⟩
      · obtain ⟨b, hb, hab⟩ := ih a ha
        exact ⟨b, List.mem_cons_of_mem _ hb, hab⟩

/-- The supplied current-state correspondence carries the same original
uniform goodness to every actual thirty-three output of the supplied
3COMPUP run, with exact equality of that run's original output counter. -/
theorem ToyThreeCompRun.toyCut_actual_good_outputs {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {st fin : ToyThreeCompState M}
    {steps : List (ToyThreeCompState M × Finset M.Atom)}
    (run : M.ToyThreeCompRun st steps fin) {ops : List (ToyMainAction M)}
    (paired : List.Forall₂ (fun entry op => op.atoms = entry.2 ∧
      op.refinement = (if entry.2 = ∅ then [] else [entry.2])) steps ops)
    (hinv : st.up.focus ⊆ st.up.remaining)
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
    (epsilon : ℝ) (support : Set (Definition73AllEdgeRealAssociatedVariables d M))
    (hgood : M.ToyAllThirtyThreeGood layers d epsilon support) :
    let outputs := (M.toyCutMainActionsReaders hC st.up.remaining
      data hdata stateMap ops M d reader).1
    (∀ output ∈ outputs,
      output.1.incidence.PieceIsThirtyThree Finset.univ Finset.univ →
      output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
        (output.2 '' support) Finset.univ Finset.univ) ∧
    (outputs.filter fun output => decide
      (output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
        (output.2 '' support) Finset.univ Finset.univ)).length =
      M.toyUpCount M.PieceIsThirtyThree
        (steps.map fun entry => (entry.1.up, entry.2)) := by
  let projected := steps.map fun entry => (entry.1.up, entry.2)
  have good := run.toyCut_outputs_goodThirtyThree
    hpath hC paired hinv
    data hdata stateMap layers d reader hReader hLayer epsilon support
  have shapes := run.toyCut_outputs_shapes
    hpath hC paired hinv
    data hdata stateMap
  have forget := congrArg Prod.fst (M.toyCutMainActionsReaders_forget hC
    st.up.remaining data hdata stateMap ops M d reader)
  dsimp only at forget
  change List.Forall₂ _
    (M.toyCutMainActions hC st.up.remaining data hdata stateMap ops).outputs _ at shapes
  rw [← forget] at shapes
  have shapes' := List.forall₂_map_left_iff.mp shapes
  have combined := List.Forall₂.mp (fun _ _ hg hs => And.intro hg hs.2.2) good shapes'
  have hsub : ∀ entry ∈ projected, entry.2 ⊆ entry.1.remaining := by
    intro entry he
    obtain ⟨e, hemem, rfl⟩ := List.mem_map.mp he
    exact run.entry_subset_current hinv e hemem
  have filtered := List.rel_filter
    (p := fun output : ToyCutReadOutput M d => decide
      (output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
        (output.2 '' support) Finset.univ Finset.univ))
    (q := fun entry : UpState M × Finset M.Atom => decide
      (M.ToyGoodThirtyThree layers d epsilon support entry.1.remaining entry.2))
    (R := fun output entry =>
      output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
        (output.2 '' support) Finset.univ Finset.univ ↔
      M.ToyGoodThirtyThree layers d epsilon support entry.1.remaining entry.2)
    (by intro output entry h; simpa only [decide_eq_true_eq] using h) good
  dsimp only
  refine ⟨?_, filtered.length_eq.trans ?_⟩
  · intro output member shape
    obtain ⟨entry, he, hg, hs⟩ := exists_related combined output member
    exact hg.mpr (hgood _ _ (hsub entry (List.mem_filter.mp he).1) (hs.mp shape))
  · change (List.filter (fun entry => decide
        (M.ToyGoodThirtyThree layers d epsilon support entry.1.remaining entry.2))
        (projected.filter fun entry => decide (entry.2 ≠ ∅))).length = _
    have hfilter : (List.filter (fun entry => decide
        (M.ToyGoodThirtyThree layers d epsilon support entry.1.remaining entry.2))
        (projected.filter fun entry => decide (entry.2 ≠ ∅))) =
        projected.filter (fun entry => decide (M.PieceIsThirtyThree entry.1.remaining entry.2)) := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro entry he
      have hg := hgood.good_iff (hsub entry he)
      have hn : M.PieceIsThirtyThree entry.1.remaining entry.2 → entry.2 ≠ ∅ := by
        intro hs hempty
        have hc := M.card_eq_two_of_pieceIsThirtyThree hs
        rw [hempty, Finset.card_empty] at hc
        omega
      simp only [← Bool.decide_and]
      apply decide_eq_decide.mpr
      exact ⟨fun h => hg.mp h.1, fun h => ⟨hg.mpr h, hn h⟩⟩
    rw [hfilter]
    rfl

end Boltzmann.Molecule.RawIncidence
