module

public import Boltzmann.Molecule.Cutting.ToyCutTwoConnGoodness
public import Boltzmann.Molecule.Cutting.ToyCutTwoConnShapes
public import Boltzmann.Molecule.Cutting.ToyGoodnessCounts

/-!
# Good actual two-connection outputs with the original exact counter

The pointwise reader and shape correspondences are combined on the same
nonempty records of the supplied two-connection run and its action encoding. Original
uniform goodness is applied to each legal cut before counting. Every actual
output uses the literal composed reader image of the one original support.
No new run, cut executor, or output-goodness assumption is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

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

/-- Every actual thirty-three output of the supplied two-phase execution is good
on its literal reader image of the original support. The good output count
is exactly the original thirty-three record count of that same run. -/
theorem toyCutTwoConn_actual_good_outputs (data : MoleculeData) (hdata : data.WellFormed)
    (hC : data.IsCMolecule) {U D : Finset data.incidence.Atom}
    (hcover : U ∪ D = Finset.univ) (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence))
    (hgood : data.incidence.ToyAllThirtyThreeGood data.layers d epsilon support)
    {fin : RawIncidence.ToyTwoConnState data.incidence}
    {steps : List (RawIncidence.ToyTwoConnState data.incidence × Finset data.incidence.Atom)}
    {ops : List (RawIncidence.ToyMainAction data.incidence)}
    (run : data.incidence.ToyTwoConnRun U D data.incidence.toyTwoConnInitial steps fin)
    (paired : List.Forall₂ (fun entry op => op.atoms = entry.2 ∧
      op.refinement = (if entry.2 = ∅ then [] else [entry.2])) steps ops) :
    let outputs := (data.incidence.toyCutMainActionsReaders hC Finset.univ
      data hdata data.incidence.toyCutInitialStateMap ops data.incidence d id).1
    (∀ output ∈ outputs,
      output.1.incidence.PieceIsThirtyThree Finset.univ Finset.univ →
      output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
        (output.2 '' support) Finset.univ Finset.univ) ∧
    (outputs.filter fun output => decide
      (output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
        (output.2 '' support) Finset.univ Finset.univ)).length =
      data.incidence.toyUpCount data.incidence.PieceIsThirtyThree
        (steps.map fun entry => (entry.1.up, entry.2)) := by
  let M := data.incidence
  let projected := steps.map fun entry => (entry.1.up, entry.2)
  have hinv := M.toyTwoConn_initial_carrierInvariant U D hcover
  have good := run.toyCut_outputs_goodThirtyThree
    hdata.linePathWellFormed hC paired hinv
    data hdata M.toyCutInitialStateMap data.layers d id
    (by intro p z; exact ⟨rfl, rfl⟩) (by intro a; rfl) epsilon support
  have shapes := run.toyCut_outputs_shapes
    hdata.linePathWellFormed hC paired hinv
    data hdata M.toyCutInitialStateMap
  have forget := congrArg Prod.fst (M.toyCutMainActionsReaders_forget hC
    Finset.univ data hdata M.toyCutInitialStateMap ops M d id)
  dsimp only at forget
  change List.Forall₂ _
    (M.toyCutMainActions hC Finset.univ data hdata M.toyCutInitialStateMap ops).outputs _ at shapes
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
    (q := fun entry : RawIncidence.UpState M × Finset M.Atom => decide
      (M.ToyGoodThirtyThree data.layers d epsilon support entry.1.remaining entry.2))
    (R := fun output entry =>
      output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
        (output.2 '' support) Finset.univ Finset.univ ↔
      M.ToyGoodThirtyThree data.layers d epsilon support entry.1.remaining entry.2)
    (by intro output entry h; simpa only [decide_eq_true_eq] using h) good
  dsimp only
  refine ⟨?_, filtered.length_eq.trans ?_⟩
  · intro output member shape
    obtain ⟨entry, he, hg, hs⟩ := exists_related combined output member
    exact hg.mpr (hgood _ _ (hsub entry (List.mem_filter.mp he).1) (hs.mp shape))
  · change (List.filter (fun entry => decide
        (M.ToyGoodThirtyThree data.layers d epsilon support entry.1.remaining entry.2))
        (projected.filter fun entry => decide (entry.2 ≠ ∅))).length = _
    have hfilter : (List.filter (fun entry => decide
        (M.ToyGoodThirtyThree data.layers d epsilon support entry.1.remaining entry.2))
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

end Boltzmann.Molecule.MoleculeData
