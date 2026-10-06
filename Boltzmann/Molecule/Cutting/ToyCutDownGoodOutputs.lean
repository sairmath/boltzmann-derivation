module

public import Boltzmann.Molecule.Cutting.ToyCutDownGoodness
public import Boltzmann.Molecule.Cutting.ToyCutDownShapes

/-!
# Good actual DOWN outputs with the original exact counter

The pointwise reader and shape correspondences are combined on the same
nonempty records. Original uniform goodness is applied to each legal cut
before counting. Both the physical reader and the goodness predicate use
the original incidence; only the DOWN control states have reversed order.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

attribute [local instance] Classical.propDecidable

private theorem cut_subset (M : RawIncidence)
    {st fin : M.UpState} {steps : List (M.UpState × Finset M.Atom)}
    (run : M.ToyUpRun st steps fin) (hinv : M.UpInvariant st) :
    ∀ entry ∈ steps, entry.2 ⊆ entry.1.remaining := by
  induction run with
  | nil => simp
  | cons step _ ih =>
      intro entry he
      rcases List.mem_cons.mp he with rfl | he
      · exact RawIncidence.toyUpStep_cut_subset step hinv
      · exact ih (step.upInvariant hinv) entry he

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

/-- Every actual thirty-three output of the supplied DOWN execution is good
on its literal reader image of the original support. The good output count
is exactly the original direction-preserving thirty-three record count. -/
theorem toyCutDown_actual_good_outputs (data : MoleculeData) (hdata : data.WellFormed)
    (hC : data.IsCMolecule) (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence))
    (hgood : data.incidence.ToyAllThirtyThreeGood data.layers d epsilon support)
    {fin : RawIncidence.UpState data.incidence.toyReverse}
    {steps : List (RawIncidence.UpState data.incidence.toyReverse × Finset data.incidence.Atom)}
    {ops : List (RawIncidence.ToyMainAction data.incidence)}
    (run : data.incidence.ToyDownRun data.incidence.toyReverse.initialUpState steps fin)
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
      data.incidence.toyReverse.toyUpCount data.incidence.PieceIsThirtyThree steps := by
  let M := data.incidence
  have good := RawIncidence.ToyDownRun.toyCut_outputs_goodThirtyThree
    hdata.linePathWellFormed hC run paired M.toyReverse.toyUp_initial_invariant
    data hdata M.toyCutInitialStateMap data.layers d id
    (by intro p z; exact ⟨rfl, rfl⟩) (by intro a; rfl) epsilon support
  have shapes := RawIncidence.ToyDownRun.toyCut_outputs_shapes M
    hdata.linePathWellFormed hC run paired M.toyReverse.toyUp_initial_invariant
    data hdata M.toyCutInitialStateMap
  have forget := congrArg Prod.fst (M.toyCutMainActionsReaders_forget hC
    Finset.univ data hdata M.toyCutInitialStateMap ops M d id)
  dsimp only at forget
  change List.Forall₂ _
    (M.toyCutMainActions hC Finset.univ data hdata M.toyCutInitialStateMap ops).outputs _ at shapes
  rw [← forget] at shapes
  have shapes' := List.forall₂_map_left_iff.mp shapes
  have combined := List.Forall₂.mp (fun _ _ hg hs => And.intro hg hs.2.2) good shapes'
  have hsub := cut_subset M.toyReverse run M.toyReverse.toyUp_initial_invariant
  have filtered := List.rel_filter
    (p := fun output : ToyCutReadOutput M d => decide
      (output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
        (output.2 '' support) Finset.univ Finset.univ))
    (q := fun entry : RawIncidence.UpState M.toyReverse × Finset M.Atom => decide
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
        (steps.filter fun entry => decide (entry.2 ≠ ∅))).length = _
    have hfilter : (List.filter (fun entry => decide
        (M.ToyGoodThirtyThree data.layers d epsilon support entry.1.remaining entry.2))
        (steps.filter fun entry => decide (entry.2 ≠ ∅))) =
        steps.filter (fun entry => decide (M.PieceIsThirtyThree entry.1.remaining entry.2)) := by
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
