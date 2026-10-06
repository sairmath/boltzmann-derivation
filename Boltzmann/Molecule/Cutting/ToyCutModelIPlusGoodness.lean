module

public import Boltzmann.Molecule.Cutting.ToyCutMainRunGoodness
public import Boltzmann.Molecule.Cutting.ToyCutMainRunShapes
public import Boltzmann.Molecule.Cutting.ToyGoodnessCounts

/-!
# Good actual Model I plus outputs and the original quantitative bound

Locked source: arXiv:2408.07818v3, printed pages 112--113, equation (11.6).
The original all-good simplification is applied at every legal refinement
entry. The literal composed readers transport this fact to the same actual
macro-first output list. Only then are good outputs counted. The lower
bound keeps the original coefficient and induced component penalty. Positive
rho is explicit, delta remains the original model parameter, and all conclusions
use the same chosen complete run.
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
  | nil => simp only [List.not_mem_nil, false_implies, implies_true]
  | @cons x y xs ys h _ ih =>
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨y, List.mem_cons_self .., h⟩
      · obtain ⟨b, hb, hab⟩ := ih a ha
        exact ⟨b, List.mem_cons_of_mem _ hb, hab⟩

/-- Model I plus emits good actual `{33}` molecules on the images of one
original support, and their actual filtered count satisfies (11.6). -/
theorem toyCutModelIPlus_actual_good_outputs (data : MoleculeData) (hdata : data.WellFormed)
    (htop : data.incidence.AtomsHaveTwoTopPorts)
    (hbottom : data.incidence.AtomsHaveTwoBottomPorts)
    {orientation : data.incidence.BondOrientationWellFormed}
    {U D : Finset data.incidence.Atom} {rho : ℕ} {delta : ℚ}
    (h : data.incidence.ToyModelIPlus orientation U D rho delta) (hpos : 0 < rho)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence))
    (hgood : data.incidence.ToyAllThirtyThreeGood data.layers d epsilon support)
    {fin : RawIncidence.ToyMainState data.incidence}
    {steps : List (RawIncidence.ToyMainState data.incidence ×
      RawIncidence.ToyMainAction data.incidence)}
    (run : data.incidence.ToyMainRun .modelIPlus U D
      (data.incidence.toyX orientation U D) data.incidence.toyMainInitial steps fin)
    (hfin : fin.up.remaining = ∅) :
    let outputs := (data.incidence.toyCutMainActionsReaders h.1.cMolecule Finset.univ
      data hdata data.incidence.toyCutInitialStateMap (steps.map Prod.snd)
      data.incidence d id).1
    (∀ output ∈ outputs,
      output.1.incidence.PieceIsThirtyThree Finset.univ Finset.univ →
      output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
        (output.2 '' support) Finset.univ Finset.univ) ∧
    (((data.incidence.toyX orientation U D).card : ℚ) - 1) / 5 -
      data.incidence.bondComponentNumber (data.incidence.toyX orientation U D) ≤
      ((outputs.filter fun output =>
        decide (output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
          (output.2 '' support) Finset.univ Finset.univ)).length : ℚ) := by
  let M := data.incidence
  have hf : M.toyMainInitial.up.focus ⊆ M.toyMainInitial.up.remaining ∩ U := by
    simp [RawIncidence.toyMainInitial, RawIncidence.initialUpState]
  have paired := run.toyCut_outputs_goodThirtyThree hdata.linePathWellFormed
    h.1.cMolecule h.1.disjoint hf data hdata M.toyCutInitialStateMap data.layers d id
    (by intro p z; exact ⟨rfl, rfl⟩) (by intro a; rfl) epsilon support
  have shapes := run.toyCut_outputs_shapes hdata.linePathWellFormed
    h.1.cMolecule h.1.disjoint hf data hdata M.toyCutInitialStateMap
  have forget := congrArg Prod.fst (M.toyCutMainActionsReaders_forget h.1.cMolecule
    Finset.univ data hdata M.toyCutInitialStateMap (steps.map Prod.snd) M d id)
  dsimp only at forget
  change List.Forall₂ _
    (M.toyCutMainActions h.1.cMolecule Finset.univ data hdata M.toyCutInitialStateMap
      (steps.map Prod.snd)).outputs _ at shapes
  rw [← forget] at shapes
  have shapes' := List.forall₂_map_left_iff.mp shapes
  have combined := List.Forall₂.mp (fun _ _ hg hs => And.intro hg hs.2.2) paired shapes'
  have filtered := List.rel_filter
    (p := fun output : ToyCutReadOutput M d =>
      decide (output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
        (output.2 '' support) Finset.univ Finset.univ))
    (q := fun entry : RawIncidence.UpState M × Finset M.Atom =>
      decide (M.ToyGoodThirtyThree data.layers d epsilon support entry.1.remaining entry.2))
    (R := fun output entry =>
      output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
        (output.2 '' support) Finset.univ Finset.univ ↔
      M.ToyGoodThirtyThree data.layers d epsilon support entry.1.remaining entry.2)
    (by intro output entry h; simpa only [decide_eq_true_eq] using h) paired
  have count := filtered.length_eq
  change _ = M.toyUpCount (M.ToyGoodThirtyThree data.layers d epsilon support)
    (RawIncidence.toyMainEntries steps) at count
  dsimp only
  refine ⟨?_, ?_⟩
  · intro output member shape
    obtain ⟨entry, he, hg, hs⟩ := exists_related combined output member
    exact hg.mpr (hgood _ _ (run.refinement_subset_current h.1.disjoint hf entry he)
      (hs.mp shape))
  · have bound := (M.toy_equation1106_good hdata.linePathWellFormed hdata.parentAcyclic
      htop hbottom hgood h hpos run hfin).2
    exact bound.trans_eq (congrArg (fun n : ℕ => (n : ℚ)) count.symm)

end Boltzmann.Molecule.MoleculeData
