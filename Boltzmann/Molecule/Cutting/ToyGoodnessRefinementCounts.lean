module

public import Boltzmann.Molecule.Cutting.ToyGoodnessRefinement
public import Boltzmann.Molecule.Cutting.ToyRefinementCounts
public import Boltzmann.Molecule.Cutting.ToyGoodnessCounts

/-!
# Goodness counts on the actual nested main-algorithm outputs

Every chronological record is evaluated on its own actual freed macro
carrier and reader-image support. Its goodness predicate is proved
pointwise equivalent to the existing ambient thirty-three predicate,
before list counts and then macro counts are added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- At each actual internal output position, source goodness holds exactly
when the existing chronological ambient record is a thirty-three piece. -/
theorem ToyMainStep.refinement_nested_good_iff
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {kind : ToyMainKind} {U D X : Finset M.Atom}
    {st st' : ToyMainState M} {op : ToyMainAction M}
    (h : M.ToyMainStep kind U D X st op st') (hdis : Disjoint U D)
    (hf : st.up.focus ⊆ st.up.remaining ∩ U)
    {layers : LayerData M} {d : ℕ} {epsilon : ℝ}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    (hgood : M.ToyAllThirtyThreeGood layers d epsilon support) :
    ∀ entry ∈ op.entries st.up,
      ((M.toyRefinementPiece st.up.remaining op.atoms).ToyGoodThirtyThree
        (M.toyRefinementLayerReaders layers st.up.remaining op.atoms) d epsilon
        (M.toyFreeAssociatedReader d op.atoms '' support)
        (M.toyRefinementState st.up.remaining op.atoms entry.1).remaining
        (M.toyRefinementAtoms op.atoms entry.2) ↔
        M.PieceIsThirtyThree entry.1.remaining entry.2) := by
  intro entry he
  obtain ⟨B, hB, hrem, hcut⟩ := M.toyRefinementEntries_position st.up op.refinement
    op.refinement_subset (h.refinement_pairwise hdis hf) entry he
  have hAS := h.atoms_subset hf
  dsimp only [toyRefinementState]
  rw [hrem, M.toyRefinementAtoms_remaining hAS B]
  exact M.toyRefinementPiece_nested_good_iff_thirtyThree hpath hC layers d epsilon
    support hAS hB hcut hgood

/-- A macro's actual nested good-output counter equals its existing
ambient shape counter by the individual output equivalences. -/
theorem ToyMainStep.refinement_nested_good_count
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {kind : ToyMainKind} {U D X : Finset M.Atom}
    {st st' : ToyMainState M} {op : ToyMainAction M}
    (h : M.ToyMainStep kind U D X st op st') (hdis : Disjoint U D)
    (hf : st.up.focus ⊆ st.up.remaining ∩ U)
    {layers : LayerData M} {d : ℕ} {epsilon : ℝ}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    (hgood : M.ToyAllThirtyThreeGood layers d epsilon support) :
    (M.toyRefinementPiece st.up.remaining op.atoms).toyUpCount
      ((M.toyRefinementPiece st.up.remaining op.atoms).ToyGoodThirtyThree
        (M.toyRefinementLayerReaders layers st.up.remaining op.atoms) d epsilon
        (M.toyFreeAssociatedReader d op.atoms '' support)) (op.nestedEntries st.up) =
      M.toyUpCount M.PieceIsThirtyThree (op.entries st.up) := by
  rw [op.nestedEntries_eq_map]
  unfold toyUpCount
  rw [List.filter_map, List.length_map]
  apply congrArg List.length
  apply List.filter_congr
  intro entry he
  exact decide_eq_decide.mpr (h.refinement_nested_good_iff hpath hC hdis hf hgood entry he)

/-- The actual nested good-output counts of all chronological macros add
up to the already proved thirty-three counter for the full main run. -/
theorem ToyMainRun.refinement_nested_good_count
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {kind : ToyMainKind} {U D X : Finset M.Atom} {st fin : ToyMainState M}
    {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun kind U D X st steps fin) (hdis : Disjoint U D)
    (hf : st.up.focus ⊆ st.up.remaining ∩ U)
    {layers : LayerData M} {d : ℕ} {epsilon : ℝ}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    (hgood : M.ToyAllThirtyThreeGood layers d epsilon support) :
    (steps.map fun entry =>
      (M.toyRefinementPiece entry.1.up.remaining entry.2.atoms).toyUpCount
        ((M.toyRefinementPiece entry.1.up.remaining entry.2.atoms).ToyGoodThirtyThree
          (M.toyRefinementLayerReaders layers entry.1.up.remaining entry.2.atoms)
          d epsilon (M.toyFreeAssociatedReader d entry.2.atoms '' support))
        (entry.2.nestedEntries entry.1.up)).sum =
      M.toyUpCount M.PieceIsThirtyThree (toyMainEntries steps) := by
  induction run with
  | nil => simp [toyMainEntries, toyUpCount]
  | cons step tail ih =>
      rw [List.map_cons, List.sum_cons,
        step.refinement_nested_good_count hpath hC hdis hf hgood,
        ih (step.focus_subset hdis hf)]
      simp only [toyMainEntries, toyUpCount, List.flatMap_cons, List.filter_append, List.length_append]

/-- Equation (11.2) bounds the sum of the actual nested good-output
counters, evaluated separately on every freed macro's own carrier. -/
theorem toy_equation1102_nested_good
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {layers : LayerData M} {d : ℕ} {epsilon : ℝ}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    (hgood : M.ToyAllThirtyThreeGood layers d epsilon support)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ}
    (hmodel : M.ToyModelI orientation U D rho) {fin : ToyMainState M}
    {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun .modelI U D (M.toyX orientation U D) M.toyMainInitial steps fin)
    (hfin : fin.up.remaining = ∅) :
    ((U.card : ℚ) - 1) / 5 ≤
      ((steps.map fun entry =>
        (M.toyRefinementPiece entry.1.up.remaining entry.2.atoms).toyUpCount
          ((M.toyRefinementPiece entry.1.up.remaining entry.2.atoms).ToyGoodThirtyThree
            (M.toyRefinementLayerReaders layers entry.1.up.remaining entry.2.atoms)
            d epsilon (M.toyFreeAssociatedReader d entry.2.atoms '' support))
          (entry.2.nestedEntries entry.1.up)).sum : ℚ) := by
  rw [run.refinement_nested_good_count hpath hmodel.1.cMolecule hmodel.1.disjoint
    (by simp [toyMainInitial, initialUpState]) hgood]
  exact (M.toy_proposition1107 hpath hacyclic htop hbottom hmodel run hfin).2.2

/-- Equation (11.6) retains its printed component penalty when every
output is evaluated inside its actual freed macro. -/
theorem toy_equation1106_nested_good
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {layers : LayerData M} {d : ℕ} {epsilon : ℝ}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    (hgood : M.ToyAllThirtyThreeGood layers d epsilon support)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom}
    {rho : ℕ} {delta : ℚ}
    (hmodel : M.ToyModelIPlus orientation U D rho delta) (hrho : 0 < rho)
    {fin : ToyMainState M} {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun .modelIPlus U D (M.toyX orientation U D) M.toyMainInitial steps fin)
    (hfin : fin.up.remaining = ∅) :
    (((M.toyX orientation U D).card : ℚ) - 1) / 5 -
        M.bondComponentNumber (M.toyX orientation U D) ≤
      ((steps.map fun entry =>
        (M.toyRefinementPiece entry.1.up.remaining entry.2.atoms).toyUpCount
          ((M.toyRefinementPiece entry.1.up.remaining entry.2.atoms).ToyGoodThirtyThree
            (M.toyRefinementLayerReaders layers entry.1.up.remaining entry.2.atoms)
            d epsilon (M.toyFreeAssociatedReader d entry.2.atoms '' support))
          (entry.2.nestedEntries entry.1.up)).sum : ℚ) := by
  rw [run.refinement_nested_good_count hpath hmodel.1.cMolecule hmodel.1.disjoint
    (by simp [toyMainInitial, initialUpState]) hgood]
  exact (M.toy_proposition1114 hpath hacyclic htop hbottom hmodel hrho run hfin).2.2

end Boltzmann.Molecule.RawIncidence
