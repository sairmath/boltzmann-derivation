module

public import Boltzmann.Molecule.Cutting.ToyCutExecutionReaders
public import Boltzmann.Molecule.Cutting.ToyGoodness

/-!
# Actual good-output counts equal the printed ThirtyThree shape count

For a list with literal common-source readers, the previously proved
pointwise goodness implication identifies its good filter with its shape
filter. Forgetting those readers recovers the actual output list in order.
The proof compares each predicate before counting; it does not infer a
pointwise fact from the equality of two total counts.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

attribute [local instance] Classical.propDecidable

/-- Under the actual pointwise all-good conclusion, forgetting the literal
reader decoration identifies good ThirtyThree and actual shape counts. -/
theorem toyCutReadOutput_good_count_eq_shape_count
    {source : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d source)}
    {readers : List (ToyCutReadOutput source d)} {outputs : List MoleculeData}
    (hforget : readers.map Sigma.fst = outputs)
    (hgood : ∀ output ∈ readers,
      output.1.incidence.PieceIsThirtyThree Finset.univ Finset.univ →
      output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
        (output.2 '' support) Finset.univ Finset.univ) :
    (readers.filter fun output => decide
      (output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
        (output.2 '' support) Finset.univ Finset.univ)).length =
    (outputs.filter fun output => decide
      (output.incidence.PieceIsThirtyThree Finset.univ Finset.univ)).length := by
  rw [← hforget, List.filter_map, List.length_map]
  apply congrArg List.length
  apply List.filter_congr
  intro output member
  simp only [Function.comp_apply, decide_eq_decide]
  exact ⟨fun good => good.pieceIsThirtyThree, hgood output member⟩

end Boltzmann.Molecule
