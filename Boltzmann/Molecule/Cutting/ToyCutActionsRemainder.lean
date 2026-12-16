module

public import Boltzmann.Molecule.Cutting.ToyCutMainEmptyLinks
public import Boltzmann.Molecule.Cutting.ToyCutEmptyRemainder

/-!
# Empty complete remainder from the actual action fold

The existing action executor supplies its final atom correspondence. A zero
surviving fold therefore gives zero atoms in that same actual remainder.
The separate explicit absence of input empty edges is propagated by the
actual cuts, and both facts eliminate the full native component carrier.
No `ToyMainRun` or algorithm-specific output certificate is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section

/-- Any supplied action list with empty final original atom fold leaves
no complete component in its actual remainder, if the actual input has
no empty edges. Atom count alone is not used to exclude components. -/
theorem toyCutMainActions_remainder_empty_of_fold (M : RawIncidence)
    (hC : M.IsCMolecule) (S : Finset M.Atom)
    (data : MoleculeData) (hdata : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (ops : List (ToyMainAction M))
    (hfin : ops.foldl (fun remaining op => remaining \ op.atoms) S = ∅)
    (hempty : data.incidence.emptyEndEdges = ∅) :
    let actual := M.toyCutMainActions hC S data hdata stateMap ops
    IsEmpty actual.remainder.incidence.MoleculeComponent ∧
      Nat.card actual.remainder.incidence.MoleculeComponent = 0 := by
  let actual := M.toyCutMainActions hC S data hdata stateMap ops
  have hatoms : actual.remainder.incidence.atomCount = 0 :=
    (M.toyCutMainResult_atomCount _ actual).trans (by rw [hfin, Finset.card_empty])
  have noEmpty := (M.toyCutMainActions_emptyEndEdges hC S data hdata stateMap ops hempty).2
  exact ⟨actual.remainder.toy_emptyRemainder_moleculeComponent_isEmpty
      actual.remainderWellFormed hatoms noEmpty,
    actual.remainder.toy_emptyRemainder_moleculeComponent_card
      actual.remainderWellFormed hatoms noEmpty⟩

end
end Boltzmann.Molecule.RawIncidence
