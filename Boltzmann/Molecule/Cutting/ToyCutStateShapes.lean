module

public import Boltzmann.Molecule.Cutting.ToyCutStateTransition
public import Boltzmann.Molecule.Cutting.ToyCutRelineShapes
public import Boltzmann.Molecule.Cutting.ToyRefinementDegree

/-!
# Original current-state shapes through an actual state correspondence

For original `C ⊆ T ⊆ S`, the actual current state and selected piece are
the canonical images of `T` and `C`. The existing local relining theorem
and nested refinement theorem identify their shapes with the original
predicates on `T,C`. This also covers an internal surviving state within
`S`. No target shape, path certificate, or output count is an input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section

variable (M : RawIncidence) (S : Finset M.Atom) {data : MoleculeData}
  (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
  (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
  (T C : Finset M.Atom) (hTS : T ⊆ S) (hCT : C ⊆ T)

include hpath hC hTS hCT in
private theorem state_shapes :
    (data.incidence.PieceIsElementary (M.toyCutStateSelection S stateMap T)
      (M.toyCutStateSelection S stateMap C) ↔ M.PieceIsElementary T C) ∧
    (data.incidence.PieceIsFour (M.toyCutStateSelection S stateMap T)
      (M.toyCutStateSelection S stateMap C) ↔ M.PieceIsFour T C) ∧
    (data.incidence.PieceIsThirtyThree (M.toyCutStateSelection S stateMap T)
      (M.toyCutStateSelection S stateMap C) ↔ M.PieceIsThirtyThree T C) := by
  have hdiff : S \ (S \ T) = T := Finset.sdiff_sdiff_eq_self hTS
  have hsub : C ⊆ S \ (S \ T) := by simpa only [hdiff] using hCT
  have he := M.toyRefinementPiece_nested_elementary hpath hC
    (S := S) (A := S) (B := S \ T) (C := C)
    (Finset.Subset.refl S) Finset.sdiff_subset hsub
  have hf := M.toyRefinementPiece_nested_four hpath hC
    (S := S) (A := S) (B := S \ T) (C := C)
    (Finset.Subset.refl S) Finset.sdiff_subset hsub
  have ht := M.toyRefinementPiece_nested_thirtyThree hpath hC
    (S := S) (A := S) (B := S \ T) (C := C)
    (Finset.Subset.refl S) Finset.sdiff_subset hsub
  rw [hdiff] at he hf ht
  have hR := M.toyRefinementPiece_isCMolecule hC S S
  have hN := stateMap.isCMolecule hR
  refine ⟨?_, ?_, ?_⟩
  · exact (toyReline_pieceIsElementary stateMap.atoms stateMap.ports stateMap.edges
      hR hN stateMap.portAtom stateMap.portSide stateMap.portEdge stateMap.edgeForm
      (M.toyRefinementAtoms S T) (M.toyRefinementAtoms S C)).trans he
  · exact (toyReline_pieceIsFour stateMap.atoms stateMap.ports stateMap.edges
      hR hN stateMap.portAtom stateMap.portSide stateMap.portEdge stateMap.edgeForm
      (M.toyRefinementAtoms S T) (M.toyRefinementAtoms S C)).trans hf
  · exact (toyReline_pieceIsThirtyThree stateMap.atoms stateMap.ports stateMap.edges
      hR hN stateMap.portAtom stateMap.portSide stateMap.portEdge stateMap.edgeForm
      (M.toyRefinementAtoms S T) (M.toyRefinementAtoms S C)).trans ht

include hpath hC hTS hCT in
/-- The actual selected piece is elementary exactly when the original
piece is elementary at the same original current state. -/
theorem toyCutState_elementary :
    data.incidence.PieceIsElementary (M.toyCutStateSelection S stateMap T)
      (M.toyCutStateSelection S stateMap C) ↔ M.PieceIsElementary T C :=
  (state_shapes M S stateMap hpath hC T C hTS hCT).1

include hpath hC hTS hCT in
/-- The four shape is compared at the same actual mapped state and piece. -/
theorem toyCutState_four :
    data.incidence.PieceIsFour (M.toyCutStateSelection S stateMap T)
      (M.toyCutStateSelection S stateMap C) ↔ M.PieceIsFour T C :=
  (state_shapes M S stateMap hpath hC T C hTS hCT).2.1

include hpath hC hTS hCT in
/-- The thirty-three shape is compared on the original particle-port carrier. -/
theorem toyCutState_thirtyThree :
    data.incidence.PieceIsThirtyThree (M.toyCutStateSelection S stateMap T)
      (M.toyCutStateSelection S stateMap C) ↔ M.PieceIsThirtyThree T C :=
  (state_shapes M S stateMap hpath hC T C hTS hCT).2.2

end

end Boltzmann.Molecule.RawIncidence
