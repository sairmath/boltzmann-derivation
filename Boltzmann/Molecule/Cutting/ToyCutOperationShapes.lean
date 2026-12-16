module

public import Boltzmann.Molecule.Cutting.ToyCutOperationCarriers
public import Boltzmann.Molecule.Cutting.ToyCutOutputFreeTransport
public import Boltzmann.Molecule.Cutting.ToyRefinementEntries
public import Boltzmann.Molecule.Cutting.ToyRefinementDegree

/-!
# Whole free-output shapes of an actual cut

The whole atom carrier of the standalone free output has exactly the
original shape read by `PieceIsElementary univ A` or
`PieceIsThirtyThree univ A`. The actual output retains its empty edges and
its new serial lines; its atomic shape follows from the explicit incidence
embedding and the existing current-state free-piece identities.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

private theorem refinement_univ (M : RawIncidence) (A : Finset M.Atom) :
    M.toyRefinementPiece Finset.univ A = M.toyFreePiece A := by
  have hi : ∀ e : M.Edge, M.SegmentIntact Finset.univ e := fun _ => Finset.subset_univ _
  simp only [RawIncidence.toyRefinementPiece, hi, ↓reduceIte]

private theorem freePiece_shapes (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hC : M.IsCMolecule) (A : Finset M.Atom) :
    ((M.toyFreePiece A).PieceIsElementary Finset.univ Finset.univ ↔
      M.PieceIsElementary Finset.univ A) ∧
    ((M.toyFreePiece A).PieceIsThirtyThree Finset.univ Finset.univ ↔
      M.PieceIsThirtyThree Finset.univ A) := by
  have he := M.toyRefinementPiece_nested_elementary hpath hC
    (S := Finset.univ) (A := A) (B := ∅) (C := A)
    (Finset.subset_univ _) (Finset.empty_subset _) (by simp)
  have ht := M.toyRefinementPiece_nested_thirtyThree hpath hC
    (S := Finset.univ) (A := A) (B := ∅) (C := A)
    (Finset.subset_univ _) (Finset.empty_subset _) (by simp)
  have he' : (M.toyRefinementPiece Finset.univ A).PieceIsElementary Finset.univ Finset.univ ↔
      M.PieceIsElementary Finset.univ A := by
    simpa only [Finset.sdiff_empty, M.toyRefinementAtoms_eq_univ (Finset.Subset.refl A)] using he
  have ht' : (M.toyRefinementPiece Finset.univ A).PieceIsThirtyThree Finset.univ Finset.univ ↔
      M.PieceIsThirtyThree Finset.univ A := by
    simpa only [Finset.sdiff_empty, M.toyRefinementAtoms_eq_univ (Finset.Subset.refl A)] using ht
  exact ⟨(Iff.of_eq (congrArg (fun F : RawIncidence =>
    F.PieceIsElementary Finset.univ Finset.univ) (refinement_univ M A).symm)).trans he',
    (Iff.of_eq (congrArg (fun F : RawIncidence =>
    F.PieceIsThirtyThree Finset.univ Finset.univ) (refinement_univ M A).symm)).trans ht'⟩

namespace MoleculeData

/-- The entire actual first free output is elementary exactly when the
original cut has the original elementary shape. -/
theorem toyCutOutput_free_elementary (data : MoleculeData) (hdata : data.WellFormed)
    (hC : data.IsCMolecule) (A : Finset data.incidence.Atom) :
    (data.toyCutOutput hdata A true).incidence.PieceIsElementary Finset.univ Finset.univ ↔
      data.incidence.PieceIsElementary Finset.univ A := by
  have ht := data.incidence.toyCutOutputFree_elementary A
    (data.toyCutLayers hdata A) (data.toyCutLinks hdata A)
    (data.toyCutData_wellFormed hdata A) hC Finset.univ Finset.univ
  have hwhole :
      (data.toyCutOutput hdata A true).incidence.PieceIsElementary Finset.univ Finset.univ ↔
        (data.incidence.toyFreePiece A).PieceIsElementary Finset.univ Finset.univ := by
    simpa only [Finset.map_univ_equiv] using ht
  exact hwhole.trans (freePiece_shapes data.incidence hdata.linePathWellFormed hC A).1

/-- The entire actual first free output is a thirty-three exactly when the
original selected atoms have that original shape. -/
theorem toyCutOutput_free_thirtyThree (data : MoleculeData) (hdata : data.WellFormed)
    (hC : data.IsCMolecule) (A : Finset data.incidence.Atom) :
    (data.toyCutOutput hdata A true).incidence.PieceIsThirtyThree Finset.univ Finset.univ ↔
      data.incidence.PieceIsThirtyThree Finset.univ A := by
  have ht := data.incidence.toyCutOutputFree_thirtyThree A
    (data.toyCutLayers hdata A) (data.toyCutLinks hdata A)
    (data.toyCutData_wellFormed hdata A) hC Finset.univ Finset.univ
  have hwhole :
      (data.toyCutOutput hdata A true).incidence.PieceIsThirtyThree Finset.univ Finset.univ ↔
        (data.incidence.toyFreePiece A).PieceIsThirtyThree Finset.univ Finset.univ := by
    simpa only [Finset.map_univ_equiv] using ht
  exact hwhole.trans (freePiece_shapes data.incidence hdata.linePathWellFormed hC A).2

end MoleculeData
end
end Boltzmann.Molecule
