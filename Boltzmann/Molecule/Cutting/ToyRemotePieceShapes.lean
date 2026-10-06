module

public import Boltzmann.Molecule.Cutting.ToyRemotePieceForms
public import Boltzmann.Molecule.Cutting.ToyRefinementDegree

/-!
# Existing elementary shapes after remote deletions

Both states are read on the original molecule and the same next cut. The
proof compares each state with the same actual refinement piece through
its original port maps. The remote-deletion lemma preserves the entire
port form, including fixed ends, before any shape predicate is transported.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

/-- Removing atoms disjoint from the next cut and from every original bond
neighbor of that cut preserves its elementary, four, and thirty-three
predicates. The two ambient states remain literal original atom sets. Only
ordinary line-path well-formedness and the original C hypothesis are used;
there is no fullness, NoTwo, forest, or output-shape certificate premise. -/
theorem toy_pieceShapes_sdiff_of_remote (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (S E T : Finset M.Atom) (hTS : T ⊆ S) (hTE : Disjoint T E)
    (hremote : ∀ n ∈ T, ∀ a ∈ E, ¬ M.BondAdjacent n a) :
    (M.PieceIsElementary (S \ E) T ↔ M.PieceIsElementary S T) ∧
      (M.PieceIsFour (S \ E) T ↔ M.PieceIsFour S T) ∧
      (M.PieceIsThirtyThree (S \ E) T ↔ M.PieceIsThirtyThree S T) := by
  classical
  have hfS : ∀ p : (M.toyRefinementPiece S T).Port,
      M.portAtom (M.toyFreePortEquiv T p).1 ∈ T →
        (M.toyRefinementPiece S T).piecePortForm
          (M.toyRefinementAtoms T T) (M.toyRefinementAtoms T T) p =
            M.piecePortForm S T (M.toyFreePortEquiv T p).1 := by
    intro p hp
    simpa only [Finset.sdiff_empty] using
      M.toyRefinementPiece_nested_form hpath hC hTS
        (Finset.empty_subset T) (by simp : T ⊆ T \ ∅) p hp
  have hfSE : ∀ p : (M.toyRefinementPiece S T).Port,
      M.portAtom (M.toyFreePortEquiv T p).1 ∈ T →
        (M.toyRefinementPiece S T).piecePortForm
          (M.toyRefinementAtoms T T) (M.toyRefinementAtoms T T) p =
            M.piecePortForm (S \ E) T (M.toyFreePortEquiv T p).1 := by
    intro p hp
    exact (hfS p hp).trans
      (M.toy_piecePortForm_sdiff_of_remote hpath hC S E T
        (M.toyFreePortEquiv T p).1
        (fun hE => Finset.disjoint_left.mp hTE hp hE) (hremote _ hp)).symm
  exact ⟨
    (M.toyRefinementPiece_elementary_of_forms hfSE hC (Finset.Subset.refl T)).symm.trans
      (M.toyRefinementPiece_elementary_of_forms hfS hC (Finset.Subset.refl T)),
    (M.toyRefinementPiece_four_of_forms hfSE (Finset.Subset.refl T)).symm.trans
      (M.toyRefinementPiece_four_of_forms hfS (Finset.Subset.refl T)),
    (M.toyRefinementPiece_thirtyThree_of_forms hfSE hC (Finset.Subset.refl T)).symm.trans
      (M.toyRefinementPiece_thirtyThree_of_forms hfS hC (Finset.Subset.refl T))⟩

end Boltzmann.Molecule.RawIncidence
