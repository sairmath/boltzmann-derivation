module

public import Boltzmann.Molecule.Cutting.ToyCutOperationSecondShapes

/-!
# Four-piece counts can be read on actual cut outputs

The original four predicate transports through the already constructed
free/fixed atom and port equivalences and edge embeddings. The second
operation acts only on the actual first fixed remainder, retaining its
fixed ends and the original chronological state `Aᶜ, B`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section
attribute [local instance] Classical.propDecidable

private theorem freePiece_four (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hC : M.IsCMolecule) (A : Finset M.Atom) :
    (M.toyFreePiece A).PieceIsFour Finset.univ Finset.univ ↔
      M.PieceIsFour Finset.univ A := by
  let R := M.toyRefinementPiece Finset.univ A
  let F := M.toyFreePiece A
  have hform : ∀ e : R.Edge, F.edgeForm e = R.edgeForm e := by
    intro e
    change _ = if M.SegmentIntact Finset.univ _ then _ else _
    rw [ite_eq_left (M.segmentIntact_univ _)]
  have ht := RawIncidence.toyReline_pieceIsFour
    (M := R) (N := F) (Equiv.refl _) (Equiv.refl _) (Function.Embedding.refl _)
    (M.toyRefinementPiece_isCMolecule hC Finset.univ A) (M.toyFreePiece_isCMolecule hC A)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hform Finset.univ Finset.univ
  have hi : F.PieceIsFour Finset.univ Finset.univ ↔
      R.PieceIsFour Finset.univ Finset.univ := by
    simpa only [Finset.map_univ_equiv] using ht
  apply hi.trans
  simpa only [Finset.sdiff_empty, M.toyRefinementAtoms_eq_univ (Finset.Subset.refl A)] using
    M.toyRefinementPiece_nested_four hpath hC
      (S := Finset.univ) (A := A) (B := ∅) (C := A)
      (Finset.subset_univ _) (Finset.empty_subset _) (by simp)

namespace MoleculeData

/-- The entire actual first free output is a four exactly when the
original selected piece has the original four shape. -/
theorem toyCutOutput_free_four (data : MoleculeData) (hdata : data.WellFormed)
    (hC : data.IsCMolecule) (A : Finset data.incidence.Atom) :
    (data.toyCutOutput hdata A true).incidence.PieceIsFour Finset.univ Finset.univ ↔
      data.incidence.PieceIsFour Finset.univ A := by
  let M := data.incidence
  have ht := RawIncidence.toyReline_pieceIsFour
    (M.toyCutOutputFreeAtomEquiv A (data.toyCutLayers hdata A)
      (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A))
    (M.toyCutOutputFreePortEquiv A (data.toyCutLayers hdata A)
      (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A))
    (M.toyCutOutputFreeEdgeEmbedding A (data.toyCutLayers hdata A)
      (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A))
    (M.toyFreePiece_isCMolecule hC A) (data.toyCutOutput_isCMolecule hdata A true hC)
    (M.toyCutOutputFree_portAtom A (data.toyCutLayers hdata A)
      (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A))
    (M.toyCutOutputFree_portSide A (data.toyCutLayers hdata A)
      (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A))
    (M.toyCutOutputFree_portEdge A (data.toyCutLayers hdata A)
      (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A))
    (M.toyCutOutputFree_edgeForm A (data.toyCutLayers hdata A)
      (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A) hC)
    Finset.univ Finset.univ
  have hi : (data.toyCutOutput hdata A true).incidence.PieceIsFour Finset.univ Finset.univ ↔
      (M.toyFreePiece A).PieceIsFour Finset.univ Finset.univ := by
    simpa only [Finset.map_univ_equiv] using ht
  exact hi.trans (freePiece_four M hdata.linePathWellFormed hC A)

private theorem fixedSelection_four (data : MoleculeData) (hdata : data.WellFormed)
    (hC : data.IsCMolecule) (A B : Finset data.incidence.Atom) (hdis : Disjoint A B) :
    (data.toyCutOutput hdata A false).incidence.PieceIsFour Finset.univ
      (data.toyCutRemainingSelection hdata A B) ↔ data.incidence.PieceIsFour Aᶜ B := by
  let M := data.incidence
  let R := M.toyRefinementPiece Aᶜ Aᶜ
  let atoms := M.toyCutOutputFixedAtomEquiv A (data.toyCutLayers hdata A)
    (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A)
  let ports := M.toyCutOutputFixedPortEquiv A (data.toyCutLayers hdata A)
    (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A)
  let edges := M.toyCutOutputFixedEdgeEmbedding A (data.toyCutLayers hdata A)
    (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A)
  have hp := M.toyCutOutputFixed_preserves A (data.toyCutLayers hdata A)
    (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A) hC
  have ht := RawIncidence.toyReline_pieceIsFour atoms ports edges
    (M.toyRefinementPiece_isCMolecule hC Aᶜ Aᶜ)
    (data.toyCutOutput_isCMolecule hdata A false hC)
    hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 Finset.univ (M.toyRefinementAtoms Aᶜ B)
  have hi : (data.toyCutOutput hdata A false).incidence.PieceIsFour Finset.univ
      (data.toyCutRemainingSelection hdata A B) ↔
        R.PieceIsFour Finset.univ (M.toyRefinementAtoms Aᶜ B) := by
    simpa only [Finset.map_univ_equiv, atoms, M,
      data.toyCutRemainingSelection_fixed_map] using ht
  apply hi.trans
  have hB : B ⊆ Aᶜ \ (∅ : Finset M.Atom) := by
    intro a ha
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr
      (fun hA => Finset.disjoint_left.mp hdis hA ha), Finset.notMem_empty _⟩
  simpa only [Finset.sdiff_empty, M.toyRefinementAtoms_eq_univ (Finset.Subset.refl Aᶜ)] using
    M.toyRefinementPiece_nested_four hdata.linePathWellFormed hC
      (S := Aᶜ) (A := Aᶜ) (B := ∅) (C := B)
      (Finset.Subset.refl _) (Finset.empty_subset _) hB

/-- The entire actual second free output is a four exactly when the
original selected piece has that shape after the first cut. -/
theorem toyCutSecondOutput_free_four (data : MoleculeData) (hdata : data.WellFormed)
    (hC : data.IsCMolecule) (A B : Finset data.incidence.Atom) (hdis : Disjoint A B) :
    (data.toyCutSecondOutput hdata A B true).incidence.PieceIsFour Finset.univ Finset.univ ↔
      data.incidence.PieceIsFour Aᶜ B :=
  ((data.toyCutOutput hdata A false).toyCutOutput_free_four
    (data.toyCutOutput_wellFormed hdata A false)
    (data.toyCutOutput_isCMolecule hdata A false hC)
    (data.toyCutRemainingSelection hdata A B)).trans
      (fixedSelection_four data hdata hC A B hdis)

end MoleculeData
end
end Boltzmann.Molecule
