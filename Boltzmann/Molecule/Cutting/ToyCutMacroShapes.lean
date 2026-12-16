module

public import Boltzmann.Molecule.Cutting.ToyCutMacro
public import Boltzmann.Molecule.Cutting.ToyCutOperationFour

/-!
# Whole shapes in an actual binary macro refinement

The macro is first cut free. Its first internal piece is cut free, while
its last internal piece is the actual fixed remainder of that cut. The
existing explicit maps and current-state cut predicates identify these
whole output shapes with the original states `univ, B` and `Bᶜ, A \ B`.
The macro's outer fixed remainder is never used as an inner input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section
attribute [local instance] Classical.propDecidable

private theorem shapes_map {M N : RawIncidence}
    (atoms : M.Atom ≃ N.Atom) (ports : M.Port ≃ N.Port) (edges : M.Edge ↪ N.Edge)
    (hM : M.IsCMolecule) (hN : N.IsCMolecule)
    (ha : ∀ p, N.portAtom (ports p) = atoms (M.portAtom p))
    (hs : ∀ p, N.portSide (ports p) = M.portSide p)
    (he : ∀ p, N.portEdge (ports p) = edges (M.portEdge p))
    (hf : ∀ e, N.edgeForm (edges e) = M.edgeForm e) (S T : Finset M.Atom) :
    (N.PieceIsElementary (S.map atoms.toEmbedding) (T.map atoms.toEmbedding) ↔
      M.PieceIsElementary S T) ∧
    (N.PieceIsFour (S.map atoms.toEmbedding) (T.map atoms.toEmbedding) ↔ M.PieceIsFour S T) ∧
    (N.PieceIsThirtyThree (S.map atoms.toEmbedding) (T.map atoms.toEmbedding) ↔
      M.PieceIsThirtyThree S T) :=
  ⟨RawIncidence.toyReline_pieceIsElementary atoms ports edges hM hN ha hs he hf S T,
   RawIncidence.toyReline_pieceIsFour atoms ports edges hM hN ha hs he hf S T,
   RawIncidence.toyReline_pieceIsThirtyThree atoms ports edges hM hN ha hs he hf S T⟩

namespace MoleculeData

private theorem fixed_whole_shapes (data : MoleculeData) (hdata : data.WellFormed)
    (hC : data.IsCMolecule) (A : Finset data.incidence.Atom) :
    ((data.toyCutOutput hdata A false).incidence.PieceIsElementary Finset.univ Finset.univ ↔
      data.incidence.PieceIsElementary Aᶜ Aᶜ) ∧
    ((data.toyCutOutput hdata A false).incidence.PieceIsFour Finset.univ Finset.univ ↔
      data.incidence.PieceIsFour Aᶜ Aᶜ) ∧
    ((data.toyCutOutput hdata A false).incidence.PieceIsThirtyThree Finset.univ Finset.univ ↔
      data.incidence.PieceIsThirtyThree Aᶜ Aᶜ) := by
  let M := data.incidence
  let R := M.toyRefinementPiece Aᶜ Aᶜ
  have hp := M.toyCutOutputFixed_preserves A (data.toyCutLayers hdata A)
    (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A) hC
  have hm := shapes_map
    (M.toyCutOutputFixedAtomEquiv A (data.toyCutLayers hdata A)
      (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A))
    (M.toyCutOutputFixedPortEquiv A (data.toyCutLayers hdata A)
      (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A))
    (M.toyCutOutputFixedEdgeEmbedding A (data.toyCutLayers hdata A)
      (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A))
    (M.toyRefinementPiece_isCMolecule hC Aᶜ Aᶜ)
    (data.toyCutOutput_isCMolecule hdata A false hC)
    hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 Finset.univ Finset.univ
  simp only [Finset.map_univ_equiv] at hm
  have he := M.toyRefinementPiece_nested_elementary hdata.linePathWellFormed hC
    (S := Aᶜ) (A := Aᶜ) (B := ∅) (C := Aᶜ)
    (Finset.Subset.refl _) (Finset.empty_subset _) (by simp)
  have hf := M.toyRefinementPiece_nested_four hdata.linePathWellFormed hC
    (S := Aᶜ) (A := Aᶜ) (B := ∅) (C := Aᶜ)
    (Finset.Subset.refl _) (Finset.empty_subset _) (by simp)
  have ht := M.toyRefinementPiece_nested_thirtyThree hdata.linePathWellFormed hC
    (S := Aᶜ) (A := Aᶜ) (B := ∅) (C := Aᶜ)
    (Finset.Subset.refl _) (Finset.empty_subset _) (by simp)
  simp only [Finset.sdiff_empty, M.toyRefinementAtoms_eq_univ (Finset.Subset.refl Aᶜ)] at he hf ht
  exact ⟨hm.1.trans he, hm.2.1.trans hf, hm.2.2.trans ht⟩

private abbrev macroAtoms (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom) :=
  data.incidence.toyCutOutputFreeAtomEquiv A (data.toyCutLayers hdata A)
    (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A)

private theorem macro_selection_map (data : MoleculeData) (hdata : data.WellFormed)
    (A B : Finset data.incidence.Atom) :
    (data.incidence.toyRefinementAtoms A B).map (macroAtoms data hdata A).toEmbedding =
      data.toyCutFreeSelection hdata A B := by
  ext atom
  rw [Finset.mem_map_equiv, data.incidence.mem_toyRefinementAtoms,
    data.mem_toyCutFreeSelection]
  have hd := data.incidence.toyCutOutputFreeAtomEquiv_decode A (data.toyCutLayers hdata A)
    (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A)
    ((macroAtoms data hdata A).symm atom)
  change (data.toyCutOutputAtoms hdata A true
    ((macroAtoms data hdata A) ((macroAtoms data hdata A).symm atom))).1 = _ at hd
  rw [Equiv.apply_symm_apply] at hd
  rw [hd]

private theorem macro_remaining_map (data : MoleculeData) (hdata : data.WellFormed)
    (A B : Finset data.incidence.Atom) :
    (data.incidence.toyRefinementAtoms A (A \ B)).map (macroAtoms data hdata A).toEmbedding =
      (data.toyCutFreeSelection hdata A B)ᶜ := by
  rw [macro_selection_map]
  ext atom
  rw [data.mem_toyCutFreeSelection, Finset.mem_compl, data.mem_toyCutFreeSelection,
    Finset.mem_sdiff]
  exact and_iff_right ((decide_eq_true_iff).mp (data.toyCutOutputAtoms hdata A true atom).2)

private theorem macro_comparisons (data : MoleculeData) (hdata : data.WellFormed)
    (hC : data.IsCMolecule) (A B : Finset data.incidence.Atom) (hBA : B ⊆ A) :
    let F := (data.toyCutOutput hdata A true).incidence
    let selected := data.toyCutFreeSelection hdata A B
    ((F.PieceIsElementary Finset.univ selected ↔ data.incidence.PieceIsElementary Finset.univ B) ∧
     (F.PieceIsFour Finset.univ selected ↔ data.incidence.PieceIsFour Finset.univ B) ∧
     (F.PieceIsThirtyThree Finset.univ selected ↔ data.incidence.PieceIsThirtyThree Finset.univ B)) ∧
    ((F.PieceIsElementary selectedᶜ selectedᶜ ↔ data.incidence.PieceIsElementary Bᶜ (A \ B)) ∧
     (F.PieceIsFour selectedᶜ selectedᶜ ↔ data.incidence.PieceIsFour Bᶜ (A \ B)) ∧
     (F.PieceIsThirtyThree selectedᶜ selectedᶜ ↔ data.incidence.PieceIsThirtyThree Bᶜ (A \ B))) := by
  let M := data.incidence
  let R := M.toyRefinementPiece Finset.univ A
  let F := (data.toyCutOutput hdata A true).incidence
  let atoms := macroAtoms data hdata A
  let ports := M.toyCutOutputFreePortEquiv A (data.toyCutLayers hdata A)
    (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A)
  let edges := M.toyCutOutputFreeEdgeEmbedding A (data.toyCutLayers hdata A)
    (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A)
  have ha : ∀ p, F.portAtom (ports p) = atoms (R.portAtom p) :=
    M.toyCutOutputFree_portAtom A (data.toyCutLayers hdata A)
      (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A)
  have hs : ∀ p, F.portSide (ports p) = R.portSide p :=
    M.toyCutOutputFree_portSide A (data.toyCutLayers hdata A)
      (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A)
  have he : ∀ p, F.portEdge (ports p) = edges (R.portEdge p) :=
    M.toyCutOutputFree_portEdge A (data.toyCutLayers hdata A)
      (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A)
  have hf : ∀ e, F.edgeForm (edges e) = R.edgeForm e := by
    intro e
    rw [M.toyCutOutputFree_edgeForm A (data.toyCutLayers hdata A)
      (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A) hC]
    change _ = if M.SegmentIntact Finset.univ _ then _ else _
    rw [ite_eq_left (M.segmentIntact_univ _)]
  have hm := shapes_map (M := R) (N := F) atoms ports edges (M.toyRefinementPiece_isCMolecule hC Finset.univ A)
    (data.toyCutOutput_isCMolecule hdata A true hC) ha hs he hf
    Finset.univ (M.toyRefinementAtoms A B)
  have hr := shapes_map (M := R) (N := F) atoms ports edges (M.toyRefinementPiece_isCMolecule hC Finset.univ A)
    (data.toyCutOutput_isCMolecule hdata A true hC) ha hs he hf
    (M.toyRefinementAtoms A (A \ B)) (M.toyRefinementAtoms A (A \ B))
  dsimp only [atoms, M] at hm hr
  rw [Finset.map_univ_equiv, macro_selection_map] at hm
  rw [macro_remaining_map] at hr
  have he₁ := M.toyRefinementPiece_nested_elementary hdata.linePathWellFormed hC
    (S := Finset.univ) (A := A) (B := ∅) (C := B)
    (Finset.subset_univ _) (Finset.empty_subset _) (by simpa using hBA)
  have hf₁ := M.toyRefinementPiece_nested_four hdata.linePathWellFormed hC
    (S := Finset.univ) (A := A) (B := ∅) (C := B)
    (Finset.subset_univ _) (Finset.empty_subset _) (by simpa using hBA)
  have ht₁ := M.toyRefinementPiece_nested_thirtyThree hdata.linePathWellFormed hC
    (S := Finset.univ) (A := A) (B := ∅) (C := B)
    (Finset.subset_univ _) (Finset.empty_subset _) (by simpa using hBA)
  simp only [Finset.sdiff_empty, M.toyRefinementAtoms_eq_univ (Finset.Subset.refl A)] at he₁ hf₁ ht₁
  have he₂ := M.toyRefinementPiece_nested_elementary hdata.linePathWellFormed hC
    (S := Finset.univ) (A := A) (B := B) (C := A \ B)
    (Finset.subset_univ _) hBA (Finset.Subset.refl _)
  have hf₂ := M.toyRefinementPiece_nested_four hdata.linePathWellFormed hC
    (S := Finset.univ) (A := A) (B := B) (C := A \ B)
    (Finset.subset_univ _) hBA (Finset.Subset.refl _)
  have ht₂ := M.toyRefinementPiece_nested_thirtyThree hdata.linePathWellFormed hC
    (S := Finset.univ) (A := A) (B := B) (C := A \ B)
    (Finset.subset_univ _) hBA (Finset.Subset.refl _)
  simp only [← Finset.compl_eq_univ_sdiff] at he₂ hf₂ ht₂
  exact ⟨⟨hm.1.trans he₁, hm.2.1.trans hf₁, hm.2.2.trans ht₁⟩,
    ⟨hr.1.trans he₂, hr.2.1.trans hf₂, hr.2.2.trans ht₂⟩⟩

/-- The whole inner free output has the original elementary shape at the
same macro-first chronological state. -/
theorem toyCutMacro_free_elementary (data : MoleculeData) (hdata : data.WellFormed)
    (hC : data.IsCMolecule) (A B : Finset data.incidence.Atom) (hBA : B ⊆ A) :
    ((data.toyCutOutput hdata A true).toyCutOutput
      (data.toyCutOutput_wellFormed hdata A true)
      (data.toyCutFreeSelection hdata A B) true).incidence.PieceIsElementary
        Finset.univ Finset.univ ↔ data.incidence.PieceIsElementary Finset.univ B :=
  ((data.toyCutOutput hdata A true).toyCutOutput_free_elementary
    (data.toyCutOutput_wellFormed hdata A true)
    (data.toyCutOutput_isCMolecule hdata A true hC)
    (data.toyCutFreeSelection hdata A B)).trans
      (macro_comparisons data hdata hC A B hBA).1.1

/-- The whole inner free output has the original four shape at the
same macro-first chronological state. -/
theorem toyCutMacro_free_four (data : MoleculeData) (hdata : data.WellFormed)
    (hC : data.IsCMolecule) (A B : Finset data.incidence.Atom) (hBA : B ⊆ A) :
    ((data.toyCutOutput hdata A true).toyCutOutput
      (data.toyCutOutput_wellFormed hdata A true)
      (data.toyCutFreeSelection hdata A B) true).incidence.PieceIsFour
        Finset.univ Finset.univ ↔ data.incidence.PieceIsFour Finset.univ B :=
  ((data.toyCutOutput hdata A true).toyCutOutput_free_four
    (data.toyCutOutput_wellFormed hdata A true)
    (data.toyCutOutput_isCMolecule hdata A true hC)
    (data.toyCutFreeSelection hdata A B)).trans
      (macro_comparisons data hdata hC A B hBA).1.2.1

/-- The whole inner free output has the original thirtyThree shape at the
same macro-first chronological state. -/
theorem toyCutMacro_free_thirtyThree (data : MoleculeData) (hdata : data.WellFormed)
    (hC : data.IsCMolecule) (A B : Finset data.incidence.Atom) (hBA : B ⊆ A) :
    ((data.toyCutOutput hdata A true).toyCutOutput
      (data.toyCutOutput_wellFormed hdata A true)
      (data.toyCutFreeSelection hdata A B) true).incidence.PieceIsThirtyThree
        Finset.univ Finset.univ ↔ data.incidence.PieceIsThirtyThree Finset.univ B :=
  ((data.toyCutOutput hdata A true).toyCutOutput_free_thirtyThree
    (data.toyCutOutput_wellFormed hdata A true)
    (data.toyCutOutput_isCMolecule hdata A true hC)
    (data.toyCutFreeSelection hdata A B)).trans
      (macro_comparisons data hdata hC A B hBA).1.2.2

/-- The whole inner fixed output has the original elementary shape at the
same macro-first chronological state. -/
theorem toyCutMacro_fixed_elementary (data : MoleculeData) (hdata : data.WellFormed)
    (hC : data.IsCMolecule) (A B : Finset data.incidence.Atom) (hBA : B ⊆ A) :
    ((data.toyCutOutput hdata A true).toyCutOutput
      (data.toyCutOutput_wellFormed hdata A true)
      (data.toyCutFreeSelection hdata A B) false).incidence.PieceIsElementary
        Finset.univ Finset.univ ↔ data.incidence.PieceIsElementary Bᶜ (A \ B) :=
  ((fixed_whole_shapes (data.toyCutOutput hdata A true)
    (data.toyCutOutput_wellFormed hdata A true)
    (data.toyCutOutput_isCMolecule hdata A true hC)
    (data.toyCutFreeSelection hdata A B)).1).trans
      (macro_comparisons data hdata hC A B hBA).2.1

/-- The whole inner fixed output has the original four shape at the
same macro-first chronological state. -/
theorem toyCutMacro_fixed_four (data : MoleculeData) (hdata : data.WellFormed)
    (hC : data.IsCMolecule) (A B : Finset data.incidence.Atom) (hBA : B ⊆ A) :
    ((data.toyCutOutput hdata A true).toyCutOutput
      (data.toyCutOutput_wellFormed hdata A true)
      (data.toyCutFreeSelection hdata A B) false).incidence.PieceIsFour
        Finset.univ Finset.univ ↔ data.incidence.PieceIsFour Bᶜ (A \ B) :=
  ((fixed_whole_shapes (data.toyCutOutput hdata A true)
    (data.toyCutOutput_wellFormed hdata A true)
    (data.toyCutOutput_isCMolecule hdata A true hC)
    (data.toyCutFreeSelection hdata A B)).2.1).trans
      (macro_comparisons data hdata hC A B hBA).2.2.1

/-- The whole inner fixed output has the original thirtyThree shape at the
same macro-first chronological state. -/
theorem toyCutMacro_fixed_thirtyThree (data : MoleculeData) (hdata : data.WellFormed)
    (hC : data.IsCMolecule) (A B : Finset data.incidence.Atom) (hBA : B ⊆ A) :
    ((data.toyCutOutput hdata A true).toyCutOutput
      (data.toyCutOutput_wellFormed hdata A true)
      (data.toyCutFreeSelection hdata A B) false).incidence.PieceIsThirtyThree
        Finset.univ Finset.univ ↔ data.incidence.PieceIsThirtyThree Bᶜ (A \ B) :=
  ((fixed_whole_shapes (data.toyCutOutput hdata A true)
    (data.toyCutOutput_wellFormed hdata A true)
    (data.toyCutOutput_isCMolecule hdata A true hC)
    (data.toyCutFreeSelection hdata A B)).2.2).trans
      (macro_comparisons data hdata hC A B hBA).2.2.2

end MoleculeData
end
end Boltzmann.Molecule
