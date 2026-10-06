module

public import Boltzmann.Molecule.Cutting.ToyCutOperationShapes
public import Boltzmann.Molecule.Cutting.ToyCutOutputFixed

/-!
# Whole second-free-output shapes in the original chronological state

Only the first fixed remainder is cut a second time. Its actual atom
selection is the image of the original residual pullback, pointwise. The
fixed-output incidence transport and the existing nested-piece theorems
then identify the whole second free output with the original predicates
at `Aᶜ, B`. Every fixed end produced by the first operation is retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section
attribute [local instance] Classical.propDecidable

private abbrev fixedAtoms (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom) :=
  data.incidence.toyCutOutputFixedAtomEquiv A (data.toyCutLayers hdata A)
    (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A)

/-- The actual next selection is exactly the mapped original residual pullback. -/
theorem toyCutRemainingSelection_fixed_map (data : MoleculeData) (hdata : data.WellFormed)
    (A B : Finset data.incidence.Atom) :
    (data.incidence.toyRefinementAtoms Aᶜ B).map
      (fixedAtoms data hdata A).toEmbedding = data.toyCutRemainingSelection hdata A B := by
  ext atom
  rw [Finset.mem_map_equiv, data.incidence.mem_toyRefinementAtoms,
    data.mem_toyCutRemainingSelection]
  have hd := data.incidence.toyCutOutputFixed_atom_decode A (data.toyCutLayers hdata A)
    (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A)
    ((fixedAtoms data hdata A).symm atom)
  change (data.toyCutOutputAtoms hdata A false
    ((fixedAtoms data hdata A) ((fixedAtoms data hdata A).symm atom))).1 = _ at hd
  rw [Equiv.apply_symm_apply] at hd
  rw [hd]

private theorem fixedSelection_shapes (data : MoleculeData) (hdata : data.WellFormed)
    (hC : data.IsCMolecule) (A B : Finset data.incidence.Atom) (hdis : Disjoint A B) :
    ((data.toyCutOutput hdata A false).incidence.PieceIsElementary Finset.univ
      (data.toyCutRemainingSelection hdata A B) ↔ data.incidence.PieceIsElementary Aᶜ B) ∧
    ((data.toyCutOutput hdata A false).incidence.PieceIsThirtyThree Finset.univ
      (data.toyCutRemainingSelection hdata A B) ↔ data.incidence.PieceIsThirtyThree Aᶜ B) := by
  let M := data.incidence
  let R := M.toyRefinementPiece Aᶜ Aᶜ
  let atoms := fixedAtoms data hdata A
  let ports := M.toyCutOutputFixedPortEquiv A (data.toyCutLayers hdata A)
    (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A)
  let edges := M.toyCutOutputFixedEdgeEmbedding A (data.toyCutLayers hdata A)
    (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A)
  have hp := M.toyCutOutputFixed_preserves A (data.toyCutLayers hdata A)
    (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A) hC
  have hR : R.IsCMolecule := M.toyRefinementPiece_isCMolecule hC Aᶜ Aᶜ
  have hF := data.toyCutOutput_isCMolecule hdata A false hC
  have he := RawIncidence.toyReline_pieceIsElementary atoms ports edges hR hF
    hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 Finset.univ (M.toyRefinementAtoms Aᶜ B)
  have ht := RawIncidence.toyReline_pieceIsThirtyThree atoms ports edges hR hF
    hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 Finset.univ (M.toyRefinementAtoms Aᶜ B)
  have hB : B ⊆ Aᶜ \ (∅ : Finset M.Atom) := by
    intro a ha
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr
      (fun hA => Finset.disjoint_left.mp hdis hA ha), Finset.notMem_empty _⟩
  have hne := M.toyRefinementPiece_nested_elementary hdata.linePathWellFormed hC
    (S := Aᶜ) (A := Aᶜ) (B := ∅) (C := B)
    (Finset.Subset.refl _) (Finset.empty_subset _) hB
  have hnt := M.toyRefinementPiece_nested_thirtyThree hdata.linePathWellFormed hC
    (S := Aᶜ) (A := Aᶜ) (B := ∅) (C := B)
    (Finset.Subset.refl _) (Finset.empty_subset _) hB
  have he' :
      (data.toyCutOutput hdata A false).incidence.PieceIsElementary Finset.univ
        (data.toyCutRemainingSelection hdata A B) ↔
          R.PieceIsElementary Finset.univ (M.toyRefinementAtoms Aᶜ B) := by
    simpa only [Finset.map_univ_equiv, atoms, M,
      data.toyCutRemainingSelection_fixed_map] using he
  have ht' :
      (data.toyCutOutput hdata A false).incidence.PieceIsThirtyThree Finset.univ
        (data.toyCutRemainingSelection hdata A B) ↔
          R.PieceIsThirtyThree Finset.univ (M.toyRefinementAtoms Aᶜ B) := by
    simpa only [Finset.map_univ_equiv, atoms, M,
      data.toyCutRemainingSelection_fixed_map] using ht
  refine ⟨he'.trans ?_, ht'.trans ?_⟩
  · simpa only [Finset.sdiff_empty, M.toyRefinementAtoms_eq_univ (Finset.Subset.refl Aᶜ)]
      using hne
  · simpa only [Finset.sdiff_empty, M.toyRefinementAtoms_eq_univ (Finset.Subset.refl Aᶜ)]
      using hnt

/-- The entire second free output has precisely the elementary shape in
the original state after the first cut. -/
theorem toyCutSecondOutput_free_elementary (data : MoleculeData) (hdata : data.WellFormed)
    (hC : data.IsCMolecule) (A B : Finset data.incidence.Atom) (hdis : Disjoint A B) :
    (data.toyCutSecondOutput hdata A B true).incidence.PieceIsElementary
      Finset.univ Finset.univ ↔ data.incidence.PieceIsElementary Aᶜ B :=
  ((data.toyCutOutput hdata A false).toyCutOutput_free_elementary
    (data.toyCutOutput_wellFormed hdata A false)
    (data.toyCutOutput_isCMolecule hdata A false hC)
    (data.toyCutRemainingSelection hdata A B)).trans
      (fixedSelection_shapes data hdata hC A B hdis).1

/-- The entire second free output has precisely the original thirty-three
shape at the same chronological state and selected atoms. -/
theorem toyCutSecondOutput_free_thirtyThree (data : MoleculeData) (hdata : data.WellFormed)
    (hC : data.IsCMolecule) (A B : Finset data.incidence.Atom) (hdis : Disjoint A B) :
    (data.toyCutSecondOutput hdata A B true).incidence.PieceIsThirtyThree
      Finset.univ Finset.univ ↔ data.incidence.PieceIsThirtyThree Aᶜ B :=
  ((data.toyCutOutput hdata A false).toyCutOutput_free_thirtyThree
    (data.toyCutOutput_wellFormed hdata A false)
    (data.toyCutOutput_isCMolecule hdata A false hC)
    (data.toyCutRemainingSelection hdata A B)).trans
      (fixedSelection_shapes data hdata hC A B hdis).2

end
end Boltzmann.Molecule.MoleculeData
