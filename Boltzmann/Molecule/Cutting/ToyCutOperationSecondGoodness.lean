module

public import Boltzmann.Molecule.Cutting.ToyCutOperationGoodness
public import Boltzmann.Molecule.Cutting.ToyCutOperationSecondShapes

/-!
# Same-support goodness of the actual second free output

The second reader is the actual composition through the first fixed
remainder. The fixed carrier preserves the first cut's fixed ends, and its
reader pullback is the original residual reader. Existing nested goodness
then reads the original state `Aᶜ, B`, with the same support and witnesses.
No independent supports, new goodness premise or integral identity are used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section
attribute [local instance] Classical.propDecidable

private theorem fixedReader_composition (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom) (d : ℕ) :
    RawIncidence.toyRelineAssociatedReader
      (data.incidence.toyCutOutputFixedAtomEquiv A (data.toyCutLayers hdata A)
        (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A))
      (data.incidence.toyCutOutputFixedEdgeEmbedding A (data.toyCutLayers hdata A)
        (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A)) d ∘
      data.toyCutOutputReader hdata A false d = data.incidence.toyFreeAssociatedReader d Aᶜ := by
  funext z
  apply Prod.ext
  · funext edge
    change z.1 (data.toyCutOutputEdgeOriginal hdata A false
      (data.incidence.toyCutOutputFixedEdgeEmbedding A (data.toyCutLayers hdata A)
        (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A) edge)) = _
    exact congrArg z.1 (congrArg Prod.fst
      (data.incidence.toyCutOutputFixed_edge_decode A (data.toyCutLayers hdata A)
        (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A) edge))
  · funext atom
    exact congrArg z.2 (data.incidence.toyCutOutputFixed_atom_decode A
      (data.toyCutLayers hdata A) (data.toyCutLinks hdata A)
      (data.toyCutData_wellFormed hdata A) atom)

private theorem fixedSelection_goodness (data : MoleculeData) (hdata : data.WellFormed)
    (hC : data.IsCMolecule) (A B : Finset data.incidence.Atom) (hdis : Disjoint A B)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence)) :
    (data.toyCutOutput hdata A false).incidence.ToyGoodThirtyThree
      (data.toyCutOutput hdata A false).layers d epsilon
      (data.toyCutOutputReader hdata A false d '' support) Finset.univ
      (data.toyCutRemainingSelection hdata A B) ↔
      data.incidence.ToyGoodThirtyThree data.layers d epsilon support Aᶜ B := by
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
  have hlayer : ∀ a : R.Atom,
      ((data.toyCutOutput hdata A false).layers.atomLayer (atoms a)).1 =
        ((M.toyRefinementLayerReaders data.layers Aᶜ Aᶜ).atomLayer a).1 := by
    intro a
    rw [data.toyCutOutput_atomLayer]
    change (data.layers.atomLayer
      (M.toyCutOutputAtomEquiv A (data.toyCutLayers hdata A) (data.toyCutLinks hdata A)
        (data.toyCutData_wellFormed hdata A) false (atoms a)).1).1 = _
    rw [M.toyCutOutputFixed_atom_decode]
    rfl
  have ht := RawIncidence.toyReline_goodThirtyThree atoms ports edges
    (M.toyRefinementPiece_isCMolecule hC Aᶜ Aᶜ)
    (data.toyCutOutput_isCMolecule hdata A false hC)
    hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
    (M.toyRefinementLayerReaders data.layers Aᶜ Aᶜ)
    (data.toyCutOutput hdata A false).layers hlayer d epsilon
    (data.toyCutOutputReader hdata A false d '' support)
    Finset.univ (M.toyRefinementAtoms Aᶜ B)
  have hi :
      (data.toyCutOutput hdata A false).incidence.ToyGoodThirtyThree
        (data.toyCutOutput hdata A false).layers d epsilon
        (data.toyCutOutputReader hdata A false d '' support) Finset.univ
        (data.toyCutRemainingSelection hdata A B) ↔
      R.ToyGoodThirtyThree (M.toyRefinementLayerReaders data.layers Aᶜ Aᶜ) d epsilon
        (M.toyFreeAssociatedReader d Aᶜ '' support) Finset.univ (M.toyRefinementAtoms Aᶜ B) := by
    dsimp only [atoms, edges, M] at ht
    rw [Set.image_image] at ht
    simpa only [Finset.map_univ_equiv, ← Function.comp_def, fixedReader_composition,
      data.toyCutRemainingSelection_fixed_map] using ht
  apply hi.trans
  have hB : B ⊆ Aᶜ \ (∅ : Finset M.Atom) := by
    intro a ha
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr
      (fun hA => Finset.disjoint_left.mp hdis hA ha), Finset.notMem_empty _⟩
  simpa only [Finset.sdiff_empty, M.toyRefinementAtoms_eq_univ (Finset.Subset.refl Aᶜ)] using
    M.toyRefinementPiece_nested_goodThirtyThree hdata.linePathWellFormed hC data.layers
      d epsilon support (S := Aᶜ) (A := Aᶜ) (B := ∅) (C := B)
      (Finset.Subset.refl _) (Finset.empty_subset _) hB

/-- Whole second-output goodness is the original predicate after the
first cut, on the image of the very same original support. -/
theorem toyCutSecondOutput_free_goodThirtyThree (data : MoleculeData)
    (hdata : data.WellFormed) (hC : data.IsCMolecule)
    (A B : Finset data.incidence.Atom) (hdis : Disjoint A B) (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence)) :
    (data.toyCutSecondOutput hdata A B true).incidence.ToyGoodThirtyThree
      (data.toyCutSecondOutput hdata A B true).layers d epsilon
      (data.toyCutSecondOutputReader hdata A B true d '' support) Finset.univ Finset.univ ↔
      data.incidence.ToyGoodThirtyThree data.layers d epsilon support Aᶜ B := by
  rw [data.toyCutSecondOutputReader_image]
  exact ((data.toyCutOutput hdata A false).toyCutOutput_free_goodThirtyThree
    (data.toyCutOutput_wellFormed hdata A false)
    (data.toyCutOutput_isCMolecule hdata A false hC)
    (data.toyCutRemainingSelection hdata A B) d epsilon
    (data.toyCutOutputReader hdata A false d '' support)).trans
      (fixedSelection_goodness data hdata hC A B hdis d epsilon support)

end
end Boltzmann.Molecule.MoleculeData
