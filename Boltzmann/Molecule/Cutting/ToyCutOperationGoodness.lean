module

public import Boltzmann.Molecule.Cutting.ToyCutOperationShapes
public import Boltzmann.Molecule.Cutting.ToyCutOperationReader
public import Boltzmann.Molecule.Cutting.ToyGoodnessRefinement

/-!
# Definition 9.4 on an actual whole free output

The support is the exact image of one supplied original support under the
actual cut reader. Its pullback to the existing free-piece carrier is
proved to be the original free-piece reader, pointwise at every edge and
atom. Thus whole-output goodness is equivalent to the original goodness
predicate for the original selected atoms. No goodness premise is added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section
attribute [local instance] Classical.propDecidable

private theorem freePiece_goodness (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hC : M.IsCMolecule) (layers : LayerData M) (A : Finset M.Atom)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d M)) :
    (M.toyFreePiece A).ToyGoodThirtyThree (M.toyFreeLayerReaders layers A) d epsilon
      (M.toyFreeAssociatedReader d A '' support) Finset.univ Finset.univ ↔
      M.ToyGoodThirtyThree layers d epsilon support Finset.univ A := by
  let R := M.toyRefinementPiece Finset.univ A
  let F := M.toyFreePiece A
  have hform : ∀ e : R.Edge, F.edgeForm e = R.edgeForm e := by
    intro e
    change _ = if M.SegmentIntact Finset.univ _ then _ else _
    rw [ite_eq_left (M.segmentIntact_univ _)]
  have ht := RawIncidence.toyReline_goodThirtyThree
    (M := R) (N := F) (Equiv.refl _) (Equiv.refl _) (Function.Embedding.refl _)
    (M.toyRefinementPiece_isCMolecule hC Finset.univ A) (M.toyFreePiece_isCMolecule hC A)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hform
    (M.toyRefinementLayerReaders layers Finset.univ A) (M.toyFreeLayerReaders layers A)
    (fun _ => rfl) d epsilon (M.toyFreeAssociatedReader d A '' support)
    Finset.univ Finset.univ
  have hid : RawIncidence.toyRelineAssociatedReader
      (M := R) (N := F) (Equiv.refl _) (Function.Embedding.refl _) d = id := rfl
  have hi : F.ToyGoodThirtyThree (M.toyFreeLayerReaders layers A) d epsilon
      (M.toyFreeAssociatedReader d A '' support) Finset.univ Finset.univ ↔
      R.ToyGoodThirtyThree (M.toyRefinementLayerReaders layers Finset.univ A) d epsilon
        (M.toyFreeAssociatedReader d A '' support) Finset.univ Finset.univ := by
    simpa only [Finset.map_univ_equiv, hid, Set.image_id] using ht
  apply hi.trans
  simpa only [Finset.sdiff_empty, M.toyRefinementAtoms_eq_univ (Finset.Subset.refl A)] using
    M.toyRefinementPiece_nested_goodThirtyThree hpath hC layers d epsilon support
      (S := Finset.univ) (A := A) (B := ∅) (C := A)
      (Finset.subset_univ _) (Finset.empty_subset _) (by simp)

namespace MoleculeData

private theorem freeReader_composition (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom) (d : ℕ) :
    RawIncidence.toyRelineAssociatedReader
      (data.incidence.toyCutOutputFreeAtomEquiv A (data.toyCutLayers hdata A)
        (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A))
      (data.incidence.toyCutOutputFreeEdgeEmbedding A (data.toyCutLayers hdata A)
        (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A)) d ∘
      data.toyCutOutputReader hdata A true d = data.incidence.toyFreeAssociatedReader d A := by
  funext z
  apply Prod.ext
  · funext edge
    change z.1 (data.toyCutOutputEdgeOriginal hdata A true
      (data.incidence.toyCutOutputFreeEdgeEmbedding A (data.toyCutLayers hdata A)
        (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A) edge)) = _
    exact congrArg z.1 (congrArg Prod.fst
      (data.incidence.toyCutOutputFreeEdgeEmbedding_decode A (data.toyCutLayers hdata A)
        (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A) edge))
  · funext atom
    exact congrArg z.2 (data.incidence.toyCutOutputFreeAtomEquiv_decode A
      (data.toyCutLayers hdata A) (data.toyCutLinks hdata A)
      (data.toyCutData_wellFormed hdata A) atom)

/-- Whole first-output goodness is exactly the original selected-piece
predicate on the same source support and the actual cut-reader image. -/
theorem toyCutOutput_free_goodThirtyThree (data : MoleculeData) (hdata : data.WellFormed)
    (hC : data.IsCMolecule) (A : Finset data.incidence.Atom) (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence)) :
    (data.toyCutOutput hdata A true).incidence.ToyGoodThirtyThree
      (data.toyCutOutput hdata A true).layers d epsilon
      (data.toyCutOutputReader hdata A true d '' support) Finset.univ Finset.univ ↔
      data.incidence.ToyGoodThirtyThree data.layers d epsilon support Finset.univ A := by
  have ht := data.incidence.toyCutOutputFree_goodThirtyThree A (data.toyCutLayers hdata A)
    (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A)
    data.layers (fun _ => rfl) hC d epsilon
    (data.toyCutOutputReader hdata A true d '' support) Finset.univ Finset.univ
  have hi :
      (data.toyCutOutput hdata A true).incidence.ToyGoodThirtyThree
        (data.toyCutOutput hdata A true).layers d epsilon
        (data.toyCutOutputReader hdata A true d '' support) Finset.univ Finset.univ ↔
      (data.incidence.toyFreePiece A).ToyGoodThirtyThree
        (data.incidence.toyFreeLayerReaders data.layers A) d epsilon
        (data.incidence.toyFreeAssociatedReader d A '' support) Finset.univ Finset.univ := by
    rw [Set.image_image] at ht
    simpa only [Finset.map_univ_equiv, ← Function.comp_def, freeReader_composition] using ht
  exact hi.trans (freePiece_goodness data.incidence hdata.linePathWellFormed hC
    data.layers A d epsilon support)

end MoleculeData
end
end Boltzmann.Molecule
