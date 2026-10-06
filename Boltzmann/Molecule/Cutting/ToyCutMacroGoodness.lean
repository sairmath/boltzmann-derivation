module

public import Boltzmann.Molecule.Cutting.ToyCutMacroShapes
public import Boltzmann.Molecule.Cutting.ToyCutOperationSecondGoodness

/-!
# Same-support goodness for the two actual macro branches

The macro is first cut free. Each inner branch reads the same original
support by copying to that actual free macro and then copying to the
chosen inner free or fixed output. The fixed branch is the actual residual
molecule, not another free cut. Existing pointwise reader and incidence
maps preserve the original Definition 9.4 witnesses and their support-wide
inequalities. No goodness premise or factorization assertion is added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section
attribute [local instance] Classical.propDecidable

private theorem fixed_reader_comp (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom) (d : ℕ) :
    RawIncidence.toyRelineAssociatedReader
      (data.incidence.toyCutOutputFixedAtomEquiv A (data.toyCutLayers hdata A)
        (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A))
      (data.incidence.toyCutOutputFixedEdgeEmbedding A (data.toyCutLayers hdata A)
        (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A)) d ∘
      data.toyCutOutputReader hdata A false d = data.incidence.toyFreeAssociatedReader d Aᶜ := by
  funext z
  apply Prod.ext
  · funext e
    exact congrArg z.1 (congrArg Prod.fst
      (data.incidence.toyCutOutputFixed_edge_decode A (data.toyCutLayers hdata A)
        (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A) e))
  · funext a
    exact congrArg z.2 (data.incidence.toyCutOutputFixed_atom_decode A
      (data.toyCutLayers hdata A) (data.toyCutLinks hdata A)
      (data.toyCutData_wellFormed hdata A) a)

private theorem fixed_whole_goodness (data : MoleculeData) (hdata : data.WellFormed)
    (hC : data.IsCMolecule) (A : Finset data.incidence.Atom) (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence)) :
    (data.toyCutOutput hdata A false).incidence.ToyGoodThirtyThree
      (data.toyCutOutput hdata A false).layers d epsilon
      (data.toyCutOutputReader hdata A false d '' support) Finset.univ Finset.univ ↔
      data.incidence.ToyGoodThirtyThree data.layers d epsilon support Aᶜ Aᶜ := by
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
    (data.toyCutOutputReader hdata A false d '' support) Finset.univ Finset.univ
  dsimp only [atoms, edges, M] at ht
  rw [Set.image_image] at ht
  have hi :
      (data.toyCutOutput hdata A false).incidence.ToyGoodThirtyThree
        (data.toyCutOutput hdata A false).layers d epsilon
        (data.toyCutOutputReader hdata A false d '' support) Finset.univ Finset.univ ↔
      R.ToyGoodThirtyThree (M.toyRefinementLayerReaders data.layers Aᶜ Aᶜ) d epsilon
        (M.toyFreeAssociatedReader d Aᶜ '' support) Finset.univ Finset.univ := by
    simpa only [Finset.map_univ_equiv, ← Function.comp_def, fixed_reader_comp] using ht
  apply hi.trans
  simpa only [Finset.sdiff_empty, M.toyRefinementAtoms_eq_univ (Finset.Subset.refl Aᶜ)] using
    M.toyRefinementPiece_nested_goodThirtyThree hdata.linePathWellFormed hC data.layers
      d epsilon support (S := Aᶜ) (A := Aᶜ) (B := ∅) (C := Aᶜ)
      (Finset.Subset.refl _) (Finset.empty_subset _) (by simp)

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

private theorem macro_reader_comp (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom) (d : ℕ) :
    RawIncidence.toyRelineAssociatedReader
      (M := data.incidence.toyRefinementPiece Finset.univ A)
      (macroAtoms data hdata A)
      (data.incidence.toyCutOutputFreeEdgeEmbedding A (data.toyCutLayers hdata A)
        (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A)) d ∘
      data.toyCutOutputReader hdata A true d = data.incidence.toyFreeAssociatedReader d A := by
  funext z
  apply Prod.ext
  · funext e
    exact congrArg z.1 (congrArg Prod.fst
      (data.incidence.toyCutOutputFreeEdgeEmbedding_decode A (data.toyCutLayers hdata A)
        (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A) e))
  · funext a
    exact congrArg z.2 (data.incidence.toyCutOutputFreeAtomEquiv_decode A
      (data.toyCutLayers hdata A) (data.toyCutLinks hdata A)
      (data.toyCutData_wellFormed hdata A) a)

private theorem macro_comparisons (data : MoleculeData) (hdata : data.WellFormed)
    (hC : data.IsCMolecule) (A B : Finset data.incidence.Atom) (hBA : B ⊆ A)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence)) :
    let F := data.toyCutOutput hdata A true
    let selected := data.toyCutFreeSelection hdata A B
    let image := data.toyCutOutputReader hdata A true d '' support
    (F.incidence.ToyGoodThirtyThree F.layers d epsilon image Finset.univ selected ↔
      data.incidence.ToyGoodThirtyThree data.layers d epsilon support Finset.univ B) ∧
    (F.incidence.ToyGoodThirtyThree F.layers d epsilon image selectedᶜ selectedᶜ ↔
      data.incidence.ToyGoodThirtyThree data.layers d epsilon support Bᶜ (A \ B)) := by
  let M := data.incidence
  let R := M.toyRefinementPiece Finset.univ A
  let F := data.toyCutOutput hdata A true
  let atoms := macroAtoms data hdata A
  let ports := M.toyCutOutputFreePortEquiv A (data.toyCutLayers hdata A)
    (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A)
  let edges := M.toyCutOutputFreeEdgeEmbedding A (data.toyCutLayers hdata A)
    (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A)
  have ha : ∀ p, F.incidence.portAtom (ports p) = atoms (R.portAtom p) :=
    M.toyCutOutputFree_portAtom A (data.toyCutLayers hdata A)
      (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A)
  have hs : ∀ p, F.incidence.portSide (ports p) = R.portSide p :=
    M.toyCutOutputFree_portSide A (data.toyCutLayers hdata A)
      (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A)
  have he : ∀ p, F.incidence.portEdge (ports p) = edges (R.portEdge p) :=
    M.toyCutOutputFree_portEdge A (data.toyCutLayers hdata A)
      (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A)
  have hf : ∀ e, F.incidence.edgeForm (edges e) = R.edgeForm e := by
    intro e
    rw [M.toyCutOutputFree_edgeForm A (data.toyCutLayers hdata A)
      (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A) hC]
    change _ = if M.SegmentIntact Finset.univ _ then _ else _
    rw [ite_eq_left (M.segmentIntact_univ _)]
  have hlayer : ∀ a : R.Atom, (F.layers.atomLayer (atoms a)).1 =
      ((M.toyRefinementLayerReaders data.layers Finset.univ A).atomLayer a).1 := by
    intro a
    rw [M.toyCutOutputFree_atomLayer]
    rfl
  have transport := RawIncidence.toyReline_goodThirtyThree (M := R) (N := F.incidence)
    atoms ports edges (M.toyRefinementPiece_isCMolecule hC Finset.univ A)
    (data.toyCutOutput_isCMolecule hdata A true hC) ha hs he hf
    (M.toyRefinementLayerReaders data.layers Finset.univ A) F.layers hlayer d epsilon
    (data.toyCutOutputReader hdata A true d '' support)
  have hm := transport Finset.univ (M.toyRefinementAtoms A B)
  have hr := transport (M.toyRefinementAtoms A (A \ B)) (M.toyRefinementAtoms A (A \ B))
  have hread : (fun z => RawIncidence.toyRelineAssociatedReader
      (M := R) (N := F.incidence) atoms edges d (data.toyCutOutputReader hdata A true d z)) =
      M.toyFreeAssociatedReader d A := macro_reader_comp data hdata A d
  rw [Set.image_image, hread] at hm hr
  dsimp only [atoms, M] at hm hr
  rw [Finset.map_univ_equiv, macro_selection_map] at hm
  rw [macro_remaining_map] at hr
  have hn₁ := M.toyRefinementPiece_nested_goodThirtyThree hdata.linePathWellFormed hC
    data.layers d epsilon support (S := Finset.univ) (A := A) (B := ∅) (C := B)
    (Finset.subset_univ _) (Finset.empty_subset _) (by simpa using hBA)
  have hn₂ := M.toyRefinementPiece_nested_goodThirtyThree hdata.linePathWellFormed hC
    data.layers d epsilon support (S := Finset.univ) (A := A) (B := B) (C := A \ B)
    (Finset.subset_univ _) hBA (Finset.Subset.refl _)
  simp only [Finset.sdiff_empty, M.toyRefinementAtoms_eq_univ (Finset.Subset.refl A)] at hn₁
  simp only [← Finset.compl_eq_univ_sdiff] at hn₂
  exact ⟨hm.trans hn₁, hr.trans hn₂⟩

/-- The inner free branch reads the original goodness of `B`, using the
literal original-to-macro-to-inner-free reader on one common support. -/
theorem toyCutMacro_free_goodThirtyThree (data : MoleculeData) (hdata : data.WellFormed)
    (hC : data.IsCMolecule) (A B : Finset data.incidence.Atom) (hBA : B ⊆ A)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence)) :
    let F := data.toyCutOutput hdata A true
    let hF := data.toyCutOutput_wellFormed hdata A true
    let selected := data.toyCutFreeSelection hdata A B
    (F.toyCutOutput hF selected true).incidence.ToyGoodThirtyThree
      (F.toyCutOutput hF selected true).layers d epsilon
      ((F.toyCutOutputReader hF selected true d ∘ data.toyCutOutputReader hdata A true d) '' support)
      Finset.univ Finset.univ ↔
      data.incidence.ToyGoodThirtyThree data.layers d epsilon support Finset.univ B := by
  dsimp only
  simpa only [Set.image_image, ← Function.comp_def] using
    ((data.toyCutOutput hdata A true).toyCutOutput_free_goodThirtyThree
    (data.toyCutOutput_wellFormed hdata A true)
    (data.toyCutOutput_isCMolecule hdata A true hC)
    (data.toyCutFreeSelection hdata A B) d epsilon
    (data.toyCutOutputReader hdata A true d '' support)).trans
      (macro_comparisons data hdata hC A B hBA d epsilon support).1

/-- The final inner branch is the actual fixed remainder. Its original
state is `Bᶜ, A \ B`, with the same sequential reader and original support. -/
theorem toyCutMacro_fixed_goodThirtyThree (data : MoleculeData) (hdata : data.WellFormed)
    (hC : data.IsCMolecule) (A B : Finset data.incidence.Atom) (hBA : B ⊆ A)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence)) :
    let F := data.toyCutOutput hdata A true
    let hF := data.toyCutOutput_wellFormed hdata A true
    let selected := data.toyCutFreeSelection hdata A B
    (F.toyCutOutput hF selected false).incidence.ToyGoodThirtyThree
      (F.toyCutOutput hF selected false).layers d epsilon
      ((F.toyCutOutputReader hF selected false d ∘ data.toyCutOutputReader hdata A true d) '' support)
      Finset.univ Finset.univ ↔
      data.incidence.ToyGoodThirtyThree data.layers d epsilon support Bᶜ (A \ B) := by
  dsimp only
  simpa only [Set.image_image, ← Function.comp_def] using
    (fixed_whole_goodness (data.toyCutOutput hdata A true)
    (data.toyCutOutput_wellFormed hdata A true)
    (data.toyCutOutput_isCMolecule hdata A true hC)
    (data.toyCutFreeSelection hdata A B) d epsilon
    (data.toyCutOutputReader hdata A true d '' support)).trans
      (macro_comparisons data hdata hC A B hBA d epsilon support).2

end
end Boltzmann.Molecule.MoleculeData
