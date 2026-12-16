module

public import Boltzmann.Molecule.Cutting.ToyCutStateGoodness
public import Boltzmann.Molecule.Cutting.ToyCutMacroGoodness
public import Boltzmann.Molecule.Cutting.ToyCutExecutionReaders
public import Boltzmann.Molecule.Cutting.ToyMainCount

/-!
# Goodness of each actual macro output on one original support

The existing macro execution is decorated with its literal composed readers.
Every ordered actual output has the Definition 9.4 goodness of its matching
original refinement entry. The proof transports atom layers and all port
coordinates from the current source state; it introduces no new goodness
premise and never replaces the shared source support by a product.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

variable (M : RawIncidence) (S : Finset M.Atom) {data : MoleculeData}
  (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
  (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule) (hdata : data.WellFormed)
  (layers : LayerData M) (d : ℕ)
  (reader : Definition73AllEdgeRealAssociatedVariables d M →
    Definition73AllEdgeRealAssociatedVariables d data.incidence)
  (hReader : ∀ (p : (M.toyRefinementPiece S S).Port)
    (z : Definition73AllEdgeRealAssociatedVariables d M),
    (reader z).1 (data.incidence.portEdge (stateMap.ports p)) =
      z.1 (M.portEdge (M.toyFreePortEquiv S p).val) ∧
    (reader z).2 (data.incidence.portAtom (stateMap.ports p)) =
      z.2 (M.portAtom (M.toyFreePortEquiv S p).val))
  (hLayer : ∀ a : (M.toyRefinementPiece S S).Atom,
    (data.layers.atomLayer (stateMap.atoms a)).val =
      (layers.atomLayer (M.toyFreeAtomEquiv S a).val).val)
  (epsilon : ℝ) (support : Set (Definition73AllEdgeRealAssociatedVariables d M))
  (focus anchor : Finset M.Atom)

include hpath hC hdata hReader hLayer in
private theorem state_top (A : Finset M.Atom) (hAS : A ⊆ S) :
    data.incidence.ToyGoodThirtyThree data.layers d epsilon (reader '' support)
      Finset.univ (M.toyCutStateSelection S stateMap A) ↔
    M.ToyGoodThirtyThree layers d epsilon support S A := by
  have hs : M.toyCutStateSelection S stateMap S = Finset.univ := by
    unfold toyCutStateSelection
    rw [M.toyRefinementAtoms_eq_univ (Finset.Subset.refl S), Finset.map_univ_equiv]
  simpa only [hs] using M.toyCutState_goodThirtyThree S stateMap d reader hReader
    hdata hpath hC layers hLayer epsilon support S A (Finset.Subset.refl S) hAS

include hpath hC hdata hReader hLayer in
private theorem single_branch (A : Finset M.Atom) (hAS : A ⊆ S) :
    List.Forall₂ (fun (output : ToyCutReadOutput M d) entry =>
      output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
        (output.2 '' support) Finset.univ Finset.univ ↔
      M.ToyGoodThirtyThree layers d epsilon support entry.1.remaining entry.2)
      (data.toyCutMacroExecutionReaders hdata (M.toyCutStateSelection S stateMap A)
        [] M d reader).1
      (toyRefinementEntries (⟨S, focus, anchor⟩ : UpState M) [A]) := by
  have hn := stateMap.isCMolecule (M.toyRefinementPiece_isCMolecule hC S S)
  have ht := state_top M S stateMap hpath hC hdata layers d reader hReader hLayer
    epsilon support A hAS
  have hg := (data.toyCutOutput_free_goodThirtyThree hdata hn
    (M.toyCutStateSelection S stateMap A) d epsilon (reader '' support)).trans ht
  simp only [MoleculeData.toyCutMacroExecutionReaders,
    MoleculeData.toyCutExecutionReaders, List.map_nil, List.nil_append]
  apply List.Forall₂.cons _ List.Forall₂.nil
  simpa only [Set.image_image, ← Function.comp_def] using hg

include hpath hC hdata hReader hLayer in
private theorem binary_branch (A B : Finset M.Atom) (hAS : A ⊆ S) (hBA : B ⊆ A) :
    List.Forall₂ (fun (output : ToyCutReadOutput M d) entry =>
      output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
        (output.2 '' support) Finset.univ Finset.univ ↔
      M.ToyGoodThirtyThree layers d epsilon support entry.1.remaining entry.2)
      (data.toyCutMacroExecutionReaders hdata (M.toyCutStateSelection S stateMap A)
        [M.toyCutStateSelection S stateMap B] M d reader).1
      (toyRefinementEntries (⟨S, focus, anchor⟩ : UpState M) [B, A \ B]) := by
  have hn := stateMap.isCMolecule (M.toyRefinementPiece_isCMolecule hC S S)
  have hmap : M.toyCutStateSelection S stateMap B ⊆ M.toyCutStateSelection S stateMap A := by
    intro a ha
    apply (M.mem_toyCutStateSelection S stateMap A a).mpr
    exact hBA ((M.mem_toyCutStateSelection S stateMap B a).mp ha)
  have hd : M.toyCutStateSelection S stateMap (A \ B) =
      M.toyCutStateSelection S stateMap A \ M.toyCutStateSelection S stateMap B := by
    unfold toyCutStateSelection
    rw [M.toyRefinementAtoms_sdiff, Finset.map_sdiff]
  have hc := M.toyCutStateSelection_compl S stateMap B
  have ht := state_top M S stateMap hpath hC hdata layers d reader hReader hLayer
    epsilon support B (hBA.trans hAS)
  have hAB : A \ B ⊆ S \ B := Finset.sdiff_subset_sdiff hAS (Finset.Subset.refl B)
  have ht' := M.toyCutState_goodThirtyThree S stateMap d reader hReader
    hdata hpath hC layers hLayer epsilon support (S \ B) (A \ B)
    Finset.sdiff_subset hAB
  change M.toyCutStateSelection S stateMap (S \ B) = _ at hc
  rw [hc, hd] at ht'
  have hg := (data.toyCutMacro_free_goodThirtyThree hdata hn _ _ hmap d epsilon
    (reader '' support)).trans ht
  have hg' := (data.toyCutMacro_fixed_goodThirtyThree hdata hn _ _ hmap d epsilon
    (reader '' support)).trans ht'
  simp only [MoleculeData.toyCutMacroExecutionReaders,
    MoleculeData.toyCutExecutionReaders, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append]
  refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
  · simpa only [Set.image_image, ← Function.comp_def, Function.comp_assoc] using hg
  · simpa only [Set.image_image, ← Function.comp_def, Function.comp_assoc] using hg'

include hpath hC hdata hReader hLayer in
/-- Each literal macro reader transfers original Definition 9.4 goodness
at the same ordered refinement entry, on the image of one common support. -/
theorem toyCutMainAction_goodThirtyThree (op : ToyMainAction M) (hAS : op.atoms ⊆ S)
    (hdis : op.refinement.Pairwise Disjoint) :
    List.Forall₂ (fun (output : ToyCutReadOutput M d) entry =>
      output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
        (output.2 '' support) Finset.univ Finset.univ ↔
      M.ToyGoodThirtyThree layers d epsilon support entry.1.remaining entry.2)
      (if op.atoms = ∅ then [] else
        (data.toyCutMacroExecutionReaders hdata (M.toyCutStateSelection S stateMap op.atoms)
          (op.refinement.dropLast.map (M.toyCutStateSelection S stateMap)) M d reader).1)
      (op.entries (⟨S, focus, anchor⟩ : UpState M)) := by
  cases op with
  | bookkeeping =>
      simp only [ToyMainAction.atoms, ↓reduceIte, ToyMainAction.entries,
        ToyMainAction.refinement, toyRefinementEntries]
      exact List.Forall₂.nil
  | upperSingle n =>
      simpa [ToyMainAction.atoms, ToyMainAction.refinement, ToyMainAction.entries] using
        single_branch M S stateMap hpath hC hdata layers d reader hReader hLayer epsilon support focus anchor {n} hAS
  | upperPair n m =>
      simpa [ToyMainAction.atoms, ToyMainAction.refinement, ToyMainAction.entries] using
        single_branch M S stateMap hpath hC hdata layers d reader hReader hLayer epsilon support focus anchor {n, m} hAS
  | lowerSingle n =>
      simpa [ToyMainAction.atoms, ToyMainAction.refinement, ToyMainAction.entries] using
        single_branch M S stateMap hpath hC hdata layers d reader hReader hLayer epsilon support focus anchor {n} hAS
  | upperSplitPair n m =>
      change [({m} : Finset M.Atom), {n}].Pairwise Disjoint at hdis
      have hmn : m ≠ n := by
        simpa using (List.pairwise_cons.mp hdis).1 {n} (by simp)
      have hd : ({n, m} : Finset M.Atom) \ {m} = {n} := by
        ext a
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        grind
      have hb : ({m} : Finset M.Atom) ⊆ {n, m} := by simp
      simpa [ToyMainAction.atoms, ToyMainAction.refinement, ToyMainAction.entries, hd] using
        binary_branch M S stateMap hpath hC hdata layers d reader hReader hLayer epsilon support focus anchor {n, m} {m} hAS hb
  | lowerGreedy op =>
      cases op with
      | pair r s =>
          simpa [ToyMainAction.atoms, ToyMainAction.refinement, ToyMainAction.entries,
            ToyGreedyAction.atoms, ToyGreedyAction.refinement] using
            single_branch M S stateMap hpath hC hdata layers d reader hReader hLayer epsilon support focus anchor {r, s} hAS
      | triple r s t =>
          change [({r} : Finset M.Atom), {s, t}].Pairwise Disjoint at hdis
          have hr : r ∉ ({s, t} : Finset M.Atom) := by
            simpa using (List.pairwise_cons.mp hdis).1 {s, t} (by simp)
          have hd : ({r, s, t} : Finset M.Atom) \ {r} = {s, t} := by
            ext a
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hr ⊢
            grind
          have hb : ({r} : Finset M.Atom) ⊆ {r, s, t} := by simp
          simpa [ToyMainAction.atoms, ToyMainAction.refinement, ToyMainAction.entries,
            ToyGreedyAction.atoms, ToyGreedyAction.refinement, hd] using
            binary_branch M S stateMap hpath hC hdata layers d reader hReader hLayer epsilon support focus anchor {r, s, t} {r} hAS hb

end
end Boltzmann.Molecule.RawIncidence
