module

public import Boltzmann.Molecule.Cutting.ToyCutStateShapes
public import Boltzmann.Molecule.Cutting.ToyCutMacroShapes
public import Boltzmann.Molecule.Cutting.ToyMainCount

/-!
# Per-action shapes on the actual macro-first output list

The same current-state map selects the outer macro and its ordered inner
cuts. Each whole actual output is compared with its corresponding original
refinement entry. The last binary output is the actual inner fixed
remainder. This proves pointwise predicate equivalence, not a total count
argument or a new algorithm.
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
  (focus anchor : Finset M.Atom)

include hpath hC in
private theorem state_top (A : Finset M.Atom) (hAS : A ⊆ S) :
    (data.incidence.PieceIsElementary Finset.univ (M.toyCutStateSelection S stateMap A) ↔
      M.PieceIsElementary S A) ∧
    (data.incidence.PieceIsFour Finset.univ (M.toyCutStateSelection S stateMap A) ↔
      M.PieceIsFour S A) ∧
    (data.incidence.PieceIsThirtyThree Finset.univ (M.toyCutStateSelection S stateMap A) ↔
      M.PieceIsThirtyThree S A) := by
  have hs : M.toyCutStateSelection S stateMap S = Finset.univ := by
    unfold toyCutStateSelection
    rw [M.toyRefinementAtoms_eq_univ (Finset.Subset.refl S), Finset.map_univ_equiv]
  have he := M.toyCutState_elementary S stateMap hpath hC S A (Finset.Subset.refl S) hAS
  have hf := M.toyCutState_four S stateMap hpath hC S A (Finset.Subset.refl S) hAS
  have ht := M.toyCutState_thirtyThree S stateMap hpath hC S A (Finset.Subset.refl S) hAS
  rw [hs] at he hf ht
  exact ⟨he, hf, ht⟩

include hpath hC hdata in
private theorem single_branch (A : Finset M.Atom) (hAS : A ⊆ S) :
    List.Forall₂ (fun output entry =>
      (output.incidence.PieceIsElementary Finset.univ Finset.univ ↔
        M.PieceIsElementary entry.1.remaining entry.2) ∧
      (output.incidence.PieceIsFour Finset.univ Finset.univ ↔
        M.PieceIsFour entry.1.remaining entry.2) ∧
      (output.incidence.PieceIsThirtyThree Finset.univ Finset.univ ↔
        M.PieceIsThirtyThree entry.1.remaining entry.2))
      (data.toyCutMacroExecution hdata (M.toyCutStateSelection S stateMap A) []).1
      (toyRefinementEntries (⟨S, focus, anchor⟩ : UpState M) [A]) := by
  have hn := stateMap.isCMolecule (M.toyRefinementPiece_isCMolecule hC S S)
  obtain ⟨he, hf, ht⟩ := state_top M S stateMap hpath hC A hAS
  rw [data.toyCutMacroExecution_nil]
  exact List.Forall₂.cons
    ⟨(data.toyCutOutput_free_elementary hdata hn _).trans he,
      (data.toyCutOutput_free_four hdata hn _).trans hf,
      (data.toyCutOutput_free_thirtyThree hdata hn _).trans ht⟩ List.Forall₂.nil

include hpath hC hdata in
private theorem binary_branch (A B : Finset M.Atom) (hAS : A ⊆ S) (hBA : B ⊆ A) :
    List.Forall₂ (fun output entry =>
      (output.incidence.PieceIsElementary Finset.univ Finset.univ ↔
        M.PieceIsElementary entry.1.remaining entry.2) ∧
      (output.incidence.PieceIsFour Finset.univ Finset.univ ↔
        M.PieceIsFour entry.1.remaining entry.2) ∧
      (output.incidence.PieceIsThirtyThree Finset.univ Finset.univ ↔
        M.PieceIsThirtyThree entry.1.remaining entry.2))
      (data.toyCutMacroExecution hdata (M.toyCutStateSelection S stateMap A)
        [M.toyCutStateSelection S stateMap B]).1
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
  obtain ⟨he, hf, ht⟩ := state_top M S stateMap hpath hC B (hBA.trans hAS)
  have hAB : A \ B ⊆ S \ B := Finset.sdiff_subset_sdiff hAS (Finset.Subset.refl B)
  have he' := M.toyCutState_elementary S stateMap hpath hC (S \ B) (A \ B)
    Finset.sdiff_subset hAB
  have hf' := M.toyCutState_four S stateMap hpath hC (S \ B) (A \ B)
    Finset.sdiff_subset hAB
  have ht' := M.toyCutState_thirtyThree S stateMap hpath hC (S \ B) (A \ B)
    Finset.sdiff_subset hAB
  change M.toyCutStateSelection S stateMap (S \ B) = _ at hc
  rw [hc, hd] at he' hf' ht'
  rw [data.toyCutMacroExecution_singleton]
  exact List.Forall₂.cons
    ⟨(data.toyCutMacro_free_elementary hdata hn _ _ hmap).trans he,
      (data.toyCutMacro_free_four hdata hn _ _ hmap).trans hf,
      (data.toyCutMacro_free_thirtyThree hdata hn _ _ hmap).trans ht⟩
    (List.Forall₂.cons
      ⟨(data.toyCutMacro_fixed_elementary hdata hn _ _ hmap).trans he',
        (data.toyCutMacro_fixed_four hdata hn _ _ hmap).trans hf',
        (data.toyCutMacro_fixed_thirtyThree hdata hn _ _ hmap).trans ht'⟩ List.Forall₂.nil)

include hpath hC hdata in
/-- Every actual branch output has exactly the three original shapes of
its corresponding entry, in the original action's macro-first order. -/
theorem toyCutMainAction_shapes (op : ToyMainAction M) (hAS : op.atoms ⊆ S)
    (hdis : op.refinement.Pairwise Disjoint) :
    List.Forall₂ (fun output entry =>
      (output.incidence.PieceIsElementary Finset.univ Finset.univ ↔
        M.PieceIsElementary entry.1.remaining entry.2) ∧
      (output.incidence.PieceIsFour Finset.univ Finset.univ ↔
        M.PieceIsFour entry.1.remaining entry.2) ∧
      (output.incidence.PieceIsThirtyThree Finset.univ Finset.univ ↔
        M.PieceIsThirtyThree entry.1.remaining entry.2))
      (if op.atoms = ∅ then [] else
        (data.toyCutMacroExecution hdata (M.toyCutStateSelection S stateMap op.atoms)
          (op.refinement.dropLast.map (M.toyCutStateSelection S stateMap))).1)
      (op.entries (⟨S, focus, anchor⟩ : UpState M)) := by
  cases op with
  | bookkeeping =>
      simp only [ToyMainAction.atoms, ↓reduceIte, ToyMainAction.entries,
        ToyMainAction.refinement, toyRefinementEntries]
      exact List.Forall₂.nil
  | upperSingle n =>
      simpa [ToyMainAction.atoms, ToyMainAction.refinement, ToyMainAction.entries] using
        single_branch M S stateMap hpath hC hdata focus anchor {n} hAS
  | upperPair n m =>
      simpa [ToyMainAction.atoms, ToyMainAction.refinement, ToyMainAction.entries] using
        single_branch M S stateMap hpath hC hdata focus anchor {n, m} hAS
  | lowerSingle n =>
      simpa [ToyMainAction.atoms, ToyMainAction.refinement, ToyMainAction.entries] using
        single_branch M S stateMap hpath hC hdata focus anchor {n} hAS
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
        binary_branch M S stateMap hpath hC hdata focus anchor {n, m} {m} hAS hb
  | lowerGreedy op =>
      cases op with
      | pair r s =>
          simpa [ToyMainAction.atoms, ToyMainAction.refinement, ToyMainAction.entries,
            ToyGreedyAction.atoms, ToyGreedyAction.refinement] using
            single_branch M S stateMap hpath hC hdata focus anchor {r, s} hAS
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
            binary_branch M S stateMap hpath hC hdata focus anchor {r, s, t} {r} hAS hb

end

end Boltzmann.Molecule.RawIncidence
