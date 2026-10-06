module

public import Boltzmann.Estimates.ActualRefiningOriginalLayerBudget

/-!
# Construct actual completed refinements of a finite ORIGINAL layer list

Definition 12.8 and Proposition 12.9, complete proof Parts 1--3,
printed pages 137--139 of arXiv:2408.07818v3. Iterate the existing actual
bounded one-layer constructor over a nonrepeating list of ORIGINAL
physical layers. Every block retains its own proved terminal separation;
its literal factorization uses the existing ODeletionPrefix append.

The original auxiliary forests are transported internally. Every tail
budget is rewritten to the preceding source's ORIGINAL integer rho by
actual off-layer preservation, so the final bound is the sum on the
ORIGINAL input, not on unrelated intermediate molecules. A completed
empty block is allowed only with its own terminal separation conclusion.

No intermediate F, successful-block, target-forest, rank correspondence
or total-budget premise is added. This is an Estimates-layer consumer.
Final simultaneous thin indices, the full physical-layer total and the
single-root application remain separate; no full P12.9 closure is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

namespace ODeletionPrefix

/-- A literal ordered factorization of an EXISTING prefix into completed
refinement blocks for a fixed ORIGINAL physical-layer list. Each head
retains the actual producer's terminal positive-cluster separation. The
predicate contains no deletion-count budget or extra assumed execution.
The empty list requires zero actual surgeries. -/
def IsCompletedOriginalLayerRefinement {bounds : LayerBounds} :
    {source target : MoleculeData} → (trace : ODeletionPrefix source target) →
      (boundsEq : bounds = source.layers.bounds) → List (AtomLayer bounds) → Prop
  | _, _, trace, _, [] => trace.stepCount = 0
  | source, target, trace, boundsEq, layer :: layers =>
      ∃ middle : MoleculeData, ∃ block : ODeletionPrefix source middle,
        ∃ rest : ODeletionPrefix middle target,
          trace = ActualProfileCutTree.P818.ODeletionPrefixAppend.append block rest ∧
          block.IsExactLayerRefining (AtomLayer.cast boundsEq layer) ∧
          (∀ p q : source.ExactLayerLine (AtomLayer.cast boundsEq layer),
            0 < source.exactLayerClusterRecollisionNumber block.source_wellFormed
              (AtomLayer.cast boundsEq layer)
              (source.exactLayerClusterOfLine (AtomLayer.cast boundsEq layer) p) →
            0 < source.exactLayerClusterRecollisionNumber block.source_wellFormed
              (AtomLayer.cast boundsEq layer)
              (source.exactLayerClusterOfLine (AtomLayer.cast boundsEq layer) q) →
            middle.ExactSameLayerComponent
              (AtomLayer.cast block.bounds_eq (AtomLayer.cast boundsEq layer))
              (block.exactLayerLineEquiv (AtomLayer.cast boundsEq layer) p)
              (block.exactLayerLineEquiv (AtomLayer.cast boundsEq layer) q) →
            source.exactLayerClusterOfLine (AtomLayer.cast boundsEq layer) p =
              source.exactLayerClusterOfLine (AtomLayer.cast boundsEq layer) q) ∧
          rest.IsCompletedOriginalLayerRefinement (boundsEq.trans block.bounds_eq) layers

end ODeletionPrefix

private theorem c2645_cast_trans {first middle last : LayerBounds}
    (before : first = middle) (after : middle = last) (layer : AtomLayer first) :
    AtomLayer.cast after (AtomLayer.cast before layer) =
      AtomLayer.cast (before.trans after) layer := by
  apply Subtype.ext
  simp only [AtomLayer.val_cast]

private theorem c2645_exists {bounds : LayerBounds} (layers : List (AtomLayer bounds)) :
    ∀ (data : MoleculeData) (wf : data.WellFormed)
      (boundsEq : bounds = data.layers.bounds),
      data.IsFull → layers.Nodup →
      (∀ layer ∈ layers,
        data.ExactLayerClusterGraphIsForest wf (AtomLayer.cast boundsEq layer)) →
      ∃ target : MoleculeData, ∃ trace : ODeletionPrefix data target,
        trace.IsCompletedOriginalLayerRefinement boundsEq layers ∧ target.IsFull ∧
        (trace.stepCount : ℤ) ≤
          (layers.map fun layer => data.incidence.recollisionNumber wf.bondOrientation
            (data.layers.atomsAt (AtomLayer.cast boundsEq layer))).sum := by
  classical
  induction layers with
  | nil =>
      intro data wf boundsEq full _ _
      refine ⟨data, .done data wf, ?_, full, ?_⟩
      · rfl
      · change (0 : ℤ) ≤ 0
        exact le_rfl
  | cons layer layers ih =>
      intro data wf boundsEq full nodup forests
      let currentLayer := AtomLayer.cast boundsEq layer
      have headForest : data.ExactLayerClusterGraphIsForest wf currentLayer :=
        forests layer (List.mem_cons.mpr (Or.inl rfl))
      obtain ⟨middle, block, refines, middleFull, _middleForest, firstBound, terminal⟩ :=
        data.exists_actualExactLayerRefiningPrefix_bounded wf full currentLayer headForest
      have remainingForests : ∀ query ∈ layers,
          middle.ExactLayerClusterGraphIsForest block.target_wellFormed
            (AtomLayer.cast (boundsEq.trans block.bounds_eq) query) := by
        intro query member
        have original := forests query (List.mem_cons.mpr (Or.inr member))
        have preserved := block.exactLayerClusterGraphIsForest_target
          (AtomLayer.cast boundsEq query) original
        simpa only [c2645_cast_trans] using preserved
      obtain ⟨target, rest, restCompleted, targetFull, restBound⟩ :=
        ih middle block.target_wellFormed (boundsEq.trans block.bounds_eq)
          middleFull (List.nodup_cons.mp nodup).2 remainingForests
      have tailRanks : ∀ query ∈ layers,
          middle.incidence.recollisionNumber block.target_wellFormed.bondOrientation
              (middle.layers.atomsAt
                (AtomLayer.cast (boundsEq.trans block.bounds_eq) query)) =
            data.incidence.recollisionNumber wf.bondOrientation
              (data.layers.atomsAt (AtomLayer.cast boundsEq query)) := by
        intro query member
        have distinct : currentLayer ≠ AtomLayer.cast boundsEq query := by
          intro equal
          have same : layer = query := by
            apply Subtype.ext
            simpa only [currentLayer, AtomLayer.val_cast] using congrArg Subtype.val equal
          exact (List.nodup_cons.mp nodup).1 (same.symm ▸ member)
        have preserved := block.original_layer_recollisionNumber_eq_of_refining_ne
          currentLayer (AtomLayer.cast boundsEq query) refines distinct
        simpa only [c2645_cast_trans] using preserved
      have sumSame :
          (layers.map fun query =>
            middle.incidence.recollisionNumber block.target_wellFormed.bondOrientation
              (middle.layers.atomsAt
                (AtomLayer.cast (boundsEq.trans block.bounds_eq) query))).sum =
          (layers.map fun query => data.incidence.recollisionNumber wf.bondOrientation
            (data.layers.atomsAt (AtomLayer.cast boundsEq query))).sum := by
        apply congrArg List.sum
        apply List.map_congr_left
        exact tailRanks
      rw [sumSame] at restBound
      let trace := ActualProfileCutTree.P818.ODeletionPrefixAppend.append block rest
      refine ⟨target, trace, ?_, targetFull, ?_⟩
      · exact ⟨middle, block, rest, rfl, refines, terminal, restCompleted⟩
      · change ((ActualProfileCutTree.P818.ODeletionPrefixAppend.append block rest).stepCount : ℤ) ≤ _
        rw [ODeletionPrefix.stepCount_append, Nat.cast_add]
        have combined := add_le_add firstBound restBound
        simpa only [List.map_cons, List.sum_cons, currentLayer] using combined

namespace MoleculeData

/-- Construct genuine completed refinement blocks for any nonrepeating
finite list of ORIGINAL physical layers. Only the ORIGINAL fullness and
the requested ORIGINAL auxiliary forests are supplied. The SAME actual
concatenated prefix has the ORIGINAL integer sum-rho deletion budget.
Every block's terminal separation and the exact factorization are retained,
including genuinely already-terminal layers and the empty requested list. -/
theorem exists_actualFiniteLayerRefinement_bounded
    (data : MoleculeData) (wf : data.WellFormed) (full : data.IsFull)
    (layers : List (AtomLayer data.layers.bounds)) (nodup : layers.Nodup)
    (forests : ∀ layer ∈ layers, data.ExactLayerClusterGraphIsForest wf layer) :
    ∃ target : MoleculeData, ∃ trace : ODeletionPrefix data target,
      trace.IsCompletedOriginalLayerRefinement rfl layers ∧ target.IsFull ∧
      (trace.stepCount : ℤ) ≤
        (layers.map fun layer => data.incidence.recollisionNumber wf.bondOrientation
          (data.layers.atomsAt layer)).sum := by
  exact c2645_exists layers data wf rfl full nodup forests

end MoleculeData

end
end Boltzmann.Molecule
