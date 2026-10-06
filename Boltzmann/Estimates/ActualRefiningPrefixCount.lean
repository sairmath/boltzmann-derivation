module

public import Boltzmann.Molecule.ActualPrefixClusterRank
public import Boltzmann.Estimates.ActualLayerCyclicClusterCount
public import Boltzmann.Molecule.ActualMarkedComponentIncrease

/-!
# The original recollision budget for the actual refining prefix

Proposition 12.9, proof Part 2, first conclusion: each actual refining
deletion strictly increases the number of complete layer components
occupied by positive-rank exact clusters. Induct on the SAME finite
ODeletionPrefix, retaining its initial occupied count. The terminal
occupied count is at most the terminal positive-cluster inventory, which
is the original inventory by the actual cluster equivalence and its
pointwise rank theorem. The original layer rank-sum bound closes the
deletion budget. No target budget or supplied successful run is used.

The existing constructed prefix is consumed at the final endpoint, with
its original-rank terminal separation, fullness and forest unchanged.
This proves the deletion-count step, not the remaining thin-layer,
unaffected-component, component-rank or multi-layer assertions of P12.9.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section
attribute [local instance] Classical.propDecidable

namespace ODeletionPrefix

/-- Count the literal surgeries in the existing finite actual prefix;
the identity prefix has zero steps. No second trace is introduced. -/
def stepCount : {source target : MoleculeData} → ODeletionPrefix source target → ℕ
  | _, _, .done _ _ => 0
  | _, _, .step _ rest => rest.stepCount + 1

private theorem c2612_step_layer {source middle target : MoleculeData}
    (first : ODeletion source middle) (rest : ODeletionPrefix middle target)
    (layer : AtomLayer source.layers.bounds) :
    AtomLayer.cast rest.bounds_eq (AtomLayer.cast first.bounds_eq layer) =
      AtomLayer.cast (ODeletionPrefix.step first rest).bounds_eq layer := by
  apply Subtype.ext
  simp only [AtomLayer.val_cast]

/-- Additive progress along the SAME actual refining prefix: every
deletion accounts for at least one new positive-cluster-occupied complete
component, including when the original carrier or prefix is empty. -/
theorem stepCount_add_positiveComponentNumber_le
    {source target : MoleculeData} (trace : ODeletionPrefix source target) :
    ∀ (layer : AtomLayer source.layers.bounds)
      (_refines : trace.IsExactLayerRefining layer),
      trace.stepCount + source.exactLayerPositiveComponentNumber
          trace.source_wellFormed layer ≤
        target.exactLayerPositiveComponentNumber trace.target_wellFormed
          (AtomLayer.cast trace.bounds_eq layer) := by
  induction trace with
  | done _ _ =>
      intro layer _
      simp only [stepCount, Nat.zero_add, AtomLayer.cast_rfl]
      exact Nat.le_refl _
  | @step source middle target first rest ih =>
      intro layer refines
      obtain ⟨p, q, pPositive, qPositive, _, connected, separated⟩ := refines.2.1
      have progress := first.exactLayerPositiveComponentNumber_lt_of_separating
        layer refines.1 p q pPositive qPositive connected separated
      have remainder := ih (AtomLayer.cast first.bounds_eq layer) refines.2.2
      rw [c2612_step_layer first rest layer] at remainder
      change rest.stepCount + 1 +
        source.exactLayerPositiveComponentNumber first.sourceWellFormed layer ≤
        target.exactLayerPositiveComponentNumber rest.target_wellFormed
          (AtomLayer.cast (ODeletionPrefix.step first rest).bounds_eq layer)
      omega

private theorem c2612_occupied_le_inventory
    (data : MoleculeData) (wf : data.WellFormed) (layer : AtomLayer data.layers.bounds) :
    data.exactLayerPositiveComponentNumber wf layer ≤
      ((Finset.univ : Finset (data.ExactLayerCluster layer)).filter fun cluster =>
        0 < data.exactLayerClusterRecollisionNumber wf layer cluster).card := by
  unfold MoleculeData.exactLayerPositiveComponentNumber
  exact Finset.card_image_le

private theorem c2612_positive_inventory_eq
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    (layer : AtomLayer source.layers.bounds) (refines : trace.IsExactLayerRefining layer) :
    ((Finset.univ : Finset
      (target.ExactLayerCluster (AtomLayer.cast trace.bounds_eq layer))).filter fun cluster =>
        0 < target.exactLayerClusterRecollisionNumber trace.target_wellFormed
          (AtomLayer.cast trace.bounds_eq layer) cluster).card =
      ((Finset.univ : Finset (source.ExactLayerCluster layer)).filter fun cluster =>
        0 < source.exactLayerClusterRecollisionNumber trace.source_wellFormed layer cluster).card := by
  let actual :
      {cluster : source.ExactLayerCluster layer //
        0 < source.exactLayerClusterRecollisionNumber trace.source_wellFormed layer cluster} ≃
      {cluster : target.ExactLayerCluster (AtomLayer.cast trace.bounds_eq layer) //
        0 < target.exactLayerClusterRecollisionNumber trace.target_wellFormed
          (AtomLayer.cast trace.bounds_eq layer) cluster} :=
    Equiv.subtypeEquiv (trace.exactLayerClusterEquiv layer) fun cluster => by
      rw [trace.exactLayerClusterRecollisionNumber_map layer refines cluster]
  simpa only [Fintype.card_subtype] using (Fintype.card_congr actual).symm

/-- Any literal layer-refining prefix has at most the SAME ORIGINAL
physical layer's recollision number of deletions. Target inventory,
individual rank preservation and the original rank-sum bound are proved
inputs, not new hypotheses; no full or forest premise is needed here. -/
theorem stepCount_le_original_layer_recollision
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    (layer : AtomLayer source.layers.bounds) (refines : trace.IsExactLayerRefining layer) :
    (trace.stepCount : ℤ) ≤ source.incidence.recollisionNumber
      trace.source_wellFormed.bondOrientation (source.layers.atomsAt layer) := by
  have inventory : trace.stepCount ≤
      ((Finset.univ : Finset (source.ExactLayerCluster layer)).filter fun cluster =>
        0 < source.exactLayerClusterRecollisionNumber trace.source_wellFormed layer cluster).card := by
    calc
      trace.stepCount ≤ trace.stepCount +
          source.exactLayerPositiveComponentNumber trace.source_wellFormed layer :=
        Nat.le_add_right _ _
      _ ≤ target.exactLayerPositiveComponentNumber trace.target_wellFormed
          (AtomLayer.cast trace.bounds_eq layer) :=
        trace.stepCount_add_positiveComponentNumber_le layer refines
      _ ≤ _ := c2612_occupied_le_inventory target trace.target_wellFormed _
      _ = _ := c2612_positive_inventory_eq trace layer refines
  have integralInventory : (trace.stepCount : ℤ) ≤
      (((Finset.univ : Finset (source.ExactLayerCluster layer)).filter fun cluster =>
        0 < source.exactLayerClusterRecollisionNumber trace.source_wellFormed layer cluster).card : ℤ) := by
    exact_mod_cast inventory
  exact integralInventory.trans
    (ActualLayerRecollisionBudget.card_positive_exact_clusters_le_original_layer_recollision
      source trace.source_wellFormed layer)

end ODeletionPrefix

namespace MoleculeData

/-- Construct the actual refining prefix with the ORIGINAL recollision
budget and original-rank terminal uniqueness together. The target, trace,
fullness and forest are produced internally from the actual source; no
successful run, terminal law, rank law or deletion budget is supplied. -/
theorem exists_actualExactLayerRefiningPrefix_bounded
    (data : MoleculeData) (wf : data.WellFormed) (full : data.IsFull)
    (layer : AtomLayer data.layers.bounds)
    (forest : data.ExactLayerClusterGraphIsForest wf layer) :
    ∃ target : MoleculeData, ∃ trace : ODeletionPrefix data target,
      trace.IsExactLayerRefining layer ∧ target.IsFull ∧
      target.ExactLayerClusterGraphIsForest trace.target_wellFormed
        (AtomLayer.cast trace.bounds_eq layer) ∧
      (trace.stepCount : ℤ) ≤ data.incidence.recollisionNumber
        wf.bondOrientation (data.layers.atomsAt layer) ∧
      ∀ p q : data.ExactLayerLine layer,
        0 < data.exactLayerClusterRecollisionNumber wf layer
          (data.exactLayerClusterOfLine layer p) →
        0 < data.exactLayerClusterRecollisionNumber wf layer
          (data.exactLayerClusterOfLine layer q) →
        target.ExactSameLayerComponent (AtomLayer.cast trace.bounds_eq layer)
          (trace.exactLayerLineEquiv layer p)
          (trace.exactLayerLineEquiv layer q) →
        data.exactLayerClusterOfLine layer p =
          data.exactLayerClusterOfLine layer q := by
  obtain ⟨target, trace, refines, targetFull, targetForest, terminal⟩ :=
    data.exists_actualExactLayerRefiningPrefix_originalRanks wf full layer forest
  exact ⟨target, trace, refines, targetFull, targetForest,
    trace.stepCount_le_original_layer_recollision layer refines, terminal⟩

end MoleculeData

end

end Boltzmann.Molecule
