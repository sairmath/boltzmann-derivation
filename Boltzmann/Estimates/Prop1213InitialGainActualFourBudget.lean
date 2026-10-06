module

public import Boltzmann.Estimates.Prop1213ActualHalfNoneFourBudget
public import Boltzmann.Estimates.Prop1217InitialGainActualNearFarTally

/-!
# The unchanged actual Four budget for corrected initial source data

The actual root and ascent inventory use only the original Clause B and
Clause C. Reuse their literal counting arguments on the same source,
O-prefix and thin fibers with corrected ExactF, without asserting the old
link-only Clause D. Only the actual Four-budget consumer is public.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private def initialGain_layerEquiv {source target : MoleculeData} (trace : ODeletionPrefix source target) :
    AtomLayer source.layers.bounds ≃ AtomLayer target.layers.bounds where
  toFun := AtomLayer.cast trace.bounds_eq
  invFun := AtomLayer.cast trace.bounds_eq.symm
  left_inv := by intro layer; apply Subtype.ext; simp only [AtomLayer.val_cast]
  right_inv := by intro layer; apply Subtype.ext; simp only [AtomLayer.val_cast]

private theorem initialGain_q1213_actual_selected_steps_le_total_recollisions
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule) (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFRepresentative parameters)
    (trace : ODeletionPrefix M.data N.data) (chosen : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer)) :
    trace.stepCount ≤ layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation := by
  classical
  rw [q1213_actual_prefix_total_recollisions_eq M N trace
    (fun layer => member.2.2.2.2.2.1.1 layer)]
  have selected : (∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer)) ≤
      ∑ layer : AtomLayer M.data.layers.bounds,
        M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ chosen)
      (fun layer _ _ => M.data.incidence.recollisionNumber_nonneg M.wellFormed.bondOrientation _)
  have total : (∑ layer : AtomLayer M.data.layers.bounds,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer)) =
      (layerSelectionTotalRecollisions M.data.layers M.wellFormed.bondOrientation : ℤ) := by
    unfold layerSelectionTotalRecollisions layerSelectionLayerRecollisions
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro layer _
    exact M.data.incidence.recollisionNumber_eq_natCast_toNat M.wellFormed.bondOrientation _
  exact_mod_cast budget.trans (selected.trans_eq total)

private theorem initialGain_q1213_actual_prefix_rooted_count_ge_original
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule) (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFRepresentative parameters)
    (trace : ODeletionPrefix M.data N.data) (layer : AtomLayer M.data.layers.bounds) :
    Nat.card (M.data.ExactLayerComponent layer) ≤
      (q1213RootedPhysicalComponents N.data (AtomLayer.cast trace.bounds_eq layer)).card := by
  classical
  let target := AtomLayer.cast trace.bounds_eq layer
  let collapse : {component // component ∈ q1213RootedPhysicalComponents N.data target} →
      M.data.ExactLayerComponent layer := fun component => q1213ActualComponentCollapse trace layer component.val
  have roots := (layerCut_componentsContainRoot_iff M layer).mpr
    (layerCut_componentsContainRoot_of_clauseB M layer (member.2.2.2.2.1 layer))
  have onto : Function.Surjective collapse := by
    intro component
    obtain ⟨line, crossing, owner⟩ := roots component
    let mapped := trace.exactLayerLineEquiv layer line
    have targetCrossing : N.data.layers.LineCrossesAt mapped.val target := by
      rw [ODeletionPrefix.exactLayerLineEquiv_val]
      exact (q1213_actual_prefix_line_crosses trace layer line.val).mpr crossing
    let current := N.data.exactLayerComponentOfLine target mapped
    have rooted : current ∈ q1213RootedPhysicalComponents N.data target :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, mapped, targetCrossing, rfl⟩
    refine ⟨⟨current, rooted⟩, ?_⟩
    exact (q1213_actual_component_collapse_owner trace layer line).trans owner
  have bound := Nat.card_le_card_of_surjective collapse onto
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using bound

private theorem initialGain_q1213_actual_prefix_unrooted_count_add_original_le
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule) (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFRepresentative parameters)
    (trace : ODeletionPrefix M.data N.data) (layer : AtomLayer M.data.layers.bounds) :
    (q1213UnrootedPhysicalComponents N.data (AtomLayer.cast trace.bounds_eq layer)).card +
        Nat.card (M.data.ExactLayerComponent layer) ≤
      Nat.card (N.data.ExactLayerComponent (AtomLayer.cast trace.bounds_eq layer)) := by
  classical
  have rooted := initialGain_q1213_actual_prefix_rooted_count_ge_original M N gain member trace layer
  have inside := Finset.card_le_card (Finset.subset_univ
    (q1213RootedPhysicalComponents N.data (AtomLayer.cast trace.bounds_eq layer)))
  simp only [q1213UnrootedPhysicalComponents, Finset.card_sdiff, Finset.inter_univ,
    Finset.card_univ, Nat.card_eq_fintype_card] at rooted inside ⊢
  omega

private theorem initialGain_q1213_actual_prefix_total_unrooted_le_steps
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule) (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFRepresentative parameters)
    (trace : ODeletionPrefix M.data N.data) :
    (∑ layer : AtomLayer N.data.layers.bounds,
      (q1213UnrootedPhysicalComponents N.data layer).card) ≤ trace.stepCount := by
  classical
  have summed := Finset.sum_le_sum (s := (Finset.univ : Finset (AtomLayer M.data.layers.bounds)))
    (fun layer _ => initialGain_q1213_actual_prefix_unrooted_count_add_original_le M N gain member trace layer)
  have bad : (∑ layer : AtomLayer M.data.layers.bounds,
      (q1213UnrootedPhysicalComponents N.data (AtomLayer.cast trace.bounds_eq layer)).card) =
      ∑ layer : AtomLayer N.data.layers.bounds, (q1213UnrootedPhysicalComponents N.data layer).card :=
    Fintype.sum_equiv (initialGain_layerEquiv trace) _ _ (fun _ => rfl)
  have all : (∑ layer : AtomLayer M.data.layers.bounds,
      Nat.card (N.data.ExactLayerComponent (AtomLayer.cast trace.bounds_eq layer))) =
      ∑ layer : AtomLayer N.data.layers.bounds, Nat.card (N.data.ExactLayerComponent layer) :=
    Fintype.sum_equiv (initialGain_layerEquiv trace) _ _ (fun _ => rfl)
  rw [Finset.sum_add_distrib, bad, all] at summed
  have growth := q1213_actual_prefix_total_complete_component_count M N trace
    (fun layer => member.2.2.2.2.2.1.1 layer)
  omega

private theorem initialGain_q1213_actual_prefix_original_reduction
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule) (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFRepresentative parameters)
    (trace : ODeletionPrefix M.data N.data) (K : LayerSelectionConstants)
    (reduction : q1213OriginalReduction M K) : q1213OriginalReduction N K := by
  have forests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer :=
    fun layer => member.2.2.2.2.2.1.1 layer
  constructor
  · rw [q1213_actual_prefix_root_count trace, q1213_actual_prefix_original_rho M N trace forests]
    exact reduction.root_card_le
  · rw [q1213_actual_prefix_total_recollisions_eq M N trace forests,
      q1213_actual_prefix_original_rho M N trace forests]
    exact reduction.recollisions_le

private theorem gainBudget_q1213_original_complete_component_count
    {parameters : MoleculeData.Definition320Parameters} (M : LabeledMolecule) (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFRepresentative parameters) (layer : AtomLayer M.data.layers.bounds) :
    Nat.card (M.data.ExactLayerComponent layer) ≤ (M.data.layers.linesCrossingAt layer).card := by
  classical
  have roots := (layerCut_componentsContainRoot_iff M layer).mpr
    (layerCut_componentsContainRoot_of_clauseB M layer (member.2.2.2.2.1 layer))
  let owner : {line // line ∈ M.data.layers.linesCrossingAt layer} → M.data.ExactLayerComponent layer :=
    fun line => M.data.exactLayerComponentOfLine layer
      ⟨line.1, M.data.layers.linesCrossingAt_subset_linesOccurringAt layer line.2⟩
  have onto : Function.Surjective owner := by
    intro component
    obtain ⟨line, crossing, same⟩ := roots component
    exact ⟨⟨line.1, (M.data.layers.mem_linesCrossingAt layer line.1).mpr crossing⟩, same⟩
  have bound := Nat.card_le_card_of_surjective owner onto
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using bound

private theorem gainBudget_q1213_actual_prefix_physical_components_le_crossings_add_steps
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule) (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFRepresentative parameters)
    (trace : ODeletionPrefix M.data N.data) (layer : AtomLayer M.data.layers.bounds) :
    N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)) ≤
      RawIncidence.layerSelectionCrossingCount N.data.layers (AtomLayer.cast trace.bounds_eq layer) + trace.stepCount := by
  have atoms := q1213_physical_atom_components_le_complete N (AtomLayer.cast trace.bounds_eq layer)
  have growth := q1213_actual_prefix_complete_component_growth M N trace layer
    (member.2.2.2.2.2.1.1 layer)
  have original := gainBudget_q1213_original_complete_component_count M gain member layer
  rw [q1213_actual_prefix_crossing_count trace layer]
  change _ ≤ (M.data.layers.linesCrossingAt layer).card + trace.stepCount
  omega

private theorem gainBudget_sum_range_positive (c : ℕ → ℕ) (C R : ℕ) (zero : c 0 ≤ C)
    (positive : ∀ k, 1 ≤ k → c k ≤ R) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), c k) ≤ C + n * R := by
  induction n with
  | zero => simpa only [Nat.zero_add, Finset.sum_range_one, Nat.zero_mul, Nat.add_zero] using zero
  | succ n ih =>
      rw [Finset.sum_range_succ]
      have bound := positive (n + 1) (by omega)
      simp only [Nat.succ_mul]
      omega

private theorem gainBudget_q1213_actual_selected_thin_range_count
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule) (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFRepresentative parameters)
    (trace : ODeletionPrefix M.data N.data) (chosen : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (zero : ∀ layer : AtomLayer M.data.layers.bounds,
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
        N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)))
    (layer : AtomLayer N.data.layers.bounds) (n : ℕ) (cap : n ≤ parameters.recollisionCap + 2) :
    N.data.incidence.bondComponentNumber (b1213ThinRange R layer n) ≤
      layerSelectionCrossingCount N.data.layers layer +
        (parameters.recollisionCap + 2) * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation := by
  classical
  cases n with
  | zero =>
      simp only [b1213ThinRange, Finset.range_zero, Finset.biUnion_empty,
        N.data.incidence.b1213BondComponentNumber_empty, Nat.zero_le]
  | succ n =>
      let original := AtomLayer.cast trace.bounds_eq.symm layer
      have same : AtomLayer.cast trace.bounds_eq original = layer := by
        apply Subtype.ext
        simp only [original, AtomLayer.val_cast]
      have fiber := zero original
      have physical := gainBudget_q1213_actual_prefix_physical_components_le_crossings_add_steps M N gain member trace original
      rw [same] at fiber physical
      have unionCount := N.data.incidence.b1213BondComponentNumber_biUnion_le (Finset.range (n + 1))
        (fun k => R.atomsAtThin ⟨layer, k⟩)
      have sumBound := gainBudget_sum_range_positive (fun k => N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩))
        (N.data.incidence.bondComponentNumber (N.data.layers.atomsAt layer))
        (layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
        fiber (positive layer) n
      have steps := initialGain_q1213_actual_selected_steps_le_total_recollisions M N gain member trace chosen budget
      have localBudget := b1213LayerRecollisions_le_total N.wellFormed.bondOrientation layer
      have product := Nat.mul_le_mul_left n localBudget
      have totalScale := Nat.mul_le_mul_right
        (layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation) cap
      change N.data.incidence.bondComponentNumber
        ((Finset.range (n + 1)).biUnion fun k => R.atomsAtThin ⟨layer, k⟩) ≤ _
      rw [Nat.succ_mul n] at totalScale
      omega

private theorem gainBudget_q1213_actual_total_line_zero_defects_le_steps
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule) (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFRepresentative parameters)
    (trace : ODeletionPrefix M.data N.data) (R : N.data.layers.Refinement)
    (empty : R.deleted = ∅) (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (closed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer) :
    (∑ layer : AtomLayer N.data.layers.bounds,
      ((N.data.incidence.tr129ClauseSevenExceptions R parameters.recollisionCap layer).card +
        q1213ZeroRootDefect N.data R layer)) ≤ trace.stepCount := by
  apply le_trans (Finset.sum_le_sum fun layer _ => ?_)
    (initialGain_q1213_actual_prefix_total_unrooted_le_steps M N gain member trace)
  exact q1213_actual_line_and_subset_defects_le_unrooted N.data N.wellFormed R parameters.recollisionCap
    empty cap layer _ (N.data.incidence.tr129atomsAtThinZero_subset_atomsAt R layer) (closed layer)

private theorem gainBudget_q1213_actual_selected_weighted_root_defects_le
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule) (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFRepresentative parameters)
    (trace : ODeletionPrefix M.data N.data) (chosen : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (closed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer) :
    (∑ layer : AtomLayer N.data.layers.bounds,
      ((N.data.incidence.tr129ClauseSevenExceptions R parameters.recollisionCap layer).card +
        2 * q1213ZeroRootDefect N.data R layer)) ≤
      2 * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation := by
  have sumBound := gainBudget_q1213_actual_total_line_zero_defects_le_steps M N gain member trace R empty cap closed
  have steps := initialGain_q1213_actual_selected_steps_le_total_recollisions M N gain member trace chosen budget
  calc
    _ ≤ ∑ layer : AtomLayer N.data.layers.bounds,
        2 * ((N.data.incidence.tr129ClauseSevenExceptions R parameters.recollisionCap layer).card +
          q1213ZeroRootDefect N.data R layer) :=
      Finset.sum_le_sum fun _ _ => by omega
    _ = 2 * ∑ layer : AtomLayer N.data.layers.bounds,
        ((N.data.incidence.tr129ClauseSevenExceptions R parameters.recollisionCap layer).card +
          q1213ZeroRootDefect N.data R layer) := (Finset.mul_sum ..).symm
    _ ≤ _ := Nat.mul_le_mul_left 2 (sumBound.trans steps)

private theorem gainBudget_q1213_actual_selected_ascent_inventory_bound
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule) (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFRepresentative parameters)
    (trace : ODeletionPrefix M.data N.data) (chosen : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (closed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (first : AtomLayer N.data.layers.bounds → ℕ) (firstPositive : ∀ layer, 1 ≤ first layer) :
    (∑ layer : AtomLayer N.data.layers.bounds,
      ((N.data.incidence.tr129ClauseSevenExceptions R parameters.recollisionCap layer).card +
        2 * (N.data.incidence.bondComponentNumber
          ((Finset.Icc (first layer) (parameters.recollisionCap + 1)).biUnion
            fun k => R.atomsAtThin ⟨layer, k⟩) + q1213ZeroRootDefect N.data R layer))) ≤
      (2 * parameters.recollisionCap + 4) *
        layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation := by
  have defects := gainBudget_q1213_actual_selected_weighted_root_defects_le M N gain member trace chosen budget R empty cap closed
  have pos : (∑ layer : AtomLayer N.data.layers.bounds,
      N.data.incidence.bondComponentNumber
        ((Finset.Icc (first layer) (parameters.recollisionCap + 1)).biUnion
          fun k => R.atomsAtThin ⟨layer, k⟩)) ≤
      (parameters.recollisionCap + 1) *
        layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation := by
    unfold layerSelectionTotalRecollisions
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun layer _ => N.data.incidence.ascPosThinNumber_le N.wellFormed.bondOrientation
      R parameters.recollisionCap layer (first layer) (firstPositive layer) (fun k hk _ => positive layer k hk)
  have split : (∑ layer : AtomLayer N.data.layers.bounds,
      ((N.data.incidence.tr129ClauseSevenExceptions R parameters.recollisionCap layer).card +
        2 * (N.data.incidence.bondComponentNumber
          ((Finset.Icc (first layer) (parameters.recollisionCap + 1)).biUnion
            fun k => R.atomsAtThin ⟨layer, k⟩) + q1213ZeroRootDefect N.data R layer))) =
      (∑ layer : AtomLayer N.data.layers.bounds,
        ((N.data.incidence.tr129ClauseSevenExceptions R parameters.recollisionCap layer).card +
          2 * q1213ZeroRootDefect N.data R layer)) +
      2 * (∑ layer : AtomLayer N.data.layers.bounds,
        N.data.incidence.bondComponentNumber
          ((Finset.Icc (first layer) (parameters.recollisionCap + 1)).biUnion
            fun k => R.atomsAtThin ⟨layer, k⟩)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by omega
  rw [split]
  have factor : (2 * parameters.recollisionCap + 4) *
      layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation =
      2 * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation +
        2 * ((parameters.recollisionCap + 1) *
          layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation) := by ring
  rw [factor]
  exact Nat.add_le_add defects (Nat.mul_le_mul_left 2 pos)

private theorem gainBudget_sum_layers_le (data : MoleculeData) (lo hi : AtomLayer data.layers.bounds)
    (f : AtomLayer data.layers.bounds → ℕ) :
    (∑ k ∈ Finset.Icc lo.val hi.val, f (ascLayerOf data.layers lo k)) ≤ ∑ layer, f layer := by
  classical
  have injective : ∀ first ∈ Finset.Icc lo.val hi.val, ∀ second ∈ Finset.Icc lo.val hi.val,
      ascLayerOf data.layers lo first = ascLayerOf data.layers lo second → first = second := by
    intro first firstIn second secondIn equal
    have firstBounds := Finset.mem_Icc.mp firstIn
    have secondBounds := Finset.mem_Icc.mp secondIn
    have firstValue := ascLayerOf_val lo (ascMemIcc lo hi firstBounds.1 firstBounds.2)
    have secondValue := ascLayerOf_val lo (ascMemIcc lo hi secondBounds.1 secondBounds.2)
    rw [← firstValue, ← secondValue, equal]
  rw [← Finset.sum_image injective]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private theorem gainBudget_q1213_actual_ascent_charge_bound
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule) (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFRepresentative parameters)
    (trace : ODeletionPrefix M.data N.data) (chosen : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (closed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (ground : Finset N.data.incidence.Atom) (lo hi : AtomLayer N.data.layers.bounds) (cut : ℕ)
    (region : q1213AscentRegion N.data R parameters.recollisionCap ground lo hi cut) :
    let C := q1213ActualAscentContext N.data R parameters.recollisionCap ground lo hi cut cap region
    (∑ k ∈ Finset.Icc C.lo C.hi,
      ((C.lineExc k).card + 2 * N.data.incidence.bondComponentNumber (C.posThin k))) ≤
      (2 * parameters.recollisionCap + 4) *
        layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation := by
  classical
  let C := q1213ActualAscentContext N.data R parameters.recollisionCap ground lo hi cut cap region
  let first := fun layer : AtomLayer N.data.layers.bounds => max (pabFloorIndex lo.val cut layer.val) 1
  let inventory := fun layer : AtomLayer N.data.layers.bounds =>
    (N.data.incidence.tr129ClauseSevenExceptions R parameters.recollisionCap layer).card +
      2 * (N.data.incidence.bondComponentNumber
        ((Finset.Icc (first layer) (parameters.recollisionCap + 1)).biUnion
          fun index => R.atomsAtThin ⟨layer, index⟩) + q1213ZeroRootDefect N.data R layer)
  have charged : ∀ k, N.data.incidence.bondComponentNumber (C.posThin k) ≤
      N.data.incidence.bondComponentNumber
        ((Finset.Icc (max (pabFloorIndex lo.val cut k) 1) (parameters.recollisionCap + 1)).biUnion
          fun index => R.atomsAtThin ⟨ascLayerOf N.data.layers lo k, index⟩) +
        q1213ZeroRootDefect N.data R (ascLayerOf N.data.layers lo k) := by
    intro k
    have defect : N.data.incidence.bondComponentNumber
        (if pabFloorIndex lo.val cut k = 0 then
          q1213UnrootedZeroAtoms N.data R (ascLayerOf N.data.layers lo k) else ∅) ≤
        q1213ZeroRootDefect N.data R (ascLayerOf N.data.layers lo k) := by
      split_ifs
      · exact q1213_unrooted_zero_count_le N.data R _
      · rw [N.data.incidence.b1213BondComponentNumber_empty]
        exact Nat.zero_le _
    exact (N.data.incidence.forestUnion_componentNumber_le_add _ _).trans (Nat.add_le_add_left defect _)
  have pointwise : ∀ k ∈ Finset.Icc lo.val hi.val,
      (C.lineExc k).card + 2 * N.data.incidence.bondComponentNumber (C.posThin k) ≤
        inventory (ascLayerOf N.data.layers lo k) := by
    intro k inRange
    have bounds := Finset.mem_Icc.mp inRange
    have value := ascLayerOf_val lo (ascMemIcc lo hi bounds.1 bounds.2)
    dsimp only [inventory, first]
    rw [value]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (charged k)) _
  change (∑ k ∈ Finset.Icc lo.val hi.val,
    ((C.lineExc k).card + 2 * N.data.incidence.bondComponentNumber (C.posThin k))) ≤ _
  exact (Finset.sum_le_sum pointwise).trans ((gainBudget_sum_layers_le N.data lo hi inventory).trans
    (gainBudget_q1213_actual_selected_ascent_inventory_bound M N gain member trace chosen budget R empty cap closed positive
      first (fun _ => le_max_right _ _)))

private theorem gainBudget_q1213_actual_selected_PL_ascent
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule) (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFRepresentative parameters)
    (trace : ODeletionPrefix M.data N.data) (chosen : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (closed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (ground extra : Finset N.data.incidence.Atom) (lo hi : AtomLayer N.data.layers.bounds) (cut : ℕ)
    (region : q1213AscentRegion N.data R parameters.recollisionCap ground lo hi cut) :
    N.data.incidence.b1213PLAscent ground (N.data.layers.linesCrossingAt hi) extra
      ((2 * parameters.recollisionCap + 4) *
        layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation) := by
  let C := q1213ActualAscentContext N.data R parameters.recollisionCap ground lo hi cut cap region
  have charge := gainBudget_q1213_actual_ascent_charge_bound M N gain member trace chosen budget R empty cap closed positive
    ground lo hi cut region
  have result := ascPLAscent C extra _ charge
  have top : C.rline C.hi = N.data.layers.linesCrossingAt hi := by
    change N.data.layers.linesCrossingAt (ascLayerOf N.data.layers lo hi.val) = _
    congr 1
    exact Subtype.ext (ascLayerOf_val lo hi.property)
  rw [top] at result
  exact result

private theorem gainBudget_q1217_actual_none_PL_ascents
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule) (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFRepresentative parameters)
    (trace : ODeletionPrefix M.data N.data) (chosen : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (parent : ∀ first second, N.data.incidence.Parent first second → (R.thinLayer second).Le (R.thinLayer first))
    (closed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (upper : ThinLayer N.data.layers.bounds) (below one : AtomLayer N.data.layers.bounds)
    (adjacent : below.val + 1 = one.val) (upperLayer : upper.layer.val = one.val)
    (lineSet : Finset N.data.incidence.Line) :
    let cost := (2 * parameters.recollisionCap + 4) *
      layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation
    let crossing := N.data.layers.linesCrossingAt below
    let extra := R.survivingLayer one
    N.data.incidence.b1213PLAscent (R.atomsThinIio upper) crossing extra cost ∧
      N.data.incidence.b1213PLAscent
        (R.atomsThinIio upper \ proposition1213Y R N.wellFormed.bondOrientation crossing lineSet none upper)
        crossing extra cost := by
  intro cost crossing extra
  have lowerBelow : N.data.layers.bounds.bottom.val ≤ below.val := by
    have least := layerSelectionLowestThin_le N.data.layers.bounds (ThinLayer.mk below 0)
    change N.data.layers.bounds.bottom.val < below.val ∨
      (N.data.layers.bounds.bottom.val = below.val ∧ 0 ≤ (0 : ℕ)) at least
    omega
  have middleAscent : N.data.incidence.b1213PLAscent (R.atomsThinIio upper) crossing extra cost := by
    apply pabPLAscentOfSdiff N.data.incidence
    rw [q1217_actual_trimmed_none_eq N.data R upper below one adjacent upperLayer]
    exact gainBudget_q1213_actual_selected_PL_ascent M N gain member trace chosen budget R empty cap closed positive _ ∅
      N.data.layers.bounds.bottom below 0
      (q1213_actual_interval_ascent_region N.data N.wellFormed R parameters.recollisionCap
        empty parent N.data.layers.bounds.bottom below lowerBelow 0)
  exact ⟨middleAscent, pabPLAscentOfBondClosed N.data.incidence Finset.sdiff_subset
    (N.data.incidence.b1213SdiffY_bondClosed R N.wellFormed.bondOrientation crossing lineSet none upper)
    crossing extra cost middleAscent⟩

private theorem gainBudget_q1213_actual_half_none_outside_count
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule) (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFRepresentative parameters)
    (trace : ODeletionPrefix M.data N.data) (chosen : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (parent : ∀ first second, N.data.incidence.Parent first second → (R.thinLayer second).Le (R.thinLayer first))
    (closed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (zero : ∀ layer : AtomLayer M.data.layers.bounds,
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
        N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)))
    {K : LayerSelectionConstants} (upper : q1213OriginalHalfUpper N R parameters.recollisionCap K) :
    N.data.incidence.bondComponentNumber
      (R.atomsThinIio upper.zetaU \ proposition1213Y R N.wellFormed.bondOrientation
        (q1213BoundaryLines N upper.boundary) upper.lineSet none upper.zetaU) ≤
      layerSelectionCrossingCount N.data.layers upper.layerOne +
        (3 * parameters.recollisionCap + 6) *
          layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation +
        q1213BoundaryUShift N R upper.boundary upper.layerOne (upper.thinIndex + 1) +
        q1213HalfVStar upper (layerSelectionLowestThin N.data.layers.bounds) := by
  have lowest : N.data.layers.bounds.ellLo = 1 := by rw [← trace.bounds_eq]; exact member.1
  have rangeBound := gainBudget_q1213_actual_selected_thin_range_count M N gain member trace chosen budget R positive zero
    upper.layerOne upper.thinIndex (by have bounded := upper.thinIndex_le; omega)
  cases boundary : upper.boundary with
  | none =>
      have first : upper.layerOne.val = 1 := by
        have adjacent := upper.adjacent
        rw [boundary] at adjacent
        exact adjacent.symm
      have emptyY := q1213_half_first_Y_empty lowest upper first none
      rw [boundary] at emptyY
      rw [emptyY, Finset.sdiff_empty,
        q1213_half_first_middle_eq_thin_range lowest upper first]
      have scale := Nat.mul_le_mul_right
        (layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation)
        (show parameters.recollisionCap + 2 ≤ 3 * parameters.recollisionCap + 6 by omega)
      omega
  | some below =>
      have adjacent : below.val + 1 = upper.layerOne.val := by
        have relation := upper.adjacent
        rw [boundary] at relation
        exact relation
      let eta := layerSelectionLowestThin N.data.layers.bounds
      let last := layerSelectionZetaZero parameters.recollisionCap below upper.zetaU
      have bottomRegion : q1213HalfLowerRegion R eta upper.zetaU = R.atomsThinIio upper.zetaU := by
        classical
        ext atom
        simp only [q1213HalfLowerRegion, Finset.mem_filter]
        exact and_iff_left (layerSelectionLowestThin_le _ _)
      have middleEta : layerSelectionMiddle R none upper.zetaU = R.atomsThinIcc eta last := by
        change R.atomsThinIio upper.zetaU = _
        rw [← bottomRegion]
        exact q1213_half_lower_region_original R adjacent cap eta
      have lineSet : definition1212LineSet N.data.layers R below upper.layerOne upper.thinIndex = upper.lineSet := by
        unfold q1213OriginalHalfUpper.lineSet
        rw [boundary]
        rfl
      have unique : N.data.incidence.b1213Remark105 (layerSelectionMiddle R none upper.zetaU) :=
        q1213_actual_thin_region_remark105 N.data N.wellFormed R empty parent _
          (fun thin => thin.Lt upper.zetaU) (fun atom => R.mem_atomsThinIio upper.zetaU atom)
          (fun _ _ _ _ last _ high => ThinLayer.lt_of_le_of_lt high last)
      have ascents := gainBudget_q1217_actual_none_PL_ascents M N gain member trace chosen budget R empty cap parent closed
        positive upper.zetaU below upper.layerOne adjacent rfl upper.lineSet
      have pl := ascents.2
      rw [← lineSet] at pl
      have count := N.data.incidence.b1213ComponentNumber_sdiffY_le R none upper.zetaU
        eta last below upper.layerOne upper.thinIndex _ middleEta unique
        (b1213ThinRange_subset_middle R none upper.layerOne upper.thinIndex (by intro z impossible; cases impossible))
        (fun atom inside same => b1213middle_layerOne R none upper.layerOne upper.thinIndex atom inside same) pl
      have vCount := q1213_half_vStar_original upper below boundary cap eta
      rw [lineSet, ← vCount] at count
      have avoiding : (layerSelectionAvoiding N.data.layers R below upper.layerOne (upper.thinIndex + 1)).card =
          q1213BoundaryUShift N R upper.boundary upper.layerOne (upper.thinIndex + 1) := by rw [boundary]; rfl
      rw [avoiding, boundary] at count
      change N.data.incidence.bondComponentNumber
        (R.atomsThinIio upper.zetaU \ proposition1213Y R N.wellFormed.bondOrientation
          (N.data.layers.linesCrossingAt below) upper.lineSet none upper.zetaU) ≤ _
      change N.data.incidence.bondComponentNumber
        (R.atomsThinIio upper.zetaU \ proposition1213Y R N.wellFormed.bondOrientation
          (N.data.layers.linesCrossingAt below) upper.lineSet none upper.zetaU) ≤ _ at count
      nlinarith

private theorem gainBudget_q1213_actual_thin_fiber_coarse
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule) (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFRepresentative parameters)
    (trace : ODeletionPrefix M.data N.data) (chosen : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (zero : ∀ layer : AtomLayer M.data.layers.bounds,
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
        N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)))
    (layer : AtomLayer N.data.layers.bounds) (k : ℕ) :
    N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
      layerSelectionCrossingCount N.data.layers layer +
        2 * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation := by
  have steps := initialGain_q1213_actual_selected_steps_le_total_recollisions M N gain member trace chosen budget
  rcases Nat.eq_zero_or_pos k with isZero | isPositive
  · let original := AtomLayer.cast trace.bounds_eq.symm layer
    have same : AtomLayer.cast trace.bounds_eq original = layer := by
      apply Subtype.ext
      simp only [original, AtomLayer.val_cast]
    have fiber := zero original
    have physical := gainBudget_q1213_actual_prefix_physical_components_le_crossings_add_steps M N gain member trace original
    rw [same] at fiber physical
    rw [isZero]
    omega
  · have fiber := positive layer k isPositive
    have total := b1213LayerRecollisions_le_total N.wellFormed.bondOrientation layer
    omega

private theorem gainBudget_q1213_actual_half_none_upper_component_bound
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule) (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFRepresentative parameters)
    (trace : ODeletionPrefix M.data N.data) (chosen : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (zero : ∀ layer : AtomLayer M.data.layers.bounds,
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
        N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)))
    {K : LayerSelectionConstants} (upper : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower upper) (absent : lower.zetaD = none) (six : 2 ≤ K.cSix)
    (reduction : q1213OriginalReduction M K) (L : ℕ) (layerCap : M.data.layers.bounds.ellHi ≤ L)
    (thin : K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ L ≤ K.cSix⁻¹ ^ (parameters.recollisionCap + 2)) :
    (N.data.incidence.bondComponentNumber (R.atomsAtThin upper.zetaU) : ℝ) ≤
      4 * K.cSix⁻¹ * (lower.rhoThird : ℝ) := by
  have coarse := gainBudget_q1213_actual_thin_fiber_coarse M N gain member trace chosen budget R positive zero upper.layerOne upper.thinIndex
  have castCount : (N.data.incidence.bondComponentNumber (R.atomsAtThin upper.zetaU) : ℝ) ≤
      (layerSelectionCrossingCount N.data.layers upper.layerOne : ℝ) +
        2 * (layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation : ℝ) := by
    exact_mod_cast coarse
  have sourceReduction := initialGain_q1213_actual_prefix_original_reduction M N gain member trace K reduction
  have nativeCap : N.data.layers.bounds.ellHi ≤ L := by rw [← trace.bounds_eq]; exact layerCap
  have crossing := q1213_half_none_upper_crossing_bound upper lower absent six L thin
  have recollisions := q1217_half_none_recollision_bound upper lower absent six sourceReduction L nativeCap thin
  linarith

private theorem gainBudget_q1213_actual_half_none_outside_numeric
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule) (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFRepresentative parameters)
    (trace : ODeletionPrefix M.data N.data) (chosen : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (parent : ∀ first second, N.data.incidence.Parent first second → (R.thinLayer second).Le (R.thinLayer first))
    (closed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (zero : ∀ layer : AtomLayer M.data.layers.bounds,
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
        N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)))
    {K : LayerSelectionConstants} (upper : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower upper) (absent : lower.zetaD = none) (six : 2 ≤ K.cSix)
    (reduction : q1213OriginalReduction M K) (L : ℕ) (layerCap : M.data.layers.bounds.ellHi ≤ L)
    (thin : K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ L ≤ K.cSix⁻¹ ^ (parameters.recollisionCap + 2)) :
    (N.data.incidence.bondComponentNumber
      (R.atomsThinIio upper.zetaU \ proposition1213Y R N.wellFormed.bondOrientation
        (q1213BoundaryLines N upper.boundary) upper.lineSet none upper.zetaU) : ℝ) ≤
      (3 * (parameters.recollisionCap : ℝ) + 10) * K.cSix⁻¹ * (lower.rhoThird : ℝ) +
        K.cFive⁻¹ * (lower.rhoThird : ℝ) := by
  have sourceReduction := initialGain_q1213_actual_prefix_original_reduction M N gain member trace K reduction
  have nativeCap : N.data.layers.bounds.ellHi ≤ L := by rw [← trace.bounds_eq]; exact layerCap
  have crossing := q1213_half_none_upper_crossing_bound upper lower absent six L thin
  have recollisions := q1217_half_none_recollision_bound upper lower absent six sourceReduction L nativeCap thin
  have invFive := LayerSelectionConstants.inv_nonneg_of_one_le K.one_le_cFive
  have invSix := LayerSelectionConstants.inv_nonneg_of_one_le K.one_le_cSix
  have rhoNonnegative : 0 ≤ (lower.rhoThird : ℝ) := Nat.cast_nonneg _
  by_cases first : upper.layerOne.val = 1
  · have lowest : N.data.layers.bounds.ellLo = 1 := by rw [← trace.bounds_eq]; exact member.1
    rw [q1213_half_first_Y_empty lowest upper first none, Finset.sdiff_empty,
      q1213_half_first_middle_eq_thin_range lowest upper first]
    have rangeBound := gainBudget_q1213_actual_selected_thin_range_count M N gain member trace chosen budget R positive zero
      upper.layerOne upper.thinIndex (by have bounded := upper.thinIndex_le; omega)
    have castCount : (N.data.incidence.bondComponentNumber
        (b1213ThinRange R upper.layerOne upper.thinIndex) : ℝ) ≤
        (layerSelectionCrossingCount N.data.layers upper.layerOne : ℝ) +
          ((parameters.recollisionCap : ℝ) + 2) *
            (layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation : ℝ) := by
      exact_mod_cast rangeBound
    have paid := mul_le_mul_of_nonneg_left recollisions
      (show 0 ≤ (parameters.recollisionCap : ℝ) + 2 by positivity)
    have extra : 0 ≤ (2 * (parameters.recollisionCap : ℝ) + 6) * K.cSix⁻¹ * (lower.rhoThird : ℝ) := by positivity
    have fiveNonnegative : 0 ≤ K.cFive⁻¹ * (lower.rhoThird : ℝ) := mul_nonneg invFive rhoNonnegative
    nlinarith
  · have count := gainBudget_q1213_actual_half_none_outside_count M N gain member trace chosen budget R empty cap parent closed positive zero upper
    have castCount : (N.data.incidence.bondComponentNumber
        (R.atomsThinIio upper.zetaU \ proposition1213Y R N.wellFormed.bondOrientation
          (q1213BoundaryLines N upper.boundary) upper.lineSet none upper.zetaU) : ℝ) ≤
        (layerSelectionCrossingCount N.data.layers upper.layerOne : ℝ) +
          (3 * (parameters.recollisionCap : ℝ) + 6) *
            (layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation : ℝ) +
          (q1213BoundaryUShift N R upper.boundary upper.layerOne (upper.thinIndex + 1) : ℝ) +
          (q1213HalfVStar upper (layerSelectionLowestThin N.data.layers.bounds) : ℝ) := by
      exact_mod_cast count
    have stopping := ((lower.stopping.mp absent).resolve_left first)
    have third : lower.rhoThird = upper.rhoSecond := by rw [q1213OriginalHalfLower.rhoThird, absent]
    rw [← third] at stopping
    have avoiding := q1217_half_none_next_avoidance upper lower absent six
    have paid := mul_le_mul_of_nonneg_left recollisions
      (show 0 ≤ 3 * (parameters.recollisionCap : ℝ) + 6 by positivity)
    nlinarith

theorem q1213_initialGain_actual_half_none_four_budget
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule) (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFRepresentative parameters)
    (trace : ODeletionPrefix M.data N.data) (chosen : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (parent : ∀ first second, N.data.incidence.Parent first second → (R.thinLayer second).Le (R.thinLayer first))
    (closed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (zero : ∀ layer : AtomLayer M.data.layers.bounds,
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
        N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)))
    {K : LayerSelectionConstants} (upper : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower upper) (absent : lower.zetaD = none) (six : 2 ≤ K.cSix)
    (reduction : q1213OriginalReduction M K) (L : ℕ) (layerCap : M.data.layers.bounds.ellHi ≤ L)
    (thin : K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ L ≤ K.cSix⁻¹ ^ (parameters.recollisionCap + 2))
    (hierarchy : (3 * (parameters.recollisionCap : ℝ) + 14) * K.cFive ≤ K.cSix) :
    (N.data.incidence.bondComponentNumber
      (R.atomsThinIio upper.zetaU \ proposition1213Y R N.wellFormed.bondOrientation
        (q1213BoundaryLines N upper.boundary) upper.lineSet none upper.zetaU) : ℝ) +
      (N.data.incidence.bondComponentNumber (R.atomsAtThin upper.zetaU) : ℝ) ≤
        2 * K.cFive⁻¹ * (lower.rhoThird : ℝ) := by
  have outside := gainBudget_q1213_actual_half_none_outside_numeric M N gain member trace chosen budget R empty cap parent closed
    positive zero upper lower absent six reduction L layerCap thin
  have upperCount := gainBudget_q1213_actual_half_none_upper_component_bound M N gain member trace chosen budget R positive zero
    upper lower absent six reduction L layerCap thin
  have fivePositive : 0 < K.cFive := zero_lt_one.trans_le K.one_le_cFive
  have sixPositive : 0 < K.cSix := zero_lt_one.trans_le K.one_le_cSix
  have coefficient : (3 * (parameters.recollisionCap : ℝ) + 14) * K.cSix⁻¹ ≤ K.cFive⁻¹ := by
    rw [← div_eq_mul_inv, ← one_div]
    apply (div_le_div_iff₀ sixPositive fivePositive).mpr
    simpa only [one_mul] using hierarchy
  have paid := mul_le_mul_of_nonneg_right coefficient (Nat.cast_nonneg lower.rhoThird)
  nlinarith

end
end Boltzmann.HardSphere
