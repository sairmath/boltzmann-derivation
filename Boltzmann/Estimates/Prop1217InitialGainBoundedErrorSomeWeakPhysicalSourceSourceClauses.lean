module

public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorSelectedPhysicalSource
public import Boltzmann.Estimates.Prop1217InitialGainSomeWeakPhysicalSource
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorSomeWeakPhysicalSource
public import Boltzmann.Estimates.Prop1213InitialGainActualFourBudgetSourceClauses
public import Boltzmann.Estimates.Prop1213InitialGainActualSourceSourceClauses
public import Boltzmann.Estimates.Prop1213InitialGainOriginalHalfUpperSourceClauses
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses

/-!
# Genuine bounded-error some-lower weak physical branch

The consumer retains the SAME actual N, O-prefix, canonical thin refinement
and half selectors produced by the bounded-error physical selection. Only
its source B and full source C forest are read by the necessary budget
closure. Actual selected thin-fiber forests produce the lower forest, even
when the literal chosen prefix includes the retained exceptional top.

ONE original Option 2 construction produces a complete N tally, its normal
inventory, actual singleton witness, original Four budget and weak good
count. The physical readers and legal one-case operation retain the same
original phases, clocks and metadata. Its C4/C11 scalar estimates use the
original rho, including H0. No all-33A-good convention or top Clause D is
asserted. The original decoration is not consumed here; the whole-error
Lambda-minus-one count and epsilon loss remain separate consumers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private def bounded_error_some_layerEquiv {source target : MoleculeData} (trace : ODeletionPrefix source target) :
    AtomLayer source.layers.bounds ≃ AtomLayer target.layers.bounds where
  toFun := AtomLayer.cast trace.bounds_eq
  invFun := AtomLayer.cast trace.bounds_eq.symm
  left_inv := by intro layer; apply Subtype.ext; simp only [AtomLayer.val_cast]
  right_inv := by intro layer; apply Subtype.ext; simp only [AtomLayer.val_cast]

private theorem bounded_error_some_q1213_actual_selected_steps_le_total_recollisions
    (M N : LabeledMolecule)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (trace : ODeletionPrefix M.data N.data) (chosen : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer)) :
    trace.stepCount ≤ layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation := by
  classical
  rw [q1213_actual_prefix_total_recollisions_eq M N trace
    sourceForests]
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

private theorem bounded_error_some_q1213_actual_prefix_rooted_count_ge_original
    (M N : LabeledMolecule)
    (clauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (trace : ODeletionPrefix M.data N.data) (layer : AtomLayer M.data.layers.bounds) :
    Nat.card (M.data.ExactLayerComponent layer) ≤
      (q1213RootedPhysicalComponents N.data (AtomLayer.cast trace.bounds_eq layer)).card := by
  classical
  let target := AtomLayer.cast trace.bounds_eq layer
  let collapse : {component // component ∈ q1213RootedPhysicalComponents N.data target} →
      M.data.ExactLayerComponent layer := fun component => q1213ActualComponentCollapse trace layer component.val
  have roots := (layerCut_componentsContainRoot_iff M layer).mpr
    (layerCut_componentsContainRoot_of_clauseB M layer (clauseB layer))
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

private theorem bounded_error_some_q1213_actual_prefix_unrooted_count_add_original_le
    (M N : LabeledMolecule)
    (clauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (trace : ODeletionPrefix M.data N.data) (layer : AtomLayer M.data.layers.bounds) :
    (q1213UnrootedPhysicalComponents N.data (AtomLayer.cast trace.bounds_eq layer)).card +
        Nat.card (M.data.ExactLayerComponent layer) ≤
      Nat.card (N.data.ExactLayerComponent (AtomLayer.cast trace.bounds_eq layer)) := by
  classical
  have rooted := bounded_error_some_q1213_actual_prefix_rooted_count_ge_original M N clauseB trace layer
  have inside := Finset.card_le_card (Finset.subset_univ
    (q1213RootedPhysicalComponents N.data (AtomLayer.cast trace.bounds_eq layer)))
  simp only [q1213UnrootedPhysicalComponents, Finset.card_sdiff, Finset.inter_univ,
    Finset.card_univ, Nat.card_eq_fintype_card] at rooted inside ⊢
  omega

private theorem bounded_error_some_q1213_actual_prefix_total_unrooted_le_steps
    (M N : LabeledMolecule)
    (clauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (trace : ODeletionPrefix M.data N.data) :
    (∑ layer : AtomLayer N.data.layers.bounds,
      (q1213UnrootedPhysicalComponents N.data layer).card) ≤ trace.stepCount := by
  classical
  have summed := Finset.sum_le_sum (s := (Finset.univ : Finset (AtomLayer M.data.layers.bounds)))
    (fun layer _ => bounded_error_some_q1213_actual_prefix_unrooted_count_add_original_le M N clauseB trace layer)
  have bad : (∑ layer : AtomLayer M.data.layers.bounds,
      (q1213UnrootedPhysicalComponents N.data (AtomLayer.cast trace.bounds_eq layer)).card) =
      ∑ layer : AtomLayer N.data.layers.bounds, (q1213UnrootedPhysicalComponents N.data layer).card :=
    Fintype.sum_equiv (bounded_error_some_layerEquiv trace) _ _ (fun _ => rfl)
  have all : (∑ layer : AtomLayer M.data.layers.bounds,
      Nat.card (N.data.ExactLayerComponent (AtomLayer.cast trace.bounds_eq layer))) =
      ∑ layer : AtomLayer N.data.layers.bounds, Nat.card (N.data.ExactLayerComponent layer) :=
    Fintype.sum_equiv (bounded_error_some_layerEquiv trace) _ _ (fun _ => rfl)
  rw [Finset.sum_add_distrib, bad, all] at summed
  have growth := q1213_actual_prefix_total_complete_component_count M N trace
    sourceForests
  omega

private theorem bounded_error_some_q1213_actual_prefix_original_reduction
    (M N : LabeledMolecule)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (trace : ODeletionPrefix M.data N.data) (K : LayerSelectionConstants)
    (reduction : q1213OriginalReduction M K) : q1213OriginalReduction N K := by
  have forests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer :=
    sourceForests
  constructor
  · rw [q1213_actual_prefix_root_count trace, q1213_actual_prefix_original_rho M N trace forests]
    exact reduction.root_card_le
  · rw [q1213_actual_prefix_total_recollisions_eq M N trace forests,
      q1213_actual_prefix_original_rho M N trace forests]
    exact reduction.recollisions_le

private theorem bounded_error_some_budget_q1213_original_complete_component_count
    (M : LabeledMolecule)
    (clauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (layer : AtomLayer M.data.layers.bounds) :
    Nat.card (M.data.ExactLayerComponent layer) ≤ (M.data.layers.linesCrossingAt layer).card := by
  classical
  have roots := (layerCut_componentsContainRoot_iff M layer).mpr
    (layerCut_componentsContainRoot_of_clauseB M layer (clauseB layer))
  let owner : {line // line ∈ M.data.layers.linesCrossingAt layer} → M.data.ExactLayerComponent layer :=
    fun line => M.data.exactLayerComponentOfLine layer
      ⟨line.1, M.data.layers.linesCrossingAt_subset_linesOccurringAt layer line.2⟩
  have onto : Function.Surjective owner := by
    intro component
    obtain ⟨line, crossing, same⟩ := roots component
    exact ⟨⟨line.1, (M.data.layers.mem_linesCrossingAt layer line.1).mpr crossing⟩, same⟩
  have bound := Nat.card_le_card_of_surjective owner onto
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using bound

private theorem bounded_error_some_budget_q1213_actual_prefix_physical_components_le_crossings_add_steps
    (M N : LabeledMolecule)
    (clauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (trace : ODeletionPrefix M.data N.data) (layer : AtomLayer M.data.layers.bounds) :
    N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)) ≤
      RawIncidence.layerSelectionCrossingCount N.data.layers (AtomLayer.cast trace.bounds_eq layer) + trace.stepCount := by
  have atoms := q1213_physical_atom_components_le_complete N (AtomLayer.cast trace.bounds_eq layer)
  have growth := q1213_actual_prefix_complete_component_growth M N trace layer
    (sourceForests layer)
  have original := bounded_error_some_budget_q1213_original_complete_component_count M clauseB layer
  rw [q1213_actual_prefix_crossing_count trace layer]
  change _ ≤ (M.data.layers.linesCrossingAt layer).card + trace.stepCount
  omega

private theorem bounded_error_some_budget_sum_range_positive (c : ℕ → ℕ) (C R : ℕ) (zero : c 0 ≤ C)
    (positive : ∀ k, 1 ≤ k → c k ≤ R) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), c k) ≤ C + n * R := by
  induction n with
  | zero => simpa only [Nat.zero_add, Finset.sum_range_one, Nat.zero_mul, Nat.add_zero] using zero
  | succ n ih =>
      rw [Finset.sum_range_succ]
      have bound := positive (n + 1) (by omega)
      simp only [Nat.succ_mul]
      omega

private theorem bounded_error_some_budget_q1213_actual_selected_thin_range_count
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (clauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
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
      have physical := bounded_error_some_budget_q1213_actual_prefix_physical_components_le_crossings_add_steps M N clauseB sourceForests trace original
      rw [same] at fiber physical
      have unionCount := N.data.incidence.b1213BondComponentNumber_biUnion_le (Finset.range (n + 1))
        (fun k => R.atomsAtThin ⟨layer, k⟩)
      have sumBound := bounded_error_some_budget_sum_range_positive (fun k => N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩))
        (N.data.incidence.bondComponentNumber (N.data.layers.atomsAt layer))
        (layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
        fiber (positive layer) n
      have steps := bounded_error_some_q1213_actual_selected_steps_le_total_recollisions M N sourceForests trace chosen budget
      have localBudget := b1213LayerRecollisions_le_total N.wellFormed.bondOrientation layer
      have product := Nat.mul_le_mul_left n localBudget
      have totalScale := Nat.mul_le_mul_right
        (layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation) cap
      change N.data.incidence.bondComponentNumber
        ((Finset.range (n + 1)).biUnion fun k => R.atomsAtThin ⟨layer, k⟩) ≤ _
      rw [Nat.succ_mul n] at totalScale
      omega

theorem q1213_actual_total_line_zero_defects_le_steps_of_source_clauses
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (clauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (trace : ODeletionPrefix M.data N.data) (R : N.data.layers.Refinement)
    (empty : R.deleted = ∅) (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (closed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer) :
    (∑ layer : AtomLayer N.data.layers.bounds,
      ((N.data.incidence.tr129ClauseSevenExceptions R parameters.recollisionCap layer).card +
        q1213ZeroRootDefect N.data R layer)) ≤ trace.stepCount := by
  apply le_trans (Finset.sum_le_sum fun layer _ => ?_)
    (bounded_error_some_q1213_actual_prefix_total_unrooted_le_steps M N clauseB sourceForests trace)
  exact q1213_actual_line_and_subset_defects_le_unrooted N.data N.wellFormed R parameters.recollisionCap
    empty cap layer _ (N.data.incidence.tr129atomsAtThinZero_subset_atomsAt R layer) (closed layer)

private theorem bounded_error_some_budget_q1213_actual_total_line_zero_defects_le_steps
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (clauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (trace : ODeletionPrefix M.data N.data) (R : N.data.layers.Refinement)
    (empty : R.deleted = ∅) (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (closed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer) :
    (∑ layer : AtomLayer N.data.layers.bounds,
      ((N.data.incidence.tr129ClauseSevenExceptions R parameters.recollisionCap layer).card +
        q1213ZeroRootDefect N.data R layer)) ≤ trace.stepCount := by
  exact q1213_actual_total_line_zero_defects_le_steps_of_source_clauses (parameters := parameters) M N clauseB sourceForests trace R empty cap closed

private theorem bounded_error_some_budget_q1213_actual_selected_weighted_root_defects_le
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (clauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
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
  have sumBound := bounded_error_some_budget_q1213_actual_total_line_zero_defects_le_steps M N clauseB sourceForests trace R empty cap closed
  have steps := bounded_error_some_q1213_actual_selected_steps_le_total_recollisions M N sourceForests trace chosen budget
  calc
    _ ≤ ∑ layer : AtomLayer N.data.layers.bounds,
        2 * ((N.data.incidence.tr129ClauseSevenExceptions R parameters.recollisionCap layer).card +
          q1213ZeroRootDefect N.data R layer) :=
      Finset.sum_le_sum fun _ _ => by omega
    _ = 2 * ∑ layer : AtomLayer N.data.layers.bounds,
        ((N.data.incidence.tr129ClauseSevenExceptions R parameters.recollisionCap layer).card +
          q1213ZeroRootDefect N.data R layer) := (Finset.mul_sum ..).symm
    _ ≤ _ := Nat.mul_le_mul_left 2 (sumBound.trans steps)

private theorem bounded_error_some_budget_q1213_actual_selected_ascent_inventory_bound
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (clauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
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
  have defects := bounded_error_some_budget_q1213_actual_selected_weighted_root_defects_le M N clauseB sourceForests trace chosen budget R empty cap closed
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

private theorem bounded_error_some_budget_sum_layers_le (data : MoleculeData) (lo hi : AtomLayer data.layers.bounds)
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

private theorem bounded_error_some_budget_q1213_actual_ascent_charge_bound
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (clauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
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
  exact (Finset.sum_le_sum pointwise).trans ((bounded_error_some_budget_sum_layers_le N.data lo hi inventory).trans
    (bounded_error_some_budget_q1213_actual_selected_ascent_inventory_bound M N clauseB sourceForests trace chosen budget R empty cap closed positive
      first (fun _ => le_max_right _ _)))

private theorem bounded_error_some_budget_q1213_actual_selected_PL_ascent
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (clauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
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
  have charge := bounded_error_some_budget_q1213_actual_ascent_charge_bound M N clauseB sourceForests trace chosen budget R empty cap closed positive
    ground lo hi cut region
  have result := ascPLAscent C extra _ charge
  have top : C.rline C.hi = N.data.layers.linesCrossingAt hi := by
    change N.data.layers.linesCrossingAt (ascLayerOf N.data.layers lo hi.val) = _
    congr 1
    exact Subtype.ext (ascLayerOf_val lo hi.property)
  rw [top] at result
  exact result


private theorem trimmed_half_open_eq
    (data : MoleculeData) (R : data.layers.Refinement)
    (lower upper : ThinLayer data.layers.bounds) (below one : AtomLayer data.layers.bounds)
    (adjacent : below.val + 1 = one.val) (upperLayer : upper.layer.val = one.val) :
    layerSelectionAtomsThinIoc R lower upper \ R.survivingLayer one =
      q1213AscentAtoms data R lower.layer below (lower.index + 1) := by
  classical
  ext atom
  rw [Finset.mem_sdiff, b1213mem_atomsThinIoc R, R.mem_survivingLayer, q1213_mem_ascent_atoms]
  have sameLayer : data.layers.atomLayer atom = one ↔ (data.layers.atomLayer atom).val = one.val :=
    Subtype.ext_iff
  rw [sameLayer]
  change ((atom ∉ R.deleted ∧
    (lower.layer.val < (data.layers.atomLayer atom).val ∨
      (lower.layer.val = (data.layers.atomLayer atom).val ∧ lower.index < R.index atom)) ∧
    ((data.layers.atomLayer atom).val < upper.layer.val ∨
      ((data.layers.atomLayer atom).val = upper.layer.val ∧ R.index atom ≤ upper.index))) ∧
    ¬ (atom ∉ R.deleted ∧ (data.layers.atomLayer atom).val = one.val)) ↔
    atom ∉ R.deleted ∧ lower.layer.val ≤ (data.layers.atomLayer atom).val ∧
      (data.layers.atomLayer atom).val ≤ below.val ∧
      ((data.layers.atomLayer atom).val = lower.layer.val → lower.index + 1 ≤ R.index atom)
  rw [upperLayer]
  constructor
  · rintro ⟨⟨retained, bottom, top⟩, outside⟩
    have different : (data.layers.atomLayer atom).val ≠ one.val :=
      fun equal => outside ⟨retained, equal⟩
    refine ⟨retained, ?_, ?_, ?_⟩ <;> omega
  · rintro ⟨retained, low, high, bottom⟩
    refine ⟨⟨retained, ?_, ?_⟩, ?_⟩
    · omega
    · omega
    · rintro ⟨_, equal⟩
      omega

/-- The literal original half-open selected band satisfies the same
printed numerical scale, with its ascent and uniqueness constructed. -/
private theorem bounded_error_some_some_half_open_component_bound
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (clauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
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
    (choice : q1213OriginalHalfLower upper) (seven : 2 ≤ K.cSeven)
    (reduction : q1213OriginalReduction M K)
    (constants : b1213ConstantRelations K (q1213BoundaryIndex upper.boundary + 1)
      upper.thinIndex choice.exponent parameters.recollisionCap)
    (lower : ThinLayer N.data.layers.bounds) (selected : choice.zetaD = some lower) :
    (N.data.incidence.bondComponentNumber (layerSelectionHalfOpenBelow R choice.zetaD upper.zetaU) : ℝ) ≤
      10 * K.cFive⁻¹ * (choice.rhoThird : ℝ) := by
  obtain ⟨belowLayer, _boundary, adjacent, _lines, shiftReader, _third, _below⟩ :=
    q1213_half_some_original_boundary upper choice constants.two_le_cSix cap lower selected
  have belowZero : ∀ z, choice.zetaD = some z → z.Lt (ThinLayer.mk upper.layerOne 0) :=
    fun z hz => q1213_half_some_below_physical_upper upper choice constants.two_le_cSix z hz
  have lowerBelow : lower.layer.val ≤ belowLayer.val := by
    have order := belowZero lower selected
    change lower.layer.val < upper.layerOne.val ∨
      (lower.layer.val = upper.layerOne.val ∧ lower.index < 0) at order
    omega
  have halfOpenAscent : N.data.incidence.b1213PLAscent
      (layerSelectionAtomsThinIoc R lower upper.zetaU) (N.data.layers.linesCrossingAt belowLayer)
      (R.survivingLayer upper.layerOne)
      ((2 * parameters.recollisionCap + 4) * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation) := by
    apply pabPLAscentOfSdiff N.data.incidence
    rw [trimmed_half_open_eq N.data R lower upper.zetaU belowLayer upper.layerOne
      adjacent rfl]
    exact bounded_error_some_budget_q1213_actual_selected_PL_ascent M N clauseB sourceForests trace chosen budget R empty cap closed positive _ ∅
      lower.layer belowLayer (lower.index + 1)
      (q1213_actual_interval_ascent_region N.data N.wellFormed R parameters.recollisionCap
        empty parent lower.layer belowLayer lowerBelow (lower.index + 1))
  have uniqueClosed : N.data.incidence.b1213Remark105 (layerSelectionAtomsThinIoc R lower upper.zetaU) :=
    q1213_actual_thin_region_remark105 N.data N.wellFormed R empty parent _
      (fun thin => lower.Lt thin ∧ thin.Le upper.zetaU)
      (fun atom => b1213mem_atomsThinIoc R lower upper.zetaU atom)
      (fun _ _ _ first last low high => ⟨ThinLayer.lt_of_lt_of_le first.1 low, ThinLayer.le_trans high last.2⟩)
  have unique : N.data.incidence.b1213Remark105 (layerSelectionHalfOpenBelow R choice.zetaD upper.zetaU) := by
    simpa only [selected, b1213HalfOpenBelow_some] using uniqueClosed
  have pl : N.data.incidence.b1213PLAscent (layerSelectionHalfOpenBelow R choice.zetaD upper.zetaU)
      (N.data.layers.linesCrossingAt belowLayer) (R.survivingLayer upper.layerOne)
      ((2 * parameters.recollisionCap + 4) * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation) := by
    simpa only [selected, b1213HalfOpenBelow_some] using halfOpenAscent
  have natBound := N.data.incidence.b1213ComponentNumber_le_layerOne R
    (layerSelectionHalfOpenBelow R choice.zetaD upper.zetaU) belowLayer upper.layerOne
    (upper.thinIndex + 1) _ unique
    (b1213ThinRange_subset_halfOpenBelow R choice.zetaD upper.layerOne upper.thinIndex belowZero)
    (fun atom member same => b1213halfOpenBelow_layerOne R choice.zetaD upper.layerOne upper.thinIndex atom member same) pl
  have rangeBound := bounded_error_some_budget_q1213_actual_selected_thin_range_count (parameters := parameters) M N clauseB sourceForests trace chosen budget R positive zero
    upper.layerOne (upper.thinIndex + 1) (by have bound := upper.thinIndex_le; omega)
  have avoiding : (layerSelectionAvoiding N.data.layers R belowLayer upper.layerOne
      (upper.thinIndex + 1)).card =
      layerSelectionUShift N.data.layers R belowLayer upper.layerOne (upper.thinIndex + 1) := rfl
  rw [avoiding] at natBound
  have total : N.data.incidence.bondComponentNumber (layerSelectionHalfOpenBelow R choice.zetaD upper.zetaU) ≤
      layerSelectionCrossingCount N.data.layers upper.layerOne +
      (parameters.recollisionCap + 2) * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation +
      (2 * parameters.recollisionCap + 4) * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation +
      layerSelectionUShift N.data.layers R belowLayer upper.layerOne (upper.thinIndex + 1) := by omega
  have castBound : (N.data.incidence.bondComponentNumber (layerSelectionHalfOpenBelow R choice.zetaD upper.zetaU) : ℝ) ≤
      (layerSelectionCrossingCount N.data.layers upper.layerOne : ℝ) +
      (((parameters.recollisionCap + 2) * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation : ℕ) : ℝ) +
      (((2 * parameters.recollisionCap + 4) * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation : ℕ) : ℝ) +
      (layerSelectionUShift N.data.layers R belowLayer upper.layerOne (upper.thinIndex + 1) : ℝ) := by
    exact_mod_cast total
  have targetReduction := bounded_error_some_q1213_actual_prefix_original_reduction M N sourceForests trace K reduction
  obtain ⟨_roots, recollisions, thin, crossing, shift⟩ :=
    q1213_half_original_numeric_inputs upper choice targetReduction seven constants
  rw [shiftReader] at shift
  apply b1213Target K choice.rhoThird (m := 4) (by norm_num)
  linarith

/-- The first three printed estimates for the SAME actual target, view,
selector and original constants. All required PL and region laws are built. -/
private theorem bounded_error_some_root_component_bounds
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (clauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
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
    {K : LayerSelectionConstants} (upper : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (choice : q1213OriginalHalfLower upper) (seven : 2 ≤ K.cSeven)
    (reduction : q1213OriginalReduction M K)
    (constants : b1213ConstantRelations K (q1213BoundaryIndex upper.boundary + 1)
      upper.thinIndex choice.exponent parameters.recollisionCap)
 :
    (N.data.incidence.bondComponentNumber R.survivors : ℝ) ≤ 10 * K.cFive⁻¹ * (choice.rhoThird : ℝ) ∧
    (N.data.incidence.bondComponentNumber (R.atomsThinIoi upper.zetaU) : ℝ) ≤
      10 * K.cFive⁻¹ * (choice.rhoThird : ℝ) ∧
    (N.data.incidence.bondComponentNumber (layerSelectionAboveZetaD R choice.zetaD) : ℝ) ≤
      10 * K.cFive⁻¹ * (choice.rhoThird : ℝ) := by
  have targetReduction := bounded_error_some_q1213_actual_prefix_original_reduction M N sourceForests trace K reduction
  obtain ⟨roots, recollisions, _layer, _crossing, _shift⟩ :=
    q1213_half_original_numeric_inputs upper choice targetReduction seven constants
  have numeric (ground : Finset N.data.incidence.Atom) (lo : AtomLayer N.data.layers.bounds) (cut : ℕ)
      (region : q1213AscentRegion N.data R parameters.recollisionCap ground lo N.data.layers.bounds.top cut) :
      (N.data.incidence.bondComponentNumber ground : ℝ) ≤ 10 * K.cFive⁻¹ * (choice.rhoThird : ℝ) := by
    have ascent := bounded_error_some_budget_q1213_actual_selected_PL_ascent M N clauseB sourceForests trace chosen budget R empty cap closed positive
      ground ∅ lo N.data.layers.bounds.top cut region
    have count := N.data.incidence.b1213ComponentNumber_le_lines_add ground N.data.layers.rootLines _ region.unique
      (wirB1213PLAscentRootLines N.data.incidence ground ∅ _ ascent)
    have castCount : (N.data.incidence.bondComponentNumber ground : ℝ) ≤ (N.data.layers.rootLines.card : ℝ) +
        (((2 * parameters.recollisionCap + 4) *
          layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation : ℕ) : ℝ) := by
      exact_mod_cast count
    apply b1213Target K choice.rhoThird (m := 2) (by norm_num)
    linarith
  have whole := numeric R.survivors N.data.layers.bounds.bottom 0
    (q1213_actual_survivors_ascent_region N.data N.wellFormed R parameters.recollisionCap empty parent)
  have tailBound (zeta : ThinLayer N.data.layers.bounds) :
      (N.data.incidence.bondComponentNumber (R.atomsThinIoi zeta) : ℝ) ≤ 10 * K.cFive⁻¹ * (choice.rhoThird : ℝ) :=
    numeric (R.atomsThinIoi zeta) zeta.layer (zeta.index + 1)
      (q1213_actual_upper_tail_ascent_region N.data N.wellFormed R parameters.recollisionCap empty parent zeta)
  refine ⟨whole, tailBound upper.zetaU, ?_⟩
  cases lower : choice.zetaD with
  | none => simpa only [layerSelectionAboveZetaD, lower] using whole
  | some zeta => simpa only [layerSelectionAboveZetaD, lower] using tailBound zeta


/-- The two literal counts paying the outer complementary construction
sum to at most 20 C5^-1 rhoThird, on the SAME actual N/view/selector. -/
private theorem bounded_error_some_outer_cost_bound
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (clauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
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
    {K : LayerSelectionConstants} (upper : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (choice : q1213OriginalHalfLower upper) (seven : 2 ≤ K.cSeven)
    (reduction : q1213OriginalReduction M K)
    (constants : b1213ConstantRelations K (q1213BoundaryIndex upper.boundary + 1)
      upper.thinIndex choice.exponent parameters.recollisionCap)
    (S : Finset N.data.incidence.Atom) :
    (N.data.incidence.bondComponentNumber (R.atomsThinIoi upper.zetaU) : ℝ) +
      ((Finset.univ.filter (fun component : N.data.incidence.BondComponent Finset.univ =>
        (∀ atom ∈ N.data.incidence.toyBondComponentAtoms Finset.univ component,
          N.data.incidence.degreeIn Finset.univ atom = 4) ∧
        N.data.incidence.toyBondComponentAtoms Finset.univ component ⊆ S)).card : ℝ) ≤
      20 * K.cFive⁻¹ * (choice.rhoThird : ℝ) := by
  classical
  obtain ⟨whole, upper, _⟩ := bounded_error_some_root_component_bounds M N clauseB sourceForests trace chosen budget R
    empty cap parent closed positive upper choice seven reduction constants
  have survivors : R.survivors = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro atom
    rw [R.mem_survivors, empty]
    exact Finset.notMem_empty _
  rw [survivors] at whole
  have subsetCount : (Finset.univ.filter (fun component : N.data.incidence.BondComponent Finset.univ =>
      (∀ atom ∈ N.data.incidence.toyBondComponentAtoms Finset.univ component,
        N.data.incidence.degreeIn Finset.univ atom = 4) ∧
      N.data.incidence.toyBondComponentAtoms Finset.univ component ⊆ S)).card ≤
      N.data.incidence.bondComponentNumber Finset.univ := by
    rw [N.data.incidence.b1213BondComponentNumber_eq, Nat.card_eq_fintype_card]
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_univ)
  have castCount : ((Finset.univ.filter (fun component : N.data.incidence.BondComponent Finset.univ =>
      (∀ atom ∈ N.data.incidence.toyBondComponentAtoms Finset.univ component,
        N.data.incidence.degreeIn Finset.univ atom = 4) ∧
      N.data.incidence.toyBondComponentAtoms Finset.univ component ⊆ S)).card : ℝ) ≤
      (N.data.incidence.bondComponentNumber Finset.univ : ℝ) := by exact_mod_cast subsetCount
  linarith

/-- Original selected-source assumptions produce one complete original
Option 2 tally with no 33B/44 and the original printed Four budget. -/
private theorem bounded_error_some_option2_actual_half_singleton_tally_numeric
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (clauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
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
    (choice : q1213OriginalHalfLower upper) (seven : 2 ≤ K.cSeven)
    (reduction : q1213OriginalReduction M K)
    (constants : b1213ConstantRelations K (q1213BoundaryIndex upper.boundary + 1)
      upper.thinIndex choice.exponent parameters.recollisionCap)
    (lower : ThinLayer N.data.layers.bounds) (selected : choice.zetaD = some lower)
    (regular : N.data.incidence.IsRegular) (noTwo : N.data.incidence.NoTwoOvSegments) (full : N.data.IsFull)
    (Y : Finset N.data.incidence.Atom) (yMiddle : Y ⊆ R.atomsThinIoo lower upper.zetaU)
    (forest : N.data.incidence.IsForestIn N.wellFormed.linePathWellFormed.bondOrientation (R.atomsAtThin lower)) :
    ∃ T : N.data.incidence.proposition1217Tally,
      T.start = Finset.univ ∧ T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      (T.fourCount : ℝ) ≤
        (N.data.incidence.definition1214LayerG N.wellFormed.linePathWellFormed.bondOrientation
          R lower upper.zetaU Y : ℝ) + 30 * K.cFive⁻¹ * (choice.rhoThird : ℝ) ∧
      (T.fourCount : ℝ) ≤
        100 * K.cFive⁻¹ * (choice.rhoThird : ℝ) +
          (N.data.incidence.definition1214LayerG N.wellFormed.linePathWellFormed.bondOrientation
            R lower upper.zetaU Y : ℝ) ∧
      (∀ sa ∈ T.steps, N.data.incidence.PieceIsTwo sa.1 sa.2 ∨ N.data.incidence.PieceIsThree sa.1 sa.2 ∨
        N.data.incidence.PieceIsFour sa.1 sa.2 ∨ N.data.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      q1215SingletonsOn N.data.incidence T.steps
        (N.data.incidence.definition1214LayerV N.wellFormed.linePathWellFormed.bondOrientation
          R lower upper.zetaU Y) := by
  have loHi : lower.Lt upper.zetaU := choice.below lower selected
  obtain ⟨_inner, _outer, _P, _Q, T, _innerStart, _outerStart, _pStart, _pEnd, _pSteps,
      _qStart, _qSteps, start, _steps, _four, noB, no44, sourceCost, shapes, region⟩ :=
    q1215_option2_actual_complete_singleton_tally_source_cost N.data N.wellFormed regular noTwo full
      R empty parent lower upper.zetaU loHi Y yMiddle forest
  let first := N.data.incidence.definition1214Option2CutFirst
    N.wellFormed.linePathWellFormed.bondOrientation R lower upper.zetaU Y
  let G := N.data.incidence.definition1214LayerG
    N.wellFormed.linePathWellFormed.bondOrientation R lower upper.zetaU Y
  have halfOpen := bounded_error_some_some_half_open_component_bound M N clauseB sourceForests trace chosen budget
    R empty cap parent closed positive zero upper choice seven reduction constants lower selected
  have outer := bounded_error_some_outer_cost_bound M N clauseB sourceForests trace chosen budget
    R empty cap parent closed positive upper choice seven reduction constants firstᶜ
  have below (z : ThinLayer N.data.layers.bounds) (hz : choice.zetaD = some z) : z.Lt upper.zetaU :=
    choice.below z hz
  have regionEq : layerSelectionHalfOpenBelow R choice.zetaD upper.zetaU =
      R.atomsAtThin upper.zetaU ∪ R.atomsThinIoo lower upper.zetaU := by
    rw [b1213HalfOpenBelow_eq R choice.zetaD upper.zetaU below, selected, b1213Middle_some, Finset.union_comm]
  rw [regionEq] at halfOpen
  have castCost : (T.fourCount : ℝ) ≤ (G : ℝ) +
      (N.data.incidence.bondComponentNumber
        (R.atomsAtThin upper.zetaU ∪ R.atomsThinIoo lower upper.zetaU) : ℝ) +
      (N.data.incidence.bondComponentNumber (R.atomsThinIoi upper.zetaU) : ℝ) +
      ((Finset.univ.filter (fun c : N.data.incidence.BondComponent Finset.univ =>
        (∀ a ∈ N.data.incidence.toyBondComponentAtoms Finset.univ c,
          N.data.incidence.degreeIn Finset.univ a = 4) ∧
        N.data.incidence.toyBondComponentAtoms Finset.univ c ⊆ firstᶜ)).card : ℝ) := by
    exact_mod_cast sourceCost
  have bound : (T.fourCount : ℝ) ≤ (G : ℝ) + 30 * K.cFive⁻¹ * (choice.rhoThird : ℝ) := by linarith
  have nonnegative : 0 ≤ K.cFive⁻¹ * (choice.rhoThird : ℝ) :=
    mul_nonneg (LayerSelectionConstants.inv_nonneg_of_one_le K.one_le_cFive) (Nat.cast_nonneg _)
  exact ⟨T, start, noB, no44, bound, by nlinarith, shapes, region⟩


private theorem bounded_error_some_actual_half_original_density
    {parameters : MoleculeData.Definition320Parameters} (original current : LabeledMolecule)
    (sourceForests : ∀ layer, original.data.ExactLayerClusterGraphIsForest original.wellFormed layer)
    (trace : ODeletionPrefix original.data current.data) (refined : current.data.layers.Refinement)
    (constants : LayerSelectionConstants)
    (upper : q1213OriginalHalfUpper current refined parameters.recollisionCap constants)
    (sel : q1213OriginalHalfLower upper) (six : 2 ≤ constants.cSix) (cEight : ℝ)
    (hierarchy : 4 * constants.cSeven ^ q1213BoundaryIndex upper.boundary *
      constants.cSix ^ upper.thinIndex * constants.cFive ^ sel.exponent ≤ cEight) :
    cEight⁻¹ * (original.definition71Rho : ℝ) ≤ (sel.rhoThird : ℝ) := by
  have fivePositive : 0 < constants.cFive := zero_lt_one.trans_le constants.one_le_cFive
  have sixPositive : 0 < constants.cSix := zero_lt_one.trans_le constants.one_le_cSix
  have sevenPositive : 0 < constants.cSeven := zero_lt_one.trans_le constants.one_le_cSeven
  have scalePositive : 0 < 4 * constants.cSeven ^ q1213BoundaryIndex upper.boundary *
      constants.cSix ^ upper.thinIndex * constants.cFive ^ sel.exponent := by positivity
  have eightPositive : 0 < cEight := scalePositive.trans_le hierarchy
  have density := q1213_half_original_density sel six
  rw [q1213_actual_prefix_original_rho original current trace sourceForests] at density
  have enlarged := density.trans (mul_le_mul_of_nonneg_right hierarchy (Nat.cast_nonneg sel.rhoThird))
  calc
    _ ≤ cEight⁻¹ * (cEight * (sel.rhoThird : ℝ)) :=
      mul_le_mul_of_nonneg_left enlarged (inv_pos.mpr eightPositive).le
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ eightPositive.ne', one_mul]

private theorem bounded_error_some_final_coefficient {cFour cEight : ℝ} (fourOne : 1 ≤ cFour)
    (order : cFour ≤ cEight) :
    (((cEight ^ (100 : ℕ)) ^ (100 : ℕ)) ^ (100 : ℕ))⁻¹ ≤ cFour⁻¹ * cEight⁻¹ := by
  have fourPositive : 0 < cFour := zero_lt_one.trans_le fourOne
  have eightPositive : 0 < cEight := fourPositive.trans_le order
  have eightOne : 1 ≤ cEight := fourOne.trans order
  have nineOne : 1 ≤ cEight ^ (100 : ℕ) := one_le_pow₀ eightOne
  have tenOne : 1 ≤ (cEight ^ (100 : ℕ)) ^ (100 : ℕ) := one_le_pow₀ nineOne
  have square : cEight ^ (2 : ℕ) ≤ cEight ^ (100 : ℕ) := pow_le_pow_right₀ eightOne (by norm_num)
  have next : cEight ^ (100 : ℕ) ≤ (cEight ^ (100 : ℕ)) ^ (100 : ℕ) := le_self_pow₀ nineOne (by norm_num)
  have last : (cEight ^ (100 : ℕ)) ^ (100 : ℕ) ≤ ((cEight ^ (100 : ℕ)) ^ (100 : ℕ)) ^ (100 : ℕ) := le_self_pow₀ tenOne (by norm_num)
  have product : cFour * cEight ≤ ((cEight ^ (100 : ℕ)) ^ (100 : ℕ)) ^ (100 : ℕ) := by
    have weighted := mul_le_mul_of_nonneg_right order eightPositive.le
    nlinarith [square.trans (next.trans last)]
  have inverse := inv_anti₀ (mul_pos fourPositive eightPositive) product
  simpa only [mul_inv_rev, mul_comm] using inverse

/-- In the actual weak branch the SAME complete N tally satisfies the
printed (12.11) with the original pre-deletion molecule's rho, using only
the genuine density theorem and original power choices for constants. -/
private theorem bounded_error_some_option2_actual_half_original_gain
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (clauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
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
    (choice : q1213OriginalHalfLower upper) (seven : 2 ≤ K.cSeven)
    (reduction : q1213OriginalReduction M K)
    (constants : b1213ConstantRelations K (q1213BoundaryIndex upper.boundary + 1)
      upper.thinIndex choice.exponent parameters.recollisionCap)
    (lower : ThinLayer N.data.layers.bounds) (selected : choice.zetaD = some lower)
    (regular : N.data.incidence.IsRegular) (noTwo : N.data.incidence.NoTwoOvSegments) (full : N.data.IsFull)
    (Y : Finset N.data.incidence.Atom) (yMiddle : Y ⊆ R.atomsThinIoo lower upper.zetaU)
    (forest : N.data.incidence.IsForestIn N.wellFormed.linePathWellFormed.bondOrientation (R.atomsAtThin lower)) :
    ∃ T : N.data.incidence.proposition1217Tally,
      T.start = Finset.univ ∧ T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      (T.fourCount : ℝ) ≤ 100 * K.cFive⁻¹ * (choice.rhoThird : ℝ) +
        (N.data.incidence.definition1214LayerG N.wellFormed.linePathWellFormed.bondOrientation
          R lower upper.zetaU Y : ℝ) ∧
      (∀ sa ∈ T.steps, N.data.incidence.PieceIsTwo sa.1 sa.2 ∨
        N.data.incidence.PieceIsThree sa.1 sa.2 ∨ N.data.incidence.PieceIsFour sa.1 sa.2 ∨
        N.data.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      q1215SingletonsOn N.data.incidence T.steps
        (N.data.incidence.definition1214LayerV N.wellFormed.linePathWellFormed.bondOrientation
          R lower upper.zetaU Y) ∧
      (∀ (d : ℕ) (D : N.data.incidence.SplittingData d) (cTwo cThree cFour cEight : ℝ),
        cThree = cTwo ^ (100 : ℕ) → cFour = cThree ^ (100 : ℕ) → K.cFive = cFour ^ (100 : ℕ) →
        max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ (3 : ℕ) / 512)) ≤ cTwo →
        K.cFive ≤ cEight →
        4 * K.cSeven ^ q1213BoundaryIndex upper.boundary * K.cSix ^ upper.thinIndex * K.cFive ^ choice.exponent ≤ cEight →
        (N.data.incidence.definition1214LayerG N.wellFormed.linePathWellFormed.bondOrientation
          R lower upper.zetaU Y : ℝ) ≤ cThree⁻¹ * (choice.rhoThird : ℝ) →
        cTwo⁻¹ * (choice.rhoThird : ℝ) ≤
          (N.data.incidence.definition1216WeakDegeneracyCount D
            (N.data.incidence.definition1214LayerV N.wellFormed.linePathWellFormed.bondOrientation
              R lower upper.zetaU Y) : ℝ) →
        proposition1217Equation1226 d
          (T.goodCount (q1217_actual_tally_splittingData D T)) T.fourCount cFour (choice.rhoThird : ℝ) ∧
        proposition1217Equation1211 d
          (T.goodCount (q1217_actual_tally_splittingData D T)) T.fourCount
          (((cEight ^ (100 : ℕ)) ^ (100 : ℕ)) ^ (100 : ℕ))
          (M.definition71Rho : ℝ)) := by
  obtain ⟨T, start, noB, no44, _stronger, four, shapes, region⟩ :=
    bounded_error_some_option2_actual_half_singleton_tally_numeric M N clauseB sourceForests trace chosen budget R empty cap
      parent closed positive zero upper choice seven reduction constants lower selected regular noTwo full Y yMiddle forest
  refine ⟨T, start, noB, no44, four, shapes, region, ?_⟩
  intro d D cTwo cThree cFour cEight threePower fourPower fivePower large eightOrder scale smallG weak
  let actual := q1217_actual_tally_splittingData D T
  have count := q1217_actual_tally_original_weak_count N.wellFormed.linePathWellFormed
    N.wellFormed.parentAcyclic N.wellFormed.atomsHaveTwoTopPorts N.wellFormed.atomsHaveTwoBottomPorts
    D T _ (by rw [start]; exact Finset.subset_univ _) region
  have countReal : (N.data.incidence.definition1216WeakDegeneracyCount D
      (N.data.incidence.definition1214LayerV N.wellFormed.linePathWellFormed.bondOrientation
        R lower upper.zetaU Y) : ℝ) ≤ 2 * (T.goodCount actual : ℝ) := by exact_mod_cast count
  have good : cTwo⁻¹ * (choice.rhoThird : ℝ) / 2 ≤ (T.goodCount actual : ℝ) := by linarith
  have fourBound : (T.fourCount : ℝ) ≤
      (cThree⁻¹ + 100 * K.cFive⁻¹) * (choice.rhoThird : ℝ) := by nlinarith
  have coefficient : cFour⁻¹ ≤ upsilon d / 4 * cTwo⁻¹ -
      (d : ℝ) * (cThree⁻¹ + 100 * K.cFive⁻¹) := by
    rw [fivePower, fourPower, threePower]
    exact q1217_option2_constants_original_powers d large
  have paid := mul_le_mul_of_nonneg_right coefficient (Nat.cast_nonneg choice.rhoThird)
  have goodGain := mul_le_mul_of_nonneg_left good (show 0 ≤ upsilon d / 2 by
    exact div_nonneg (upsilon_pos d).le (by norm_num))
  have fourCost := mul_le_mul_of_nonneg_left fourBound (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have localGain : proposition1217Equation1226 d (T.goodCount actual) T.fourCount cFour
      (choice.rhoThird : ℝ) := by
    change cFour⁻¹ * (choice.rhoThird : ℝ) ≤ proposition1217Gain d (T.goodCount actual) T.fourCount
    unfold proposition1217Gain
    nlinarith
  refine ⟨localGain, ?_⟩
  have density := bounded_error_some_actual_half_original_density M N sourceForests trace R K upper choice
    constants.two_le_cSix cEight scale
  have one : 1 ≤ cTwo := le_trans (by norm_num) ((le_max_left _ _).trans large)
  have fourOne : 1 ≤ cFour := by
    rw [fourPower, threePower]
    exact one_le_pow₀ (one_le_pow₀ one)
  have fiveOrder : cFour ≤ K.cFive := by
    rw [fivePower]
    exact le_self_pow₀ fourOne (by norm_num)
  have coefficient := bounded_error_some_final_coefficient fourOne (fiveOrder.trans eightOrder)
  have weighted := mul_le_mul_of_nonneg_right coefficient
    (Nat.cast_nonneg (M.definition71Rho) :
      (0 : ℝ) ≤ (M.definition71Rho : ℝ))
  have retained := mul_le_mul_of_nonneg_left density (inv_nonneg.mpr (zero_le_one.trans fourOne))
  change _ ≤ proposition1217Gain d _ _
  change cFour⁻¹ * (choice.rhoThird : ℝ) ≤ proposition1217Gain d _ _ at localGain
  apply le_trans ?_ (retained.trans localGain)
  simpa only [mul_assoc] using weighted


/-- The genuine bounded-error SOME-lower weak source chooses ONE complete
original tally before every physical dimension, datum and contact state.
The same prefix, lower forest, V-singleton law, Four cost, physical readers
and conditional weak gain are retained. This is a source packet; it does
not assert a uniform witness on an arbitrary physical cell. -/
theorem q1217_actual_some_weak_uniform_physical_source_of_source_clauses_with_budget_layers
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (lowestSource : M.data.layers.bounds.ellLo = 1)
    (clauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (one : AtomLayer M.data.layers.bounds)
    (budgetLayers : Finset (AtomLayer M.data.layers.bounds)) (trace : ODeletionPrefix M.data N.data)
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ budgetLayers,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom : N.data.incidence.Atom, R.index atom ≤ parameters.recollisionCap + 1)
    (ordered : ∀ first second : N.data.incidence.Atom, N.data.incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first))
    (forests : ∀ layer : AtomLayer M.data.layers.bounds, layer ∈ (Finset.univ.filter
        (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)) → ∀ k : ℕ,
      N.data.incidence.IsForestIn N.wellFormed.bondOrientation
        (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩))
    (zero : ∀ layer : AtomLayer M.data.layers.bounds,
      N.data.incidence.tr129BondClosedIn (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))
          (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ∧
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
        N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)))
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower sel)
    (sameCutoff : sel.layerOne = AtomLayer.cast trace.bounds_eq one)
    (regular : N.data.incidence.IsRegular) (noTwo : N.data.incidence.NoTwoOvSegments)
    (full : N.data.IsFull)
    (reduction : q1213OriginalReduction M K) (L : ℕ)
    (layerCap : M.data.layers.bounds.ellHi ≤ L) :
    ∀ lowerLayer : ThinLayer N.data.layers.bounds, lower.zetaD = some lowerLayer →
    ∀ (_six : 2 ≤ K.cSix)
      (_fiveThin : 10 * ((L * (parameters.recollisionCap + 2) : ℕ) : ℝ) ≤ K.cFive)
      (_sixGrowth : 10 * K.cFive ^ (L * (parameters.recollisionCap + 2) + 1) + 1 ≤ K.cSix)
      (_sevenGrowth : 2 * K.cSix ^ (parameters.recollisionCap + 1) *
        K.cFive ^ (L * (parameters.recollisionCap + 2) + 1) ≤ K.cSeven)
      (_hierarchy : (3 * (parameters.recollisionCap : ℝ) + 14) * K.cFive ≤ K.cSix)
      (cEight : ℝ),
      K.cFive ≤ cEight →
      4 * K.cSeven ^ L * K.cSix ^ (parameters.recollisionCap + 1) *
        K.cFive ^ (L * (parameters.recollisionCap + 2)) ≤ cEight →
      K.cTen = (cEight ^ (100 : ℕ)) ^ (100 : ℕ) →
      K.cTwelve = (((cEight ^ (100 : ℕ)) ^ (100 : ℕ)) ^ (100 : ℕ)) ^ (100 : ℕ) →
    let Y := proposition1213Y R N.wellFormed.bondOrientation (q1213BoundaryLines N sel.boundary)
      sel.lineSet (some lowerLayer) sel.zetaU
    let V := N.data.incidence.definition1214LayerV N.wellFormed.bondOrientation
      R lowerLayer sel.zetaU Y
    let G := N.data.incidence.definition1214LayerG N.wellFormed.bondOrientation
      R lowerLayer sel.zetaU Y
    ∃ T : N.data.incidence.proposition1217Tally,
      T.start = Finset.univ ∧ T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      (T.fourCount : ℝ) ≤ 100 * K.cFive⁻¹ * (lower.rhoThird : ℝ) + (G : ℝ) ∧
      (∀ sa : Finset N.data.incidence.Atom × Finset N.data.incidence.Atom, sa ∈ T.steps →
        N.data.incidence.PieceIsTwo sa.1 sa.2 ∨ N.data.incidence.PieceIsThree sa.1 sa.2 ∨
        N.data.incidence.PieceIsFour sa.1 sa.2 ∨ N.data.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      q1215SingletonsOn N.data.incidence T.steps V ∧
      (∀ (d : ℕ) (originalD : M.data.incidence.SplittingData d)
      (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily),
      (∀ atom : M.data.incidence.Atom,
        ((fun edge => (originalD.x edge, originalD.v edge)), originalD.t) ∈
          (presentations atom).definition73RegularContactStateSet originalD.eps) →
    ∀ cTwo cThree cFour : ℝ,
      cThree = cTwo ^ (100 : ℕ) → cFour = cThree ^ (100 : ℕ) →
      K.cFive = cFour ^ (100 : ℕ) →
      max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ (3 : ℕ) / 512)) ≤ cTwo →
    let D := q1218_actual_prefix_splittingData trace originalD
    (G : ℝ) ≤ cThree⁻¹ * (lower.rhoThird : ℝ) →
    cTwo⁻¹ * (lower.rhoThird : ℝ) ≤
      (N.data.incidence.definition1216WeakDegeneracyCount D V : ℝ) →
      let actual := q1217_actual_prefix_tally_splittingData trace originalD T
      actual.eps = originalD.eps ∧
      (∀ atom : N.data.incidence.Atom, actual.t atom = originalD.t (trace.retainedAtomEmbedding atom)) ∧
      (∀ atom : N.data.incidence.Atom, actual.layer atom = originalD.layer (trace.retainedAtomEmbedding atom)) ∧
      (∀ edge : M.data.incidence.Edge,
        (actual.x (trace.edgeMap edge), actual.v (trace.edgeMap edge)) = (originalD.x edge, originalD.v edge)) ∧
      (∀ port : N.data.incidence.Port,
        (actual.x (N.data.incidence.portEdge port), actual.v (N.data.incidence.portEdge port)) =
        (originalD.x (M.data.incidence.portEdge (q1218_actual_prefix_portEmbedding trace port)),
          originalD.v (M.data.incidence.portEdge (q1218_actual_prefix_portEmbedding trace port)))) ∧
      (∀ e f : N.data.incidence.BottomEnd, actual.initialLink e.val f.val ↔
        originalD.initialLink ((q1218_actual_prefix_bottomEndEquiv trace).symm e).val
          ((q1218_actual_prefix_bottomEndEquiv trace).symm f).val) ∧
      (∀ A B : Finset N.data.incidence.Atom, actual.precedesCut A B ↔
        N.data.incidence.CutPrecedes (q1217StepsCutTree N.data.incidence T.steps) A B) ∧
      (∀ sa : Finset N.data.incidence.Atom × Finset N.data.incidence.Atom, sa ∈ T.steps →
        ∀ port : N.data.incidence.Port, actual.freeEndOrBondIn sa.2 port ↔
          N.data.incidence.portAtom port ∈ sa.2 ∧
          (N.data.incidence.piecePortForm sa.1 sa.2 port = .bond ∨
            N.data.incidence.piecePortForm sa.1 sa.2 port = .nonemptyEnd .free)) ∧
      N.data.incidence.definition1216WeakDegeneracyCount D V ≤ 2 * T.goodCount actual ∧
      proposition1217Equation1226 d (T.goodCount actual) T.fourCount cFour (lower.rhoThird : ℝ) ∧
      proposition1217Equation1211 d (T.goodCount actual) T.fourCount
        (((cEight ^ (100 : ℕ)) ^ (100 : ℕ)) ^ (100 : ℕ)) (M.definition71Rho : ℝ) ∧
      (∀ (W : Type) (restriction : Set W),
        let tree := OperationTree.ofCuts N.data.incidence W (T.steps.map Prod.snd) 0
        let branch := OperationTree.branchOfCuts N.data.incidence W (T.steps.map Prod.snd) 0
        let state : OperationTree.State N.data.incidence W :=
          ⟨CutMolecule.optional (CutComponent.remainderOf N.data.incidence Finset.univ), restriction⟩
        tree.IsCuttingSequence ∧ tree.subCases = 1 ∧ branch.Legal state ∧
          branch.run state = ⟨q1217TallyComponents T, restriction⟩)) := by
  intro lowerLayer selected six fiveThin sixGrowth sevenGrowth hierarchy cEight
    eightOrder scale tenPower twelvePower Y V G
  let chosen := Finset.univ.filter (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)
  have lowest : N.data.layers.bounds.ellLo = 1 := trace.bounds_eq ▸ lowestSource
  have currentCap : N.data.layers.bounds.ellHi ≤ L := by rwa [← trace.bounds_eq]
  obtain ⟨numericConstants, _otherConstants⟩ := q1213_half_uniform_original_constants lowest L currentCap
    sel lower six fiveThin sixGrowth sevenGrowth hierarchy cEight eightOrder scale tenPower twelvePower
  have actualScale := (q1213_half_scale_uniform lowest L currentCap sel lower).trans scale
  have lowerOrder : lowerLayer.layer.val ≤ sel.layerOne.val := by
    have order := lower.below lowerLayer selected
    change lowerLayer.layer.val < sel.layerOne.val ∨
      (lowerLayer.layer.val = sel.layerOne.val ∧ lowerLayer.index < sel.thinIndex) at order
    omega
  let originalLayer := AtomLayer.cast trace.bounds_eq.symm lowerLayer.layer
  have selectedLayer : originalLayer ∈ chosen := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa only [originalLayer, sameCutoff, AtomLayer.val_cast] using lowerOrder
  have sameLayer : AtomLayer.cast trace.bounds_eq originalLayer = lowerLayer.layer := by
    apply Subtype.ext
    simp only [originalLayer, AtomLayer.val_cast]
  have forestLower : N.data.incidence.IsForestIn N.wellFormed.linePathWellFormed.bondOrientation
      (R.atomsAtThin lowerLayer) := by
    have result := forests originalLayer selectedLayer lowerLayer.index
    rw [sameLayer] at result
    exact result
  have zeroClosed : ∀ layer : AtomLayer N.data.layers.bounds,
      N.data.incidence.tr129ZeroThinLayerClosed R layer := by
    intro layer
    have same : AtomLayer.cast trace.bounds_eq (AtomLayer.cast trace.bounds_eq.symm layer) = layer := by
      apply Subtype.ext
      simp only [AtomLayer.val_cast]
    have result := (zero (AtomLayer.cast trace.bounds_eq.symm layer)).1
    rw [same] at result
    exact result
  have yMiddle : Y ⊆ R.atomsThinIoo lowerLayer sel.zetaU :=
    proposition1213Y_subset R N.wellFormed.bondOrientation
      (q1213BoundaryLines N sel.boundary) sel.lineSet (some lowerLayer) sel.zetaU
  have seven : 2 ≤ K.cSeven := by
    have sixOne : 1 ≤ K.cSix ^ (parameters.recollisionCap + 1) :=
      one_le_pow₀ K.one_le_cSix
    have fiveOne : 1 ≤ K.cFive ^ (L * (parameters.recollisionCap + 2) + 1) :=
      one_le_pow₀ K.one_le_cFive
    have productOne : 1 ≤ K.cSix ^ (parameters.recollisionCap + 1) *
        K.cFive ^ (L * (parameters.recollisionCap + 2) + 1) := by
      calc
        1 = 1 * 1 := by norm_num
        _ ≤ K.cSix ^ (parameters.recollisionCap + 1) *
            K.cFive ^ (L * (parameters.recollisionCap + 2) + 1) :=
          mul_le_mul sixOne fiveOne (by norm_num) (zero_le_one.trans sixOne)
    nlinarith only [sevenGrowth, productOne]
  obtain ⟨T, start, noB, no44, four, shapes, singletons, tallyGain⟩ :=
    bounded_error_some_option2_actual_half_original_gain M N clauseB sourceForests trace budgetLayers budget
      R empty cap ordered zeroClosed positive (fun layer => (zero layer).2) sel lower
      seven reduction numericConstants lowerLayer selected regular noTwo full Y yMiddle forestLower
  refine ⟨T, start, noB, no44, four, shapes, singletons, ?_⟩
  intro d originalD presentations contact cTwo cThree cFour
    threePower fourPower fivePower large D smallG weak
  obtain ⟨localGain, fullGain⟩ := tallyGain d D cTwo cThree cFour cEight
    threePower fourPower fivePower large eightOrder actualScale smallG weak
  have weakCount := q1217_actual_tally_original_weak_count N.wellFormed.linePathWellFormed
    N.wellFormed.parentAcyclic N.wellFormed.atomsHaveTwoTopPorts N.wellFormed.atomsHaveTwoBottomPorts
    D T V (by rw [start]; exact Finset.subset_univ _) singletons
  obtain ⟨eps, clocks, layers, links, order, ports⟩ := q1217_actual_prefix_tally_readers trace originalD T
  obtain ⟨phase, portPhase⟩ := q1217_actual_prefix_tally_phase trace originalD T presentations contact
  refine ⟨eps, clocks, layers, phase, portPhase,
    links, order, ports, weakCount, localGain, fullGain, ?_⟩
  intro W restriction
  simpa only [start] using q1217_actual_tally_operation W T restriction


/-- The original filtered-budget entry projects the same execution core once. -/
theorem q1217_actual_some_weak_uniform_physical_source_of_source_clauses
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (lowestSource : M.data.layers.bounds.ellLo = 1)
    (clauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (one : AtomLayer M.data.layers.bounds) (trace : ODeletionPrefix M.data N.data)
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ (Finset.univ.filter
        (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)),
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom : N.data.incidence.Atom, R.index atom ≤ parameters.recollisionCap + 1)
    (ordered : ∀ first second : N.data.incidence.Atom, N.data.incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first))
    (forests : ∀ layer : AtomLayer M.data.layers.bounds, layer ∈ (Finset.univ.filter
        (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)) → ∀ k : ℕ,
      N.data.incidence.IsForestIn N.wellFormed.bondOrientation
        (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩))
    (zero : ∀ layer : AtomLayer M.data.layers.bounds,
      N.data.incidence.tr129BondClosedIn (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))
          (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ∧
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
        N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)))
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower sel)
    (sameCutoff : sel.layerOne = AtomLayer.cast trace.bounds_eq one)
    (regular : N.data.incidence.IsRegular) (noTwo : N.data.incidence.NoTwoOvSegments)
    (full : N.data.IsFull)
    (reduction : q1213OriginalReduction M K) (L : ℕ)
    (layerCap : M.data.layers.bounds.ellHi ≤ L) :
    ∀ lowerLayer : ThinLayer N.data.layers.bounds, lower.zetaD = some lowerLayer →
    ∀ (_six : 2 ≤ K.cSix)
      (_fiveThin : 10 * ((L * (parameters.recollisionCap + 2) : ℕ) : ℝ) ≤ K.cFive)
      (_sixGrowth : 10 * K.cFive ^ (L * (parameters.recollisionCap + 2) + 1) + 1 ≤ K.cSix)
      (_sevenGrowth : 2 * K.cSix ^ (parameters.recollisionCap + 1) *
        K.cFive ^ (L * (parameters.recollisionCap + 2) + 1) ≤ K.cSeven)
      (_hierarchy : (3 * (parameters.recollisionCap : ℝ) + 14) * K.cFive ≤ K.cSix)
      (cEight : ℝ),
      K.cFive ≤ cEight →
      4 * K.cSeven ^ L * K.cSix ^ (parameters.recollisionCap + 1) *
        K.cFive ^ (L * (parameters.recollisionCap + 2)) ≤ cEight →
      K.cTen = (cEight ^ (100 : ℕ)) ^ (100 : ℕ) →
      K.cTwelve = (((cEight ^ (100 : ℕ)) ^ (100 : ℕ)) ^ (100 : ℕ)) ^ (100 : ℕ) →
    let Y := proposition1213Y R N.wellFormed.bondOrientation (q1213BoundaryLines N sel.boundary)
      sel.lineSet (some lowerLayer) sel.zetaU
    let V := N.data.incidence.definition1214LayerV N.wellFormed.bondOrientation
      R lowerLayer sel.zetaU Y
    let G := N.data.incidence.definition1214LayerG N.wellFormed.bondOrientation
      R lowerLayer sel.zetaU Y
    ∃ T : N.data.incidence.proposition1217Tally,
      T.start = Finset.univ ∧ T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      (T.fourCount : ℝ) ≤ 100 * K.cFive⁻¹ * (lower.rhoThird : ℝ) + (G : ℝ) ∧
      (∀ sa : Finset N.data.incidence.Atom × Finset N.data.incidence.Atom, sa ∈ T.steps →
        N.data.incidence.PieceIsTwo sa.1 sa.2 ∨ N.data.incidence.PieceIsThree sa.1 sa.2 ∨
        N.data.incidence.PieceIsFour sa.1 sa.2 ∨ N.data.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      q1215SingletonsOn N.data.incidence T.steps V ∧
      (∀ (d : ℕ) (originalD : M.data.incidence.SplittingData d)
      (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily),
      (∀ atom : M.data.incidence.Atom,
        ((fun edge => (originalD.x edge, originalD.v edge)), originalD.t) ∈
          (presentations atom).definition73RegularContactStateSet originalD.eps) →
    ∀ cTwo cThree cFour : ℝ,
      cThree = cTwo ^ (100 : ℕ) → cFour = cThree ^ (100 : ℕ) →
      K.cFive = cFour ^ (100 : ℕ) →
      max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ (3 : ℕ) / 512)) ≤ cTwo →
    let D := q1218_actual_prefix_splittingData trace originalD
    (G : ℝ) ≤ cThree⁻¹ * (lower.rhoThird : ℝ) →
    cTwo⁻¹ * (lower.rhoThird : ℝ) ≤
      (N.data.incidence.definition1216WeakDegeneracyCount D V : ℝ) →
      let actual := q1217_actual_prefix_tally_splittingData trace originalD T
      actual.eps = originalD.eps ∧
      (∀ atom : N.data.incidence.Atom, actual.t atom = originalD.t (trace.retainedAtomEmbedding atom)) ∧
      (∀ atom : N.data.incidence.Atom, actual.layer atom = originalD.layer (trace.retainedAtomEmbedding atom)) ∧
      (∀ edge : M.data.incidence.Edge,
        (actual.x (trace.edgeMap edge), actual.v (trace.edgeMap edge)) = (originalD.x edge, originalD.v edge)) ∧
      (∀ port : N.data.incidence.Port,
        (actual.x (N.data.incidence.portEdge port), actual.v (N.data.incidence.portEdge port)) =
        (originalD.x (M.data.incidence.portEdge (q1218_actual_prefix_portEmbedding trace port)),
          originalD.v (M.data.incidence.portEdge (q1218_actual_prefix_portEmbedding trace port)))) ∧
      (∀ e f : N.data.incidence.BottomEnd, actual.initialLink e.val f.val ↔
        originalD.initialLink ((q1218_actual_prefix_bottomEndEquiv trace).symm e).val
          ((q1218_actual_prefix_bottomEndEquiv trace).symm f).val) ∧
      (∀ A B : Finset N.data.incidence.Atom, actual.precedesCut A B ↔
        N.data.incidence.CutPrecedes (q1217StepsCutTree N.data.incidence T.steps) A B) ∧
      (∀ sa : Finset N.data.incidence.Atom × Finset N.data.incidence.Atom, sa ∈ T.steps →
        ∀ port : N.data.incidence.Port, actual.freeEndOrBondIn sa.2 port ↔
          N.data.incidence.portAtom port ∈ sa.2 ∧
          (N.data.incidence.piecePortForm sa.1 sa.2 port = .bond ∨
            N.data.incidence.piecePortForm sa.1 sa.2 port = .nonemptyEnd .free)) ∧
      N.data.incidence.definition1216WeakDegeneracyCount D V ≤ 2 * T.goodCount actual ∧
      proposition1217Equation1226 d (T.goodCount actual) T.fourCount cFour (lower.rhoThird : ℝ) ∧
      proposition1217Equation1211 d (T.goodCount actual) T.fourCount
        (((cEight ^ (100 : ℕ)) ^ (100 : ℕ)) ^ (100 : ℕ)) (M.definition71Rho : ℝ) ∧
      (∀ (W : Type) (restriction : Set W),
        let tree := OperationTree.ofCuts N.data.incidence W (T.steps.map Prod.snd) 0
        let branch := OperationTree.branchOfCuts N.data.incidence W (T.steps.map Prod.snd) 0
        let state : OperationTree.State N.data.incidence W :=
          ⟨CutMolecule.optional (CutComponent.remainderOf N.data.incidence Finset.univ), restriction⟩
        tree.IsCuttingSequence ∧ tree.subCases = 1 ∧ branch.Legal state ∧
          branch.run state = ⟨q1217TallyComponents T, restriction⟩)) := by
  exact q1217_actual_some_weak_uniform_physical_source_of_source_clauses_with_budget_layers (parameters := parameters) M N lowestSource clauseB sourceForests
    one (Finset.univ.filter (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val))
    trace budget R empty cap ordered forests zero positive (K := K) sel lower sameCutoff
    regular noTwo full reduction L layerCap

/-- Legacy bounded-error uniform entry projects the same natural-source algorithm once. -/
theorem q1217_initialGain_bounded_error_some_weak_uniform_physical_source
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFErrorRepresentativeBounded parameters)
    (one : AtomLayer M.data.layers.bounds) (trace : ODeletionPrefix M.data N.data)
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ (Finset.univ.filter
        (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)),
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom : N.data.incidence.Atom, R.index atom ≤ parameters.recollisionCap + 1)
    (ordered : ∀ first second : N.data.incidence.Atom, N.data.incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first))
    (forests : ∀ layer : AtomLayer M.data.layers.bounds, layer ∈ (Finset.univ.filter
        (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)) → ∀ k : ℕ,
      N.data.incidence.IsForestIn N.wellFormed.bondOrientation
        (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩))
    (zero : ∀ layer : AtomLayer M.data.layers.bounds,
      N.data.incidence.tr129BondClosedIn (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))
          (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ∧
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
        N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)))
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower sel)
    (sameCutoff : sel.layerOne = AtomLayer.cast trace.bounds_eq one)
    (regular : N.data.incidence.IsRegular) (noTwo : N.data.incidence.NoTwoOvSegments)
    (full : N.data.IsFull)
    (reduction : q1213OriginalReduction M K) (L : ℕ)
    (layerCap : M.data.layers.bounds.ellHi ≤ L) :
    ∀ lowerLayer : ThinLayer N.data.layers.bounds, lower.zetaD = some lowerLayer →
    ∀ (_six : 2 ≤ K.cSix)
      (_fiveThin : 10 * ((L * (parameters.recollisionCap + 2) : ℕ) : ℝ) ≤ K.cFive)
      (_sixGrowth : 10 * K.cFive ^ (L * (parameters.recollisionCap + 2) + 1) + 1 ≤ K.cSix)
      (_sevenGrowth : 2 * K.cSix ^ (parameters.recollisionCap + 1) *
        K.cFive ^ (L * (parameters.recollisionCap + 2) + 1) ≤ K.cSeven)
      (_hierarchy : (3 * (parameters.recollisionCap : ℝ) + 14) * K.cFive ≤ K.cSix)
      (cEight : ℝ),
      K.cFive ≤ cEight →
      4 * K.cSeven ^ L * K.cSix ^ (parameters.recollisionCap + 1) *
        K.cFive ^ (L * (parameters.recollisionCap + 2)) ≤ cEight →
      K.cTen = (cEight ^ (100 : ℕ)) ^ (100 : ℕ) →
      K.cTwelve = (((cEight ^ (100 : ℕ)) ^ (100 : ℕ)) ^ (100 : ℕ)) ^ (100 : ℕ) →
    let Y := proposition1213Y R N.wellFormed.bondOrientation (q1213BoundaryLines N sel.boundary)
      sel.lineSet (some lowerLayer) sel.zetaU
    let V := N.data.incidence.definition1214LayerV N.wellFormed.bondOrientation
      R lowerLayer sel.zetaU Y
    let G := N.data.incidence.definition1214LayerG N.wellFormed.bondOrientation
      R lowerLayer sel.zetaU Y
    ∃ T : N.data.incidence.proposition1217Tally,
      T.start = Finset.univ ∧ T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      (T.fourCount : ℝ) ≤ 100 * K.cFive⁻¹ * (lower.rhoThird : ℝ) + (G : ℝ) ∧
      (∀ sa : Finset N.data.incidence.Atom × Finset N.data.incidence.Atom, sa ∈ T.steps →
        N.data.incidence.PieceIsTwo sa.1 sa.2 ∨ N.data.incidence.PieceIsThree sa.1 sa.2 ∨
        N.data.incidence.PieceIsFour sa.1 sa.2 ∨ N.data.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      q1215SingletonsOn N.data.incidence T.steps V ∧
      (∀ (d : ℕ) (originalD : M.data.incidence.SplittingData d)
      (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily),
      (∀ atom : M.data.incidence.Atom,
        ((fun edge => (originalD.x edge, originalD.v edge)), originalD.t) ∈
          (presentations atom).definition73RegularContactStateSet originalD.eps) →
    ∀ cTwo cThree cFour : ℝ,
      cThree = cTwo ^ (100 : ℕ) → cFour = cThree ^ (100 : ℕ) →
      K.cFive = cFour ^ (100 : ℕ) →
      max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ (3 : ℕ) / 512)) ≤ cTwo →
    let D := q1218_actual_prefix_splittingData trace originalD
    (G : ℝ) ≤ cThree⁻¹ * (lower.rhoThird : ℝ) →
    cTwo⁻¹ * (lower.rhoThird : ℝ) ≤
      (N.data.incidence.definition1216WeakDegeneracyCount D V : ℝ) →
      let actual := q1217_actual_prefix_tally_splittingData trace originalD T
      actual.eps = originalD.eps ∧
      (∀ atom : N.data.incidence.Atom, actual.t atom = originalD.t (trace.retainedAtomEmbedding atom)) ∧
      (∀ atom : N.data.incidence.Atom, actual.layer atom = originalD.layer (trace.retainedAtomEmbedding atom)) ∧
      (∀ edge : M.data.incidence.Edge,
        (actual.x (trace.edgeMap edge), actual.v (trace.edgeMap edge)) = (originalD.x edge, originalD.v edge)) ∧
      (∀ port : N.data.incidence.Port,
        (actual.x (N.data.incidence.portEdge port), actual.v (N.data.incidence.portEdge port)) =
        (originalD.x (M.data.incidence.portEdge (q1218_actual_prefix_portEmbedding trace port)),
          originalD.v (M.data.incidence.portEdge (q1218_actual_prefix_portEmbedding trace port)))) ∧
      (∀ e f : N.data.incidence.BottomEnd, actual.initialLink e.val f.val ↔
        originalD.initialLink ((q1218_actual_prefix_bottomEndEquiv trace).symm e).val
          ((q1218_actual_prefix_bottomEndEquiv trace).symm f).val) ∧
      (∀ A B : Finset N.data.incidence.Atom, actual.precedesCut A B ↔
        N.data.incidence.CutPrecedes (q1217StepsCutTree N.data.incidence T.steps) A B) ∧
      (∀ sa : Finset N.data.incidence.Atom × Finset N.data.incidence.Atom, sa ∈ T.steps →
        ∀ port : N.data.incidence.Port, actual.freeEndOrBondIn sa.2 port ↔
          N.data.incidence.portAtom port ∈ sa.2 ∧
          (N.data.incidence.piecePortForm sa.1 sa.2 port = .bond ∨
            N.data.incidence.piecePortForm sa.1 sa.2 port = .nonemptyEnd .free)) ∧
      N.data.incidence.definition1216WeakDegeneracyCount D V ≤ 2 * T.goodCount actual ∧
      proposition1217Equation1226 d (T.goodCount actual) T.fourCount cFour (lower.rhoThird : ℝ) ∧
      proposition1217Equation1211 d (T.goodCount actual) T.fourCount
        (((cEight ^ (100 : ℕ)) ^ (100 : ℕ)) ^ (100 : ℕ)) (M.definition71Rho : ℝ) ∧
      (∀ (W : Type) (restriction : Set W),
        let tree := OperationTree.ofCuts N.data.incidence W (T.steps.map Prod.snd) 0
        let branch := OperationTree.branchOfCuts N.data.incidence W (T.steps.map Prod.snd) 0
        let state : OperationTree.State N.data.incidence W :=
          ⟨CutMolecule.optional (CutComponent.remainderOf N.data.incidence Finset.univ), restriction⟩
        tree.IsCuttingSequence ∧ tree.subCases = 1 ∧ branch.Legal state ∧
          branch.run state = ⟨q1217TallyComponents T, restriction⟩)) := by
  exact q1217_actual_some_weak_uniform_physical_source_of_source_clauses M N member.1.1
    (fun layer => member.1.2.2.2.2.2.1 layer)
    (fun layer => member.1.2.2.2.2.2.2.1.1 layer) one trace budget R empty cap ordered
    forests zero positive sel lower sameCutoff regular noTwo full reduction L layerCap


/-- Literal count projection for the SAME supplied actual sparse-before-owner
execution; no source, physical point, tally or program is selected. -/
theorem q1215_actual_some_outer_cost_of_source_clauses
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (clauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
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
    {K : LayerSelectionConstants} (upper : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (choice : q1213OriginalHalfLower upper) (seven : 2 ≤ K.cSeven)
    (reduction : q1213OriginalReduction M K)
    (constants : b1213ConstantRelations K (q1213BoundaryIndex upper.boundary + 1)
      upper.thinIndex choice.exponent parameters.recollisionCap)
    (S : Finset N.data.incidence.Atom) :
    (N.data.incidence.bondComponentNumber (R.atomsThinIoi upper.zetaU) : ℝ) +
      ((Finset.univ.filter (fun component : N.data.incidence.BondComponent Finset.univ =>
        (∀ atom ∈ N.data.incidence.toyBondComponentAtoms Finset.univ component,
          N.data.incidence.degreeIn Finset.univ atom = 4) ∧
        N.data.incidence.toyBondComponentAtoms Finset.univ component ⊆ S)).card : ℝ) ≤
      20 * K.cFive⁻¹ * (choice.rhoThird : ℝ) := by
  exact bounded_error_some_outer_cost_bound M N clauseB sourceForests trace chosen budget R empty cap
    parent closed positive upper choice seven reduction constants S

/-- Preserve the original outer-component caller on the same sole natural
numeric kernel as the sparse-before-owner outer-cost reader. -/
theorem q1215_actual_some_outer_component_cost_of_source_clauses
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (clauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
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
    {K : LayerSelectionConstants} (upper : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (choice : q1213OriginalHalfLower upper) (seven : 2 ≤ K.cSeven)
    (reduction : q1213OriginalReduction M K)
    (constants : b1213ConstantRelations K (q1213BoundaryIndex upper.boundary + 1)
      upper.thinIndex choice.exponent parameters.recollisionCap)
    (S : Finset N.data.incidence.Atom) :
    (N.data.incidence.bondComponentNumber (R.atomsThinIoi upper.zetaU) : ℝ) +
      ((Finset.univ.filter (fun component : N.data.incidence.BondComponent Finset.univ =>
        (∀ atom ∈ N.data.incidence.toyBondComponentAtoms Finset.univ component,
          N.data.incidence.degreeIn Finset.univ atom = 4) ∧
        N.data.incidence.toyBondComponentAtoms Finset.univ component ⊆ S)).card : ℝ) ≤
      20 * K.cFive⁻¹ * (choice.rhoThird : ℝ) := by
  exact bounded_error_some_outer_cost_bound M N clauseB sourceForests trace chosen budget R empty cap
    parent closed positive upper choice seven reduction constants S



end
end Boltzmann.HardSphere
