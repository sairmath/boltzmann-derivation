module

public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorSomeWeakPhysicalSource
public import Boltzmann.Estimates.Prop1218ThinActualWholeGain
public import Boltzmann.Estimates.Prop1213OriginalHalfYForest
public import Boltzmann.Estimates.Prop1217ActualBoundaryWeakAlternative
public import Boltzmann.Estimates.Prop1217StartingPhysicalHistory
public import Boltzmann.Estimates.Prop1217ActualTallyOperation
public import Boltzmann.Molecule.Cutting.Prop133NativePairGain
public import Boltzmann.Molecule.Cutting.Prop133NativeFixedPairReplay
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorSomeNonweakPhysicalSource
public import Boltzmann.Estimates.Prop1213InitialGainActualFourBudgetSourceClauses
public import Boltzmann.Estimates.Prop1213InitialGainActualSourceSourceClauses
public import Boltzmann.Estimates.Prop1213InitialGainOriginalHalfUpperSourceClauses
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorSomeWeakPhysicalSourceSourceClauses

/-!
# Genuine bounded-error SOME-lower nonweak band

The SAME selected physical source and its literal free band produce ONE
complete tally. Real weak-seed exclusion proves its 33B pieces good;
33A pieces are retained as explicit good-or-33A credit. No Reduction 1,
all-33A-good convention, half-band identification, or final gain is assumed.
Only source B/C budgets are copied from the genuine bounded-error source.
The actual completed history and original phase/clock readers are retained.
The same tally also retains a structural alternative: the Proposition 13.3
branches retain their raw 33A gain, while the stages 1--6 branches retain
their independently proved Four budget. The cleanup cost is paid once.
Every actual 33B step additionally retains the original weak-seed exclusion
of all weak atoms and weak pairs on that literal piece at the SAME physical
datum. No nondegeneracy of a subsequently cut target is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private def bounded_error_nonweak_layerEquiv {source target : MoleculeData} (trace : ODeletionPrefix source target) :
    AtomLayer source.layers.bounds ≃ AtomLayer target.layers.bounds where
  toFun := AtomLayer.cast trace.bounds_eq
  invFun := AtomLayer.cast trace.bounds_eq.symm
  left_inv := by intro layer; apply Subtype.ext; simp only [AtomLayer.val_cast]
  right_inv := by intro layer; apply Subtype.ext; simp only [AtomLayer.val_cast]

private theorem bounded_error_nonweak_q1213_actual_selected_steps_le_total_recollisions
    (M N : LabeledMolecule)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (trace : ODeletionPrefix M.data N.data) (chosen : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer)) :
    trace.stepCount ≤ layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation := by
  classical
  rw [q1213_actual_prefix_total_recollisions_eq M N trace
    (fun layer => sourceForests layer)]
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

private theorem bounded_error_nonweak_q1213_actual_prefix_rooted_count_ge_original
    (M N : LabeledMolecule)
    (sourceClauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (trace : ODeletionPrefix M.data N.data) (layer : AtomLayer M.data.layers.bounds) :
    Nat.card (M.data.ExactLayerComponent layer) ≤
      (q1213RootedPhysicalComponents N.data (AtomLayer.cast trace.bounds_eq layer)).card := by
  classical
  let target := AtomLayer.cast trace.bounds_eq layer
  let collapse : {component // component ∈ q1213RootedPhysicalComponents N.data target} →
      M.data.ExactLayerComponent layer := fun component => q1213ActualComponentCollapse trace layer component.val
  have roots := (layerCut_componentsContainRoot_iff M layer).mpr
    (layerCut_componentsContainRoot_of_clauseB M layer (sourceClauseB layer))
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

private theorem bounded_error_nonweak_q1213_actual_prefix_unrooted_count_add_original_le
    (M N : LabeledMolecule)
    (sourceClauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (trace : ODeletionPrefix M.data N.data) (layer : AtomLayer M.data.layers.bounds) :
    (q1213UnrootedPhysicalComponents N.data (AtomLayer.cast trace.bounds_eq layer)).card +
        Nat.card (M.data.ExactLayerComponent layer) ≤
      Nat.card (N.data.ExactLayerComponent (AtomLayer.cast trace.bounds_eq layer)) := by
  classical
  have rooted := bounded_error_nonweak_q1213_actual_prefix_rooted_count_ge_original M N sourceClauseB trace layer
  have inside := Finset.card_le_card (Finset.subset_univ
    (q1213RootedPhysicalComponents N.data (AtomLayer.cast trace.bounds_eq layer)))
  simp only [q1213UnrootedPhysicalComponents, Finset.card_sdiff, Finset.inter_univ,
    Finset.card_univ, Nat.card_eq_fintype_card] at rooted inside ⊢
  omega

private theorem bounded_error_nonweak_q1213_actual_prefix_total_unrooted_le_steps
    (M N : LabeledMolecule)
    (sourceClauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (trace : ODeletionPrefix M.data N.data) :
    (∑ layer : AtomLayer N.data.layers.bounds,
      (q1213UnrootedPhysicalComponents N.data layer).card) ≤ trace.stepCount := by
  classical
  have summed := Finset.sum_le_sum (s := (Finset.univ : Finset (AtomLayer M.data.layers.bounds)))
    (fun layer _ => bounded_error_nonweak_q1213_actual_prefix_unrooted_count_add_original_le M N sourceClauseB trace layer)
  have bad : (∑ layer : AtomLayer M.data.layers.bounds,
      (q1213UnrootedPhysicalComponents N.data (AtomLayer.cast trace.bounds_eq layer)).card) =
      ∑ layer : AtomLayer N.data.layers.bounds, (q1213UnrootedPhysicalComponents N.data layer).card :=
    Fintype.sum_equiv (bounded_error_nonweak_layerEquiv trace) _ _ (fun _ => rfl)
  have all : (∑ layer : AtomLayer M.data.layers.bounds,
      Nat.card (N.data.ExactLayerComponent (AtomLayer.cast trace.bounds_eq layer))) =
      ∑ layer : AtomLayer N.data.layers.bounds, Nat.card (N.data.ExactLayerComponent layer) :=
    Fintype.sum_equiv (bounded_error_nonweak_layerEquiv trace) _ _ (fun _ => rfl)
  rw [Finset.sum_add_distrib, bad, all] at summed
  have growth := q1213_actual_prefix_total_complete_component_count M N trace
    (fun layer => sourceForests layer)
  omega

private theorem bounded_error_nonweak_q1213_actual_prefix_original_reduction
    (M N : LabeledMolecule)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (trace : ODeletionPrefix M.data N.data) (K : LayerSelectionConstants)
    (reduction : q1213OriginalReduction M K) : q1213OriginalReduction N K := by
  have forests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer :=
    fun layer => sourceForests layer
  constructor
  · rw [q1213_actual_prefix_root_count trace, q1213_actual_prefix_original_rho M N trace forests]
    exact reduction.root_card_le
  · rw [q1213_actual_prefix_total_recollisions_eq M N trace forests,
      q1213_actual_prefix_original_rho M N trace forests]
    exact reduction.recollisions_le

private theorem bounded_error_nonweak_budget_q1213_original_complete_component_count
    (M : LabeledMolecule)
    (sourceClauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer) (layer : AtomLayer M.data.layers.bounds) :
    Nat.card (M.data.ExactLayerComponent layer) ≤ (M.data.layers.linesCrossingAt layer).card := by
  classical
  have roots := (layerCut_componentsContainRoot_iff M layer).mpr
    (layerCut_componentsContainRoot_of_clauseB M layer (sourceClauseB layer))
  let owner : {line // line ∈ M.data.layers.linesCrossingAt layer} → M.data.ExactLayerComponent layer :=
    fun line => M.data.exactLayerComponentOfLine layer
      ⟨line.1, M.data.layers.linesCrossingAt_subset_linesOccurringAt layer line.2⟩
  have onto : Function.Surjective owner := by
    intro component
    obtain ⟨line, crossing, same⟩ := roots component
    exact ⟨⟨line.1, (M.data.layers.mem_linesCrossingAt layer line.1).mpr crossing⟩, same⟩
  have bound := Nat.card_le_card_of_surjective owner onto
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using bound

private theorem bounded_error_nonweak_budget_q1213_actual_prefix_physical_components_le_crossings_add_steps
    (M N : LabeledMolecule)
    (sourceClauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (trace : ODeletionPrefix M.data N.data) (layer : AtomLayer M.data.layers.bounds) :
    N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)) ≤
      RawIncidence.layerSelectionCrossingCount N.data.layers (AtomLayer.cast trace.bounds_eq layer) + trace.stepCount := by
  have atoms := q1213_physical_atom_components_le_complete N (AtomLayer.cast trace.bounds_eq layer)
  have growth := q1213_actual_prefix_complete_component_growth M N trace layer
    (sourceForests layer)
  have original := bounded_error_nonweak_budget_q1213_original_complete_component_count M sourceClauseB layer
  rw [q1213_actual_prefix_crossing_count trace layer]
  change _ ≤ (M.data.layers.linesCrossingAt layer).card + trace.stepCount
  omega

private theorem bounded_error_nonweak_budget_sum_range_positive (c : ℕ → ℕ) (C R : ℕ) (zero : c 0 ≤ C)
    (positive : ∀ k, 1 ≤ k → c k ≤ R) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), c k) ≤ C + n * R := by
  induction n with
  | zero => simpa only [Nat.zero_add, Finset.sum_range_one, Nat.zero_mul, Nat.add_zero] using zero
  | succ n ih =>
      rw [Finset.sum_range_succ]
      have bound := positive (n + 1) (by omega)
      simp only [Nat.succ_mul]
      omega

private theorem bounded_error_nonweak_budget_q1213_actual_selected_thin_range_count
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (sourceClauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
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
      have physical := bounded_error_nonweak_budget_q1213_actual_prefix_physical_components_le_crossings_add_steps M N sourceClauseB sourceForests trace original
      rw [same] at fiber physical
      have unionCount := N.data.incidence.b1213BondComponentNumber_biUnion_le (Finset.range (n + 1))
        (fun k => R.atomsAtThin ⟨layer, k⟩)
      have sumBound := bounded_error_nonweak_budget_sum_range_positive (fun k => N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩))
        (N.data.incidence.bondComponentNumber (N.data.layers.atomsAt layer))
        (layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
        fiber (positive layer) n
      have steps := bounded_error_nonweak_q1213_actual_selected_steps_le_total_recollisions M N sourceForests trace chosen budget
      have localBudget := b1213LayerRecollisions_le_total N.wellFormed.bondOrientation layer
      have product := Nat.mul_le_mul_left n localBudget
      have totalScale := Nat.mul_le_mul_right
        (layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation) cap
      change N.data.incidence.bondComponentNumber
        ((Finset.range (n + 1)).biUnion fun k => R.atomsAtThin ⟨layer, k⟩) ≤ _
      rw [Nat.succ_mul n] at totalScale
      omega

private theorem bounded_error_nonweak_budget_q1213_actual_total_line_zero_defects_le_steps
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (sourceClauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (trace : ODeletionPrefix M.data N.data) (R : N.data.layers.Refinement)
    (empty : R.deleted = ∅) (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (closed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer) :
    (∑ layer : AtomLayer N.data.layers.bounds,
      ((N.data.incidence.tr129ClauseSevenExceptions R parameters.recollisionCap layer).card +
        q1213ZeroRootDefect N.data R layer)) ≤ trace.stepCount := by
  apply le_trans (Finset.sum_le_sum fun layer _ => ?_)
    (bounded_error_nonweak_q1213_actual_prefix_total_unrooted_le_steps M N sourceClauseB sourceForests trace)
  exact q1213_actual_line_and_subset_defects_le_unrooted N.data N.wellFormed R parameters.recollisionCap
    empty cap layer _ (N.data.incidence.tr129atomsAtThinZero_subset_atomsAt R layer) (closed layer)

private theorem bounded_error_nonweak_budget_q1213_actual_selected_weighted_root_defects_le
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (sourceClauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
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
  have sumBound := bounded_error_nonweak_budget_q1213_actual_total_line_zero_defects_le_steps M N sourceClauseB sourceForests trace R empty cap closed
  have steps := bounded_error_nonweak_q1213_actual_selected_steps_le_total_recollisions M N sourceForests trace chosen budget
  calc
    _ ≤ ∑ layer : AtomLayer N.data.layers.bounds,
        2 * ((N.data.incidence.tr129ClauseSevenExceptions R parameters.recollisionCap layer).card +
          q1213ZeroRootDefect N.data R layer) :=
      Finset.sum_le_sum fun _ _ => by omega
    _ = 2 * ∑ layer : AtomLayer N.data.layers.bounds,
        ((N.data.incidence.tr129ClauseSevenExceptions R parameters.recollisionCap layer).card +
          q1213ZeroRootDefect N.data R layer) := (Finset.mul_sum ..).symm
    _ ≤ _ := Nat.mul_le_mul_left 2 (sumBound.trans steps)

private theorem bounded_error_nonweak_budget_q1213_actual_selected_ascent_inventory_bound
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (sourceClauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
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
  have defects := bounded_error_nonweak_budget_q1213_actual_selected_weighted_root_defects_le M N sourceClauseB sourceForests trace chosen budget R empty cap closed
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

private theorem bounded_error_nonweak_budget_sum_layers_le (data : MoleculeData) (lo hi : AtomLayer data.layers.bounds)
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

private theorem bounded_error_nonweak_budget_q1213_actual_ascent_charge_bound
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (sourceClauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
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
  exact (Finset.sum_le_sum pointwise).trans ((bounded_error_nonweak_budget_sum_layers_le N.data lo hi inventory).trans
    (bounded_error_nonweak_budget_q1213_actual_selected_ascent_inventory_bound M N sourceClauseB sourceForests trace chosen budget R empty cap closed positive
      first (fun _ => le_max_right _ _)))

private theorem bounded_error_nonweak_budget_q1213_actual_selected_PL_ascent
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (sourceClauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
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
  have charge := bounded_error_nonweak_budget_q1213_actual_ascent_charge_bound M N sourceClauseB sourceForests trace chosen budget R empty cap closed positive
    ground lo hi cut region
  have result := ascPLAscent C extra _ charge
  have top : C.rline C.hi = N.data.layers.linesCrossingAt hi := by
    change N.data.layers.linesCrossingAt (ascLayerOf N.data.layers lo hi.val) = _
    congr 1
    exact Subtype.ext (ascLayerOf_val lo hi.property)
  rw [top] at result
  exact result


private theorem bounded_error_nonweak_band_PL_ascents
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (sourceClauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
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
    (lower upper : ThinLayer N.data.layers.bounds) (below one : AtomLayer N.data.layers.bounds)
    (adjacent : below.val + 1 = one.val) (upperLayer : upper.layer.val = one.val)
    (lowerBelow : lower.layer.val ≤ below.val) (lineSet : Finset N.data.incidence.Line) :
    let cost := (2 * parameters.recollisionCap + 4) *
      layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation
    let crossing := N.data.layers.linesCrossingAt below
    let extra := R.survivingLayer one
    N.data.incidence.b1213PLAscent (R.atomsThinIcc lower upper) crossing extra cost ∧
    N.data.incidence.b1213PLAscent (R.atomsThinIoo lower upper) crossing extra cost ∧
    N.data.incidence.b1213PLAscent
      (R.atomsThinIoo lower upper \ proposition1213Y R N.wellFormed.bondOrientation crossing lineSet (some lower) upper)
      crossing extra cost := by
  intro cost crossing extra
  have canonical (cut : ℕ) : N.data.incidence.b1213PLAscent
      (q1213AscentAtoms N.data R lower.layer below cut) crossing ∅ cost :=
    bounded_error_nonweak_budget_q1213_actual_selected_PL_ascent M N sourceClauseB sourceForests trace chosen budget R empty cap closed positive _ ∅
      lower.layer below cut
      (q1213_actual_interval_ascent_region N.data N.wellFormed R parameters.recollisionCap
        empty parent lower.layer below lowerBelow cut)
  have closedAscent : N.data.incidence.b1213PLAscent (R.atomsThinIcc lower upper) crossing extra cost := by
    apply pabPLAscentOfSdiff N.data.incidence
    rw [q1213_actual_trimmed_closed_eq N.data R lower upper below one adjacent upperLayer]
    exact canonical lower.index
  have middleAscent : N.data.incidence.b1213PLAscent (R.atomsThinIoo lower upper) crossing extra cost := by
    apply pabPLAscentOfSdiff N.data.incidence
    rw [q1213_actual_trimmed_middle_eq N.data R lower upper below one adjacent upperLayer]
    exact canonical (lower.index + 1)
  refine ⟨closedAscent, middleAscent, ?_⟩
  exact pabPLAscentOfBondClosed N.data.incidence Finset.sdiff_subset
    (N.data.incidence.b1213SdiffY_bondClosed R N.wellFormed.bondOrientation crossing lineSet (some lower) upper)
    crossing extra cost middleAscent

private theorem bounded_error_nonweak_upper_component_bound
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (sourceClauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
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
    (K : LayerSelectionConstants)
    (sel : q1215ThinChoice N.data.layers N.wellFormed.bondOrientation R parameters.recollisionCap K)
    (inputs : q1215ThinNumericInputs sel) :
    (N.data.incidence.bondComponentNumber (R.atomsAtThin sel.upper.zetaU) : ℝ) ≤
      10 * K.cFive⁻¹ * (sel.rhoThird : ℝ) := by
  have steps := bounded_error_nonweak_q1213_actual_selected_steps_le_total_recollisions M N sourceForests trace chosen budget
  have coarse : N.data.incidence.bondComponentNumber (R.atomsAtThin sel.upper.zetaU) ≤
      layerSelectionCrossingCount N.data.layers sel.upper.layerOne +
        (parameters.recollisionCap + 2) * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation := by
    have scale : layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation ≤
        (parameters.recollisionCap + 2) * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation :=
      Nat.le_mul_of_pos_left _ (by omega)
    rcases Nat.eq_zero_or_pos sel.upper.thinIndex with isZero | isPositive
    · let original := AtomLayer.cast trace.bounds_eq.symm sel.upper.layerOne
      have same : AtomLayer.cast trace.bounds_eq original = sel.upper.layerOne := by
        apply Subtype.ext
        simp only [original, AtomLayer.val_cast]
      have fiber := zero original
      have physical := bounded_error_nonweak_budget_q1213_actual_prefix_physical_components_le_crossings_add_steps M N sourceClauseB sourceForests trace original
      rw [same] at fiber physical
      change N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨sel.upper.layerOne, sel.upper.thinIndex⟩) ≤ _
      rw [isZero]
      omega
    · have fiber := positive sel.upper.layerOne sel.upper.thinIndex isPositive
      have total := b1213LayerRecollisions_le_total N.wellFormed.bondOrientation sel.upper.layerOne
      exact fiber.trans (total.trans (scale.trans (Nat.le_add_left _ _)))
  have castBound : (N.data.incidence.bondComponentNumber (R.atomsAtThin sel.upper.zetaU) : ℝ) ≤
      (layerSelectionCrossingCount N.data.layers sel.upper.layerOne : ℝ) +
        (((parameters.recollisionCap + 2) * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation : ℕ) : ℝ) := by
    exact_mod_cast coarse
  apply b1213Target K sel.rhoThird (m := 2) (by norm_num)
  calc
    _ ≤ _ := castBound
    _ ≤ K.cFive⁻¹ * (sel.rhoThird : ℝ) + K.cFive⁻¹ * (sel.rhoThird : ℝ) :=
      add_le_add (inputs.crossing) (inputs.thin)
    _ = _ := (two_mul _).symm

private theorem bounded_error_nonweak_closed_component_bound
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (sourceClauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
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
    (K : LayerSelectionConstants)
    (sel : q1215ThinChoice N.data.layers N.wellFormed.bondOrientation R parameters.recollisionCap K)
    (inputs : q1215ThinNumericInputs sel)
    (lower : ThinLayer N.data.layers.bounds) (selected : sel.zetaD = some lower) :
    (N.data.incidence.bondComponentNumber (layerSelectionClosedBelow R sel.zetaD sel.upper.zetaU) : ℝ) ≤
      10 * K.cFive⁻¹ * (sel.rhoThird : ℝ) := by
  have belowZero : ∀ z, sel.zetaD = some z → z.Lt (ThinLayer.mk sel.upper.layerOne 0) :=
    inputs.belowPhysical
  have lowerBelow : lower.layer.val ≤ sel.upper.layerBelow.val := by
    have order := belowZero lower selected
    have adjacent := sel.upper.layerBelow_succ
    change lower.layer.val < sel.upper.layerOne.val ∨
      (lower.layer.val = sel.upper.layerOne.val ∧ lower.index < 0) at order
    omega
  have ascents := bounded_error_nonweak_band_PL_ascents M N sourceClauseB sourceForests trace chosen budget R empty cap parent closed
    positive lower sel.upper.zetaU sel.upper.layerBelow sel.upper.layerOne sel.upper.layerBelow_succ rfl lowerBelow sel.upper.lineSet
  have uniqueClosed : N.data.incidence.b1213Remark105 (R.atomsThinIcc lower sel.upper.zetaU) :=
    q1213_actual_thin_region_remark105 N.data N.wellFormed R empty parent _
      (fun thin => lower.Le thin ∧ thin.Le sel.upper.zetaU)
      (fun atom => R.mem_atomsThinIcc lower sel.upper.zetaU atom)
      (fun _ _ _ first last low high => ⟨ThinLayer.le_trans first.1 low, ThinLayer.le_trans high last.2⟩)
  have unique : N.data.incidence.b1213Remark105 (layerSelectionClosedBelow R sel.zetaD sel.upper.zetaU) := by
    simpa only [selected, b1213ClosedBelow_some] using uniqueClosed
  have pl : N.data.incidence.b1213PLAscent (layerSelectionClosedBelow R sel.zetaD sel.upper.zetaU)
      (N.data.layers.linesCrossingAt sel.upper.layerBelow) (R.survivingLayer sel.upper.layerOne)
      ((2 * parameters.recollisionCap + 4) * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation) := by
    simpa only [selected, b1213ClosedBelow_some] using ascents.1
  have natBound := N.data.incidence.b1213ComponentNumber_le_layerOne R
    (layerSelectionClosedBelow R sel.zetaD sel.upper.zetaU) sel.upper.layerBelow sel.upper.layerOne
    (sel.upper.thinIndex + 1) _ unique
    (b1213ThinRange_subset_closedBelow R sel.zetaD sel.upper.layerOne sel.upper.thinIndex belowZero)
    (fun atom member same => b1213closedBelow_layerOne R sel.zetaD sel.upper.layerOne sel.upper.thinIndex atom member same) pl
  have rangeBound := bounded_error_nonweak_budget_q1213_actual_selected_thin_range_count (parameters := parameters) M N sourceClauseB sourceForests trace chosen budget R positive zero
    sel.upper.layerOne (sel.upper.thinIndex + 1) (by have bound := sel.upper.thinIndex_le; omega)
  have avoiding : (layerSelectionAvoiding N.data.layers R sel.upper.layerBelow sel.upper.layerOne
      (sel.upper.thinIndex + 1)).card =
      layerSelectionUShift N.data.layers R sel.upper.layerBelow sel.upper.layerOne (sel.upper.thinIndex + 1) := rfl
  rw [avoiding] at natBound
  have total : N.data.incidence.bondComponentNumber (layerSelectionClosedBelow R sel.zetaD sel.upper.zetaU) ≤
      layerSelectionCrossingCount N.data.layers sel.upper.layerOne +
      (parameters.recollisionCap + 2) * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation +
      (2 * parameters.recollisionCap + 4) * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation +
      layerSelectionUShift N.data.layers R sel.upper.layerBelow sel.upper.layerOne (sel.upper.thinIndex + 1) := by omega
  have castBound : (N.data.incidence.bondComponentNumber (layerSelectionClosedBelow R sel.zetaD sel.upper.zetaU) : ℝ) ≤
      (layerSelectionCrossingCount N.data.layers sel.upper.layerOne : ℝ) +
      (((parameters.recollisionCap + 2) * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation : ℕ) : ℝ) +
      (((2 * parameters.recollisionCap + 4) * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation : ℕ) : ℝ) +
      (layerSelectionUShift N.data.layers R sel.upper.layerBelow sel.upper.layerOne (sel.upper.thinIndex + 1) : ℝ) := by
    exact_mod_cast total
  apply b1213Target K sel.rhoThird (m := 4) (by norm_num)
  have crossing := inputs.crossing
  have thin := inputs.thin
  have recollisions := inputs.recollisions
  have shift := inputs.shift
  linarith

private theorem bounded_error_nonweak_middle_without_Y_bound
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (sourceClauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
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
    (K : LayerSelectionConstants)
    (sel : q1215ThinChoice N.data.layers N.wellFormed.bondOrientation R parameters.recollisionCap K)
    (inputs : q1215ThinNumericInputs sel)
    (lower : ThinLayer N.data.layers.bounds) (selected : sel.zetaD = some lower) :
    (N.data.incidence.bondComponentNumber
      (layerSelectionMiddle R sel.zetaD sel.upper.zetaU \
        proposition1213Y R N.wellFormed.bondOrientation (N.data.layers.linesCrossingAt sel.upper.layerBelow)
          sel.upper.lineSet sel.zetaD sel.upper.zetaU) : ℝ) ≤
      10 * K.cFive⁻¹ * (sel.rhoThird : ℝ) := by
  obtain ⟨eta, middleEta, etaBound⟩ := q1215Thin_q1213_actual_has_eta_of_some N.data N.wellFormed R
    parameters.recollisionCap K sel cap lower selected
  have belowZero : ∀ z, sel.zetaD = some z → z.Lt (ThinLayer.mk sel.upper.layerOne 0) :=
    inputs.belowPhysical
  have lowerBelow : lower.layer.val ≤ sel.upper.layerBelow.val := by
    have order := belowZero lower selected
    have adjacent := sel.upper.layerBelow_succ
    change lower.layer.val < sel.upper.layerOne.val ∨
      (lower.layer.val = sel.upper.layerOne.val ∧ lower.index < 0) at order
    omega
  have ascents := bounded_error_nonweak_band_PL_ascents M N sourceClauseB sourceForests trace chosen budget R empty cap parent closed
    positive lower sel.upper.zetaU sel.upper.layerBelow sel.upper.layerOne sel.upper.layerBelow_succ rfl lowerBelow sel.upper.lineSet
  have uniqueMiddle : N.data.incidence.b1213Remark105 (R.atomsThinIoo lower sel.upper.zetaU) :=
    q1213_actual_thin_region_remark105 N.data N.wellFormed R empty parent _
      (fun thin => lower.Lt thin ∧ thin.Lt sel.upper.zetaU)
      (fun atom => R.mem_atomsThinIoo lower sel.upper.zetaU atom)
      (fun _ _ _ first last low high => ⟨ThinLayer.lt_of_lt_of_le first.1 low, ThinLayer.lt_of_le_of_lt high last.2⟩)
  have unique : N.data.incidence.b1213Remark105 (layerSelectionMiddle R sel.zetaD sel.upper.zetaU) := by
    simpa only [selected, b1213Middle_some] using uniqueMiddle
  have pl : N.data.incidence.b1213PLAscent
      (layerSelectionMiddle R sel.zetaD sel.upper.zetaU \
        proposition1213Y R N.wellFormed.bondOrientation (N.data.layers.linesCrossingAt sel.upper.layerBelow)
          sel.upper.lineSet sel.zetaD sel.upper.zetaU)
      (N.data.layers.linesCrossingAt sel.upper.layerBelow) (R.survivingLayer sel.upper.layerOne)
      ((2 * parameters.recollisionCap + 4) * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation) := by
    simpa only [selected, b1213Middle_some] using ascents.2.2
  have natBound := N.data.incidence.b1213ComponentNumber_sdiffY_le R sel.zetaD sel.upper.zetaU
    eta sel.upper.zetaZero sel.upper.layerBelow sel.upper.layerOne sel.upper.thinIndex _ middleEta unique
    (b1213ThinRange_subset_middle R sel.zetaD sel.upper.layerOne sel.upper.thinIndex belowZero)
    (fun atom member same => b1213middle_layerOne R sel.zetaD sel.upper.layerOne sel.upper.thinIndex atom member same) pl
  have rangeBound := bounded_error_nonweak_budget_q1213_actual_selected_thin_range_count (parameters := parameters) M N sourceClauseB sourceForests trace chosen budget R positive zero
    sel.upper.layerOne sel.upper.thinIndex (by have bound := sel.upper.thinIndex_le; omega)
  have avoiding : (layerSelectionAvoiding N.data.layers R sel.upper.layerBelow sel.upper.layerOne
      (sel.upper.thinIndex + 1)).card =
      layerSelectionUShift N.data.layers R sel.upper.layerBelow sel.upper.layerOne (sel.upper.thinIndex + 1) := rfl
  have vCount : definition1212VStar R N.wellFormed.bondOrientation
      (definition1212LineSet N.data.layers R sel.upper.layerBelow sel.upper.layerOne sel.upper.thinIndex)
      (N.data.layers.linesCrossingAt sel.upper.layerBelow) eta sel.upper.zetaZero = sel.upper.vStar eta := rfl
  have lineSet : definition1212LineSet N.data.layers R sel.upper.layerBelow sel.upper.layerOne sel.upper.thinIndex =
      sel.upper.lineSet := rfl
  rw [avoiding, vCount, lineSet] at natBound
  have total : N.data.incidence.bondComponentNumber
      (layerSelectionMiddle R sel.zetaD sel.upper.zetaU \
        proposition1213Y R N.wellFormed.bondOrientation (N.data.layers.linesCrossingAt sel.upper.layerBelow)
          sel.upper.lineSet sel.zetaD sel.upper.zetaU) ≤
      layerSelectionCrossingCount N.data.layers sel.upper.layerOne +
      (parameters.recollisionCap + 2) * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation +
      (2 * parameters.recollisionCap + 4) * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation +
      layerSelectionUShift N.data.layers R sel.upper.layerBelow sel.upper.layerOne (sel.upper.thinIndex + 1) +
      sel.upper.vStar eta := by omega
  have castBound : (N.data.incidence.bondComponentNumber
      (layerSelectionMiddle R sel.zetaD sel.upper.zetaU \
        proposition1213Y R N.wellFormed.bondOrientation (N.data.layers.linesCrossingAt sel.upper.layerBelow)
          sel.upper.lineSet sel.zetaD sel.upper.zetaU) : ℝ) ≤
      (layerSelectionCrossingCount N.data.layers sel.upper.layerOne : ℝ) +
      (((parameters.recollisionCap + 2) * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation : ℕ) : ℝ) +
      (((2 * parameters.recollisionCap + 4) * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation : ℕ) : ℝ) +
      (layerSelectionUShift N.data.layers R sel.upper.layerBelow sel.upper.layerOne (sel.upper.thinIndex + 1) : ℝ) +
      (sel.upper.vStar eta : ℝ) := by exact_mod_cast total
  apply b1213Target K sel.rhoThird (m := 5) (by norm_num)
  have crossing := inputs.crossing
  have thin := inputs.thin
  have recollisions := inputs.recollisions
  have shift := inputs.shift
  linarith

private theorem bounded_error_nonweak_original_cost_bound
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (sourceClauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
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
    (K : LayerSelectionConstants)
    (sel : q1215ThinChoice N.data.layers N.wellFormed.bondOrientation R parameters.recollisionCap K)
    (inputs : q1215ThinNumericInputs sel)
    (lower : ThinLayer N.data.layers.bounds) (selected : sel.zetaD = some lower)
    (Y : Finset N.data.incidence.Atom)
    (sourceY : Y = proposition1213Y R N.wellFormed.bondOrientation (N.data.layers.linesCrossingAt sel.upper.layerBelow)
      sel.upper.lineSet (some lower) sel.upper.zetaU) :
    (N.data.incidence.bondComponentNumber
      (q1215_source_thin_setup N.data N.wellFormed R lower sel.upper.zetaU Y).outside : ℝ) +
      (N.data.incidence.layerSelectionIsolatedComponentNumber (R.atomsAtThin lower)
        (R.atomsAtThin sel.upper.zetaU ∪ R.atomsThinIoo lower sel.upper.zetaU) : ℝ) ≤
      20 * K.cFive⁻¹ * (sel.rhoThird : ℝ) := by
  have middleBound := bounded_error_nonweak_middle_without_Y_bound M N sourceClauseB sourceForests trace chosen budget R empty cap
    parent closed positive zero K sel inputs lower selected
  have closedBound := bounded_error_nonweak_closed_component_bound M N sourceClauseB sourceForests trace chosen budget R empty cap
    parent closed positive zero K sel inputs lower selected
  have outsideBound : (N.data.incidence.bondComponentNumber
      (q1215_source_thin_setup N.data N.wellFormed R lower sel.upper.zetaU Y).outside : ℝ) ≤
      10 * K.cFive⁻¹ * (sel.rhoThird : ℝ) := by
    change (N.data.incidence.bondComponentNumber (R.atomsThinIoo lower sel.upper.zetaU \ Y) : ℝ) ≤ _
    simpa only [sourceY, selected, b1213Middle_some] using middleBound
  have isolatedNat : N.data.incidence.layerSelectionIsolatedComponentNumber (R.atomsAtThin lower)
      (R.atomsAtThin sel.upper.zetaU ∪ R.atomsThinIoo lower sel.upper.zetaU) ≤
      N.data.incidence.bondComponentNumber (layerSelectionClosedBelow R sel.zetaD sel.upper.zetaU) := by
    simpa only [selected, b1213AtZetaD_some, b1213Middle_some] using q1215Thin_b1213Isolated_le_closedBelow sel
  have isolated : (N.data.incidence.layerSelectionIsolatedComponentNumber (R.atomsAtThin lower)
      (R.atomsAtThin sel.upper.zetaU ∪ R.atomsThinIoo lower sel.upper.zetaU) : ℝ) ≤
      (N.data.incidence.bondComponentNumber (layerSelectionClosedBelow R sel.zetaD sel.upper.zetaU) : ℝ) := by
    exact_mod_cast isolatedNat
  linarith

/-- The actual chosen SOME band produces its D-free original cleanup,
retained canonical source, numeric Four budget and Reduction Two once from
genuine original clauses and refinement facts. No physical reference or
weak/count/success premise is required. -/
theorem q1215_actual_nonweak_numeric_four_cleanup_of_source_clauses
    {parameters : MoleculeData.Definition320Parameters} (original N : LabeledMolecule)
    (sourceClauseB : ∀ layer, original.data.Definition320ClauseBAt original.wellFormed layer)
    (sourceForests : ∀ layer, original.data.ExactLayerClusterGraphIsForest original.wellFormed layer)
    (trace : ODeletionPrefix original.data N.data)
    (selectedLayers : Finset (AtomLayer original.data.layers.bounds))
    (stepBudget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ selectedLayers,
      original.data.incidence.recollisionNumber original.wellFormed.bondOrientation (original.data.layers.atomsAt layer))
    (regular : N.data.incidence.IsRegular) (noTwo : N.data.incidence.NoTwoOvSegments) (full : N.data.IsFull) (R : N.data.layers.Refinement)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (zeroFiber : ∀ layer : AtomLayer original.data.layers.bounds,
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
        N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))) (empty : R.deleted = ∅)
    (parent : ∀ first second, N.data.incidence.Parent first second → (R.thinLayer second).Le (R.thinLayer first))
    (closed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer)
    (lower : ThinLayer N.data.layers.bounds) (Y : Finset N.data.incidence.Atom)
    (K : LayerSelectionConstants)
    (cap : ∀ a, R.index a ≤ parameters.recollisionCap + 1)
    (sel : q1215ThinChoice N.data.layers N.wellFormed.linePathWellFormed.bondOrientation R parameters.recollisionCap K)
    (inputs : q1215ThinNumericInputs sel)
    (constants : C1215Constants N.data.layers.bounds parameters.recollisionCap K) (chosen : sel.zetaD = some lower)
    (uniqueSource : N.data.incidence.ForestUnionUniqueAttachment N.wellFormed.bondOrientation
      Y (R.atomsAtThin sel.upper.zetaU))
    (forestUpper : N.data.incidence.IsForestIn N.wellFormed.linePathWellFormed.bondOrientation (R.atomsAtThin sel.upper.zetaU))
    (forestLower : N.data.incidence.IsForestIn N.wellFormed.linePathWellFormed.bondOrientation (R.atomsAtThin lower))
    (sourceY : Y = proposition1213Y R N.wellFormed.linePathWellFormed.bondOrientation
      (N.data.layers.linesCrossingAt sel.upper.layerBelow) sel.upper.lineSet (some lower) sel.upper.zetaU) :
    let source := q1215_source_thin_setup N.data N.wellFormed R lower sel.upper.zetaU Y
    let A := R.atomsThinIcc lower sel.upper.zetaU
    let free := generalCutOutputData N.data N.wellFormed A true
    let C := q1215_actual_free_band_setup N.data N.wellFormed R lower sel.upper.zetaU Y
    let M := free.incidence
    ∃ (cuts closingCuts : List M.Atom) (S T : Finset M.Atom) (P cleanup Q : M.proposition1217Run),
      M.Section15MaintrDegreeTwoRun
        (C.refinement.atomsAtThin C.zetaU ∪ C.refinement.atomsAtThin C.zetaD) (Finset.univ \ C.outside) cuts S ∧
      M.Section15MaintrDegreeTwoRun
        (C.refinement.atomsAtThin C.zetaU ∪ C.refinement.atomsAtThin C.zetaD) (S \ C.isolated) closingCuts T ∧
      P.start = Finset.univ ∧ P.remaining = T ∧ cleanup.start = T ∧
      ∃ inside : cleanup.remaining ⊆ T,
        C.upSet T ⊆ cleanup.remaining ∧ cleanup.fourCount = 0 ∧
        (∀ p : M.Port, M.portAtom p ∈ cleanup.remaining → M.portForm cleanup.remaining p = M.portForm T p) ∧
        (∀ n ∈ cleanup.remaining, M.degreeIn cleanup.remaining n = M.degreeIn T n) ∧
        Q.start = Finset.univ ∧ Q.remaining = cleanup.remaining ∧ Q.steps = P.steps ++ cleanup.steps ∧
        Q.fourCount = P.fourCount ∧
        Q.fourCount ≤ N.data.incidence.bondComponentNumber source.outside +
          N.data.incidence.layerSelectionIsolatedComponentNumber (R.atomsAtThin lower)
            (R.atomsAtThin sel.upper.zetaU ∪ R.atomsThinIoo lower sel.upper.zetaU) ∧
        (Q.fourCount : ℝ) ≤ 20 * K.cFive⁻¹ * (sel.rhoThird : ℝ) ∧
        (∀ sa ∈ Q.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
          M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) ∧
        C.Ycomp ⊆ Q.remaining ∧ M.yfeNoFixedEndIn Q.remaining (Q.remaining ∩ C.Ycomp) ∧
        let U := q1215_option1_terminal_partition C T
        let V := U.retain cleanup.remaining inside
        M.proposition1217IsCanonicalUD C.hbond U ∧
          M.proposition1217FullComponentNumber U ≤ N.data.incidence.bondComponentNumber (R.atomsAtThin sel.upper.zetaU) ∧
          M.proposition1217IsCanonicalUD C.hbond V ∧
          M.proposition1217FullComponentNumber V ≤ N.data.incidence.bondComponentNumber (R.atomsAtThin sel.upper.zetaU) ∧
          (∀ K ∈ M.proposition1218StageTwoLowerComponents V.state V.lower,
            2 ≤ (M.udIntactBondsBetween C.hbond V.state K V.upper).card ∨
              (M.udIntactBondsBetween C.hbond V.state K V.upper).card = 1 ∧
                ∃ n ∈ K, M.degreeIn V.state n = 3) ∧
          M.proposition1217LowerComponentsCondition V ∧
          N.data.incidence.definition1214LayerG N.wellFormed.linePathWellFormed.bondOrientation R lower sel.upper.zetaU Y ≤ M.bondComponentNumber V.lower ∧
          M.proposition1217ReductionTwo C.hbond V (sel.rhoThird : ℝ) K.cFive ∧
          ∃ E : Finset M.Edge, E.card = (q1215CoreS3 sel.upper lower).card ∧
            (8 / 10 : ℝ) * (sel.rhoThird : ℝ) ≤ (E.card : ℝ) ∧
            ∀ e ∈ E, M.proposition1217IsGoodUDConnection V e := by
  intro source A free C M
  obtain ⟨cuts, closingCuts, S, T, _outside, _sweep, _isolated, _closing, P,
    first, last, _outsideStart, _outsideEnd, _sweepStart, _sweepEnd, _sweepSteps,
    _sweepTwo, _sweepZero, _isolatedStart, _isolatedEnd, _closingStart, _closingEnd, _closingSteps,
    _closingTwo, _closingZero, pStart, pEnd, _prefixSteps, _prefixCost, _outsideBudget, _isolatedBudget,
    _prefixShapes, _finalInside, _terminal, _finalTop, _finalBottom, _prefixY, _prefixFreeY, _prefixFourY,
    canonical, _currentAttached, _upperCount, cleanup, Q, cleanupStart, inside, keep, zero,
    forms, degrees, qStart, qEnd, steps, exactCost, budget, shapes, keepY, freeY, _qFourY,
    fullCount, newCanonical, newFullCount, strong, lowerCondition, _currentG, originalG,
    E, exactCard, density, good⟩ :=
    q1215Thin_q1215_original_selection_dense_strong_cleanup N.data N.wellFormed regular noTwo full R empty
      lower sel.upper.zetaU Y parent sel cap constants chosen rfl sourceY uniqueSource forestUpper forestLower
  have upperCount := bounded_error_nonweak_upper_component_bound original N sourceClauseB sourceForests trace selectedLayers
    stepBudget R positive zeroFiber K sel inputs
  have fullCast : (M.proposition1217FullComponentNumber
      ((q1215_option1_terminal_partition C T).retain cleanup.remaining inside) : ℝ) ≤
      (N.data.incidence.bondComponentNumber (R.atomsAtThin sel.upper.zetaU) : ℝ) := by
    exact_mod_cast newFullCount
  have sparse : (sel.rhoThird : ℝ) / 4 ≤ (E.card : ℝ) := by
    have nonnegative : (0 : ℝ) ≤ sel.rhoThird := Nat.cast_nonneg _
    linarith
  have sourceCost := bounded_error_nonweak_original_cost_bound original N sourceClauseB sourceForests trace selectedLayers stepBudget
    R empty cap parent closed positive zeroFiber K sel inputs lower chosen Y sourceY
  have castBudget : (Q.fourCount : ℝ) ≤ (N.data.incidence.bondComponentNumber source.outside : ℝ) +
      (N.data.incidence.layerSelectionIsolatedComponentNumber (R.atomsAtThin lower)
        (R.atomsAtThin sel.upper.zetaU ∪ R.atomsThinIoo lower sel.upper.zetaU) : ℝ) := by
    exact_mod_cast budget
  exact ⟨cuts, closingCuts, S, T, P, cleanup, Q, first, last, pStart, pEnd, cleanupStart,
    inside, keep, zero, forms, degrees, qStart, qEnd, steps, exactCost, budget, castBudget.trans sourceCost, shapes,
    keepY, freeY, canonical, fullCount, newCanonical, newFullCount, strong, lowerCondition,
    originalG, ⟨newCanonical, fullCast.trans upperCount, lowerCondition, E, sparse, good⟩,
    E, exactCard, density, good⟩

private theorem bounded_error_nonweak_numeric_four_cleanup
    {parameters : MoleculeData.Definition320Parameters} (original N : LabeledMolecule)
    (sourceClauseB : ∀ layer, original.data.Definition320ClauseBAt original.wellFormed layer)
    (sourceForests : ∀ layer, original.data.ExactLayerClusterGraphIsForest original.wellFormed layer)
    (trace : ODeletionPrefix original.data N.data)
    (selectedLayers : Finset (AtomLayer original.data.layers.bounds))
    (stepBudget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ selectedLayers,
      original.data.incidence.recollisionNumber original.wellFormed.bondOrientation (original.data.layers.atomsAt layer))
    (regular : N.data.incidence.IsRegular) (noTwo : N.data.incidence.NoTwoOvSegments) (full : N.data.IsFull) (R : N.data.layers.Refinement)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (zeroFiber : ∀ layer : AtomLayer original.data.layers.bounds,
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
        N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))) (empty : R.deleted = ∅)
    (parent : ∀ first second, N.data.incidence.Parent first second → (R.thinLayer second).Le (R.thinLayer first))
    (closed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer)
    (lower : ThinLayer N.data.layers.bounds) (Y : Finset N.data.incidence.Atom)
    (K : LayerSelectionConstants)
    (cap : ∀ a, R.index a ≤ parameters.recollisionCap + 1)
    (sel : q1215ThinChoice N.data.layers N.wellFormed.linePathWellFormed.bondOrientation R parameters.recollisionCap K)
    (inputs : q1215ThinNumericInputs sel)
    (constants : C1215Constants N.data.layers.bounds parameters.recollisionCap K) (chosen : sel.zetaD = some lower)
    (uniqueSource : N.data.incidence.ForestUnionUniqueAttachment N.wellFormed.bondOrientation
      Y (R.atomsAtThin sel.upper.zetaU))
    (forestUpper : N.data.incidence.IsForestIn N.wellFormed.linePathWellFormed.bondOrientation (R.atomsAtThin sel.upper.zetaU))
    (forestLower : N.data.incidence.IsForestIn N.wellFormed.linePathWellFormed.bondOrientation (R.atomsAtThin lower))
    (sourceY : Y = proposition1213Y R N.wellFormed.linePathWellFormed.bondOrientation
      (N.data.layers.linesCrossingAt sel.upper.layerBelow) sel.upper.lineSet (some lower) sel.upper.zetaU) :
    let source := q1215_source_thin_setup N.data N.wellFormed R lower sel.upper.zetaU Y
    let A := R.atomsThinIcc lower sel.upper.zetaU
    let free := generalCutOutputData N.data N.wellFormed A true
    let C := q1215_actual_free_band_setup N.data N.wellFormed R lower sel.upper.zetaU Y
    let M := free.incidence
    ∃ (cuts closingCuts : List M.Atom) (S T : Finset M.Atom) (P cleanup Q : M.proposition1217Run),
      M.Section15MaintrDegreeTwoRun
        (C.refinement.atomsAtThin C.zetaU ∪ C.refinement.atomsAtThin C.zetaD) (Finset.univ \ C.outside) cuts S ∧
      M.Section15MaintrDegreeTwoRun
        (C.refinement.atomsAtThin C.zetaU ∪ C.refinement.atomsAtThin C.zetaD) (S \ C.isolated) closingCuts T ∧
      P.start = Finset.univ ∧ P.remaining = T ∧ cleanup.start = T ∧
      ∃ inside : cleanup.remaining ⊆ T,
        C.upSet T ⊆ cleanup.remaining ∧ cleanup.fourCount = 0 ∧
        (∀ p : M.Port, M.portAtom p ∈ cleanup.remaining → M.portForm cleanup.remaining p = M.portForm T p) ∧
        (∀ n ∈ cleanup.remaining, M.degreeIn cleanup.remaining n = M.degreeIn T n) ∧
        Q.start = Finset.univ ∧ Q.remaining = cleanup.remaining ∧ Q.steps = P.steps ++ cleanup.steps ∧
        Q.fourCount = P.fourCount ∧
        Q.fourCount ≤ N.data.incidence.bondComponentNumber source.outside +
          N.data.incidence.layerSelectionIsolatedComponentNumber (R.atomsAtThin lower)
            (R.atomsAtThin sel.upper.zetaU ∪ R.atomsThinIoo lower sel.upper.zetaU) ∧
        (Q.fourCount : ℝ) ≤ 20 * K.cFive⁻¹ * (sel.rhoThird : ℝ) ∧
        (∀ sa ∈ Q.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
          M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) ∧
        C.Ycomp ⊆ Q.remaining ∧ M.yfeNoFixedEndIn Q.remaining (Q.remaining ∩ C.Ycomp) ∧
        let U := q1215_option1_terminal_partition C T
        let V := U.retain cleanup.remaining inside
        M.proposition1217IsCanonicalUD C.hbond U ∧
          M.proposition1217FullComponentNumber U ≤ N.data.incidence.bondComponentNumber (R.atomsAtThin sel.upper.zetaU) ∧
          M.proposition1217IsCanonicalUD C.hbond V ∧
          M.proposition1217FullComponentNumber V ≤ N.data.incidence.bondComponentNumber (R.atomsAtThin sel.upper.zetaU) ∧
          (∀ K ∈ M.proposition1218StageTwoLowerComponents V.state V.lower,
            2 ≤ (M.udIntactBondsBetween C.hbond V.state K V.upper).card ∨
              (M.udIntactBondsBetween C.hbond V.state K V.upper).card = 1 ∧
                ∃ n ∈ K, M.degreeIn V.state n = 3) ∧
          M.proposition1217LowerComponentsCondition V ∧
          N.data.incidence.definition1214LayerG N.wellFormed.linePathWellFormed.bondOrientation R lower sel.upper.zetaU Y ≤ M.bondComponentNumber V.lower ∧
          M.proposition1217ReductionTwo C.hbond V (sel.rhoThird : ℝ) K.cFive ∧
          ∃ E : Finset M.Edge, E.card = (q1215CoreS3 sel.upper lower).card ∧
            (8 / 10 : ℝ) * (sel.rhoThird : ℝ) ≤ (E.card : ℝ) ∧
            ∀ e ∈ E, M.proposition1217IsGoodUDConnection V e := by
  exact q1215_actual_nonweak_numeric_four_cleanup_of_source_clauses original N
    sourceClauseB sourceForests trace selectedLayers stepBudget regular noTwo full R
    positive zeroFiber empty parent closed lower Y K cap sel inputs constants chosen
    uniqueSource forestUpper forestLower sourceY

private def nonweak_union_count {M : RawIncidence} {d : ℕ}
    (T : M.proposition1217Tally) (D : M.SplittingData d) : ℕ :=
  T.steps.countP (fun sa => decide (M.IsGoodPiece sa.1 sa.2 D ∨ M.PieceIsThirtyThreeA sa.1 sa.2))

/-- The literal all-33 inventory of this already chosen tally. It reads
neither a physical datum nor a later cell. -/
private def nonweak_structural_count {M : RawIncidence}
    (T : M.proposition1217Tally) : ℕ :=
  T.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2))

private theorem nonweak_pair_count_le_structural {M : RawIncidence}
    (T : M.proposition1217Tally) :
    T.toproposition1217Run.thirtyThreeACount ≤ nonweak_structural_count T := by
  apply List.countP_mono_left
  intro sa _ pair
  exact decide_eq_true (of_decide_eq_true pair).1

private def nonweak_tally_B_nondegenerate {M : RawIncidence} {d : ℕ}
    (T : M.proposition1217Tally) (D : M.SplittingData d) : Prop :=
  ∀ sa : Finset M.Atom × Finset M.Atom, sa ∈ T.steps →
    M.PieceIsThirtyThreeB sa.1 sa.2 →
      (∀ a : M.Atom, a ∈ sa.2 → ¬ M.definition1216WeaklyDegenerateAtom D a) ∧
      (∀ a : M.Atom, a ∈ sa.2 → ∀ b : M.Atom, b ∈ sa.2 →
        ¬ M.definition1216WeaklyDegeneratePair D a b)

/-- Keep the actual weak-seed exclusion itself, rather than just its
legacy goodness consequence. This is the two local exclusion proofs in
`p1218_after_weakSeeds_thirtyThreeB_good`, with no Reduction 1 input. -/
private theorem nonweak_after_weakSeeds_thirtyThreeB_nondegenerate
    {M : RawIncidence} {d : ℕ} (D : M.SplittingData d)
    (seedState L : Finset M.Atom) {S A : Finset M.Atom}
    (later : S ⊆ seedState)
    (outside : A ⊆ L \ M.proposition1218StageThreeWeakSeeds seedState D L)
    (shape : M.PieceIsThirtyThreeB S A) :
    (∀ a : M.Atom, a ∈ A → ¬ M.definition1216WeaklyDegenerateAtom D a) ∧
      (∀ a : M.Atom, a ∈ A → ∀ b : M.Atom, b ∈ A →
        ¬ M.definition1216WeaklyDegeneratePair D a b) := by
  classical
  obtain ⟨m, n, different, carrier, bond, _, _⟩ := shape.1
  have live : M.proposition1218OvAdjacentIn seedState m n := by
    obtain ⟨p, _, owner, _, form, _, sees, _⟩ := bond
    have intact := section12_segmentIntact_of_piecePortForm_eq_bond form
    have originalIntact : M.SegmentIntact seedState (M.portEdge p) :=
      fun _ member => later (intact member)
    cases side : M.portSide p with
    | bottom => exact Or.inl ⟨p, owner, side, originalIntact, different.symm, sees⟩
    | top =>
        obtain ⟨q, qOwner, qSide, same, back⟩ := M.exists_bottom_port_of_seesAtom_top side sees
        exact Or.inr ⟨q, qOwner, qSide, (M.segmentIntact_congr seedState same).mp originalIntact,
          different, by simpa only [owner] using back⟩
  have noAtom : ∀ a ∈ A, ¬ M.definition1216WeaklyDegenerateAtom D a := by
    intro a member weak
    have retained := Finset.mem_sdiff.mp (outside member)
    exact retained.2 (p1218_stageThree_weakAtom_mem_seeds seedState D retained.1 weak)
  have noPair : ∀ a ∈ A, ∀ b ∈ A, ¬ M.definition1216WeaklyDegeneratePair D a b := by
    intro a first b second weak
    have adjacent : M.proposition1218OvAdjacentIn seedState a b := by
      rw [carrier, Finset.mem_insert, Finset.mem_singleton] at first second
      rcases first with rfl | rfl <;> rcases second with rfl | rfl
      · exact False.elim (weak.1 rfl)
      · exact live
      · exact live.symm
      · exact False.elim (weak.1 rfl)
    have retainedA := Finset.mem_sdiff.mp (outside first)
    have retainedB := Finset.mem_sdiff.mp (outside second)
    have selected := p1218_stageThree_weakPair_mem_pairs seedState D retainedA.1 retainedB.1
      ⟨weak, adjacent⟩
    exact retainedA.2 (p1218_stageThree_weakPair_subset_seeds seedState D selected (by simp))
  exact ⟨noAtom, noPair⟩

private theorem nonweak_fixed_tally_union_after_weakSeeds
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (U : data.incidence.proposition1217UD)
    {d : ℕ} (D : data.incidence.SplittingData d)
    (seedState L : Finset data.incidence.Atom) (later : U.state ⊆ seedState)
    (outside : U.lower ⊆ L \ data.incidence.proposition1218StageThreeWeakSeeds seedState D L) :
    let fixed := generalCutOutputData data wf U.stateᶜ false
    let atoms := generalCutOutputAtomEquiv data wf U.stateᶜ false
    let decode := fun a : fixed.incidence.Atom => (atoms a).val
    let W := p1218_actual_fixed_partition data wf U
    ∀ tally : fixed.incidence.proposition1217Tally,
      tally.start = Finset.univ → tally.fortyFourCount = 0 →
      (∀ sa ∈ tally.steps, fixed.incidence.PieceIsThirtyThreeB sa.1 sa.2 → sa.2 ⊆ W.lower) →
      ∃ T : data.incidence.proposition1217Tally,
        T.start = U.state ∧ T.steps = tally.steps.map (fun sa => (sa.1.image decode, sa.2.image decode)) ∧
        T.fourCount = tally.fourCount ∧ T.fortyFourCount = 0 ∧
        tally.steps.countP (fun sa => decide (fixed.incidence.PieceIsThirtyThree sa.1 sa.2)) ≤ nonweak_structural_count T ∧
        (∀ sa ∈ T.steps, data.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
          sa.2 ⊆ U.lower ∧ data.incidence.IsGoodPiece sa.1 sa.2 D) ∧
        (∀ sa ∈ T.steps, data.incidence.PieceIsThirtyThree sa.1 sa.2 →
          data.incidence.IsGoodPiece sa.1 sa.2 D ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
        nonweak_tally_B_nondegenerate T D := by
  intro fixed atoms decode W tally start no44 lower
  obtain ⟨T, tStart, steps, four, tNo44, gain, _shapes, reflected⟩ :=
    p1218_actual_fixed_tally_original_general data wf regular U.state tally start no44
  have current (sa : Finset data.incidence.Atom × Finset data.incidence.Atom)
      (member : sa ∈ T.steps) : sa.1 ⊆ U.state := tStart ▸
    proposition1217_state_subset_of_mem T.chain T.piece_subset T.head member
  have located : ∀ sa ∈ T.steps, data.incidence.PieceIsThirtyThreeB sa.1 sa.2 → sa.2 ⊆ U.lower := by
    intro sa member shape
    obtain ⟨sb, entry, equal, nativeB⟩ := reflected sa member shape
    intro a cut
    have image : a ∈ sb.2.image decode := by simpa only [equal] using cut
    obtain ⟨b, bCut, rfl⟩ := Finset.mem_image.mp image
    exact (Finset.mem_filter.mp (lower sb entry nativeB bCut)).2
  have goodB : ∀ sa ∈ T.steps, data.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
      data.incidence.IsGoodPiece sa.1 sa.2 D := by
    intro sa member shape
    exact p1218_after_weakSeeds_thirtyThreeB_good wf.linePathWellFormed wf.parentAcyclic
      regular noTwo wf.atomsHaveTwoTopPorts D seedState L ((current sa member).trans later)
      ((located sa member shape).trans outside) shape
  have allCredit : ∀ sa ∈ T.steps, data.incidence.PieceIsThirtyThree sa.1 sa.2 →
      data.incidence.IsGoodPiece sa.1 sa.2 D ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2 := by
    intro sa member shape
    by_cases typeA : data.incidence.PieceIsThirtyThreeA sa.1 sa.2
    · exact Or.inr typeA
    · exact Or.inl (goodB sa member ⟨shape, typeA⟩)
  have count : T.steps.countP (fun sa => decide (data.incidence.PieceIsThirtyThree sa.1 sa.2)) ≤
      nonweak_structural_count T := le_refl _
  have nondegenerate : nonweak_tally_B_nondegenerate T D := by
    intro sa member shape
    exact nonweak_after_weakSeeds_thirtyThreeB_nondegenerate D seedState L
      ((current sa member).trans later) ((located sa member shape).trans outside) shape
  exact ⟨T, tStart, steps, four, tNo44, gain ▸ count,
    fun sa member shape => ⟨located sa member shape, goodB sa member shape⟩, allCredit,
    nondegenerate⟩

private theorem nonweak_retained_stageFour_union_bounds
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (hbond : data.incidence.BondOrientationWellFormed) (U : data.incidence.proposition1217UD)
    (ud : data.incidence.proposition1217IsUDMolecule hbond U)
    (noTop : data.incidence.NoCTopFixedEndIn U.state U.upper)
    (proper : data.incidence.proposition1218StageThreeOvProper hbond U.state U.lower)
    (none : data.incidence.proposition1218SourceUpperTwoConnections U = ∅)
    {d : ℕ} (D : data.incidence.SplittingData d)
    (seedState L : Finset data.incidence.Atom) (later : U.state ⊆ seedState)
    (outside : U.lower ⊆ L \ data.incidence.proposition1218StageThreeWeakSeeds seedState D L)
    {rho3 cThree cFive : ℝ}
    (rhoNonnegative : 0 ≤ rho3)
    (initialGood : rho3 / 6 ≤ ((data.incidence.proposition1218GoodUDConnections U).card : ℝ))
    (initialFull : (data.incidence.proposition1217FullComponentNumber U : ℝ) ≤ 10 * cFive⁻¹ * rho3)
    (initialLower : (Nat.card {c : data.incidence.BondComponent U.lower //
      data.incidence.r106IsFullIn U.state (data.incidence.componentOfClass U.lower c)} : ℝ) ≤ cThree⁻¹ * rho3)
    (constants : 20 * cFive⁻¹ * rho3 ≤ rho3 / 42) :
    let fixed := generalCutOutputData data wf U.stateᶜ false
    let atoms := generalCutOutputAtomEquiv data wf U.stateᶜ false
    let decode := fun a : fixed.incidence.Atom => (atoms a).val
    ∃ (nativeT : fixed.incidence.proposition1217Tally) (T : data.incidence.proposition1217Tally)
      (last : MoleculeData) (V : last.incidence.proposition1217UD),
      nativeT.start = Finset.univ ∧ T.start = U.state ∧
      T.steps = nativeT.steps.map (fun sa => (sa.1.image decode, sa.2.image decode)) ∧
      T.fourCount = nativeT.fourCount ∧ T.fortyFourCount = 0 ∧
      (∀ sa ∈ T.steps, data.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
        sa.2 ⊆ U.lower ∧ data.incidence.IsGoodPiece sa.1 sa.2 D) ∧
      rho3 / 6 - 20 * cFive⁻¹ * rho3 ≤ ((last.incidence.proposition1218GoodUDConnections V).card : ℝ) ∧
      rho3 / 7 ≤ ((last.incidence.proposition1218GoodUDConnections V).card : ℝ) ∧
      (last.incidence.proposition1217FullComponentNumber V : ℝ) ≤ 10 * cFive⁻¹ * rho3 ∧
      ((upsilon d ^ (2 : ℕ) / 1000000 * rho3 ≤
          (last.incidence.proposition1218OvComponentNumber V.state (last.incidence.proposition1218MainudX1 V) : ℝ) ∧
        upsilon d ^ (2 : ℕ) / 10000000 * rho3 ≤ (nonweak_structural_count T : ℝ) ∧
        (T.fourCount : ℝ) ≤ (3 * cThree⁻¹ + 20 * cFive⁻¹) * rho3) ∨
      ((last.incidence.proposition1218OvComponentNumber V.state (last.incidence.proposition1218MainudX1 V) : ℝ) ≤
          upsilon d ^ (2 : ℕ) / 1000000 * rho3 ∧
        (last.incidence.proposition1218GoodUDConnections V).card ≤ 5 * nonweak_structural_count T +
          (last.incidence.proposition1217FullComponentNumber V +
            last.incidence.proposition1218OvComponentNumber V.state (last.incidence.proposition1218MainudX1 V)) ∧
        rho3 / 35 ≤ (nonweak_structural_count T : ℝ) ∧
        (T.fourCount : ℝ) ≤ (2 * cThree⁻¹ + 20 * cFive⁻¹ + upsilon d ^ (2 : ℕ) / 1000000) * rho3)) ∧
      nonweak_tally_B_nondegenerate T D := by
  intro fixed atoms decode
  let wfFixed := generalCutOutputData_wellFormed data wf U.stateᶜ false
  let native := wfFixed.linePathWellFormed.bondOrientation
  let W := p1218_actual_fixed_partition data wf U
  have regFixed := generalCutOutputData_isRegular data wf U.stateᶜ regular false
  have noTwoFixed := p1218_actual_output_noTwoOvSegments data wf noTwo U.stateᶜ false
  obtain ⟨udFixed, noTopFixed⟩ := p1218_actual_fixed_partition_isUD data wf regular U ud noTop
  have properFixed := p1218_actual_fixed_lower_proper data wf regular hbond U proper
  have noneFixed := p1218_actual_fixed_no_upperTwo data wf regular noTwo U ud noTop none
  have degree : ∀ a ∈ U.lower, 3 ≤ data.incidence.degreeIn U.state a := by
    intro a member
    have values := proper.2.1 a member
    omega
  have goodFixed : rho3 / 6 ≤ ((fixed.incidence.proposition1218GoodUDConnections W).card : ℝ) := by
    rw [p1218_actual_fixed_goodUD_card data wf regular hbond U degree]
    exact initialGood
  have fullFixed : (fixed.incidence.proposition1217FullComponentNumber W : ℝ) ≤ 10 * cFive⁻¹ * rho3 :=
    (Nat.cast_le.mpr (p1218_actual_fixed_full_upper_le data wf regular hbond U)).trans initialFull
  have lowerFixed : (Nat.card {c : fixed.incidence.BondComponent W.lower //
      fixed.incidence.r106IsFullIn W.state (fixed.incidence.componentOfClass W.lower c)} : ℝ) ≤ cThree⁻¹ * rho3 :=
    (Nat.cast_le.mpr (p1218_actual_fixed_full_layer_count_le data wf regular hbond U.state U.lower
      (proposition1217_lower_subset_state U))).trans initialLower
  obtain ⟨middle, wfMiddle, V, middleWhole, tallies, n, _trace,
    cleanup, terminal, nativeT, _cleanupStart, _cleanupNoB, _cleanupNo44, preCost,
    _terminalStart, _terminalNo44, _terminalLower, nativeStart, nativeNo44, nativeLower, nativeCost,
    _pairGain, exactCrossings, crossings, full, branch⟩ :=
    p1218_stageFour_original_raw_input_dichotomy fixed wfFixed regFixed noTwoFixed native W rfl
      udFixed noTopFixed properFixed noneFixed d rhoNonnegative goodFixed fullFixed lowerFixed constants
  let A := p1218_stageFour_detached_lower_carrier middle.incidence V.lower
  let free := generalCutOutputData middle wfMiddle Aᶜ true
  let final := p1218_stageFour_free_partition middle wfMiddle V middleWhole A
  obtain ⟨T, tStart, steps, four, no44, gain, goodB, _allCredit, nondegenerate⟩ :=
    nonweak_fixed_tally_union_after_weakSeeds data wf regular noTwo U D seedState L later outside
      nativeT nativeStart nativeNo44 nativeLower
  let pre := (tallies.map (fun entry => entry.2.fourCount)).sum + cleanup.fourCount
  have wholeCost : ((Finset.univ.filter (fun c : fixed.incidence.BondComponent Finset.univ =>
      ∀ a ∈ fixed.incidence.toyBondComponentAtoms Finset.univ c, fixed.incidence.degreeIn Finset.univ a = 4)).card : ℝ) ≤
      (fixed.incidence.proposition1217FullComponentNumber W : ℝ) +
        (Nat.card {c : fixed.incidence.BondComponent W.lower //
          fixed.incidence.r106IsFullIn W.state (fixed.incidence.componentOfClass W.lower c)} : ℝ) := by
    exact_mod_cast p1218_whole_full_components_le_layers fixed.incidence W rfl
  have preReal : (pre : ℝ) ≤ (2 * cThree⁻¹ + 10 * cFive⁻¹) * rho3 := by
    have supplied : (pre : ℝ) ≤
        ((Finset.univ.filter (fun c : fixed.incidence.BondComponent Finset.univ =>
          ∀ a ∈ fixed.incidence.toyBondComponentAtoms Finset.univ c, fixed.incidence.degreeIn Finset.univ a = 4)).card : ℝ) +
          (Nat.card {c : fixed.incidence.BondComponent W.lower //
            fixed.incidence.r106IsFullIn W.state (fixed.incidence.componentOfClass W.lower c)} : ℝ) := by
      exact_mod_cast preCost
    nlinarith
  have cost : T.fourCount = pre + terminal.fourCount := four.trans nativeCost
  have costReal : (T.fourCount : ℝ) = (pre : ℝ) + (terminal.fourCount : ℝ) := by exact_mod_cast cost
  refine ⟨nativeT, T, free, final, nativeStart, tStart, steps, four, no44, goodB,
    exactCrossings, crossings, full, ?_, nondegenerate⟩
  rcases branch with ⟨large, pairGain, terminalCost⟩ | ⟨small, pairGain, pairCount, terminalCost⟩
  · exact Or.inl ⟨large, pairGain.trans (Nat.cast_le.mpr gain), by nlinarith⟩
  · exact Or.inr ⟨small, pairGain.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 5 gain) _),
      pairCount.trans (Nat.cast_le.mpr gain), by nlinarith⟩

private theorem nonweak_small_arithmetic_with_prefix
    (d : ℕ) {rho cThree cFour cFive earlier G F : ℝ}
    (rhoNonneg : 0 ≤ rho) (cThreeNonneg : 0 ≤ cThree⁻¹)
    (fourBound : F ≤ (earlier + 2 * cThree⁻¹ + 20 * cFive⁻¹ + upsilon d ^ (2 : ℕ) / 1000000) * rho)
    (gain : rho / 35 ≤ G)
    (constants : cFour⁻¹ ≤ upsilon d / 2 * (upsilon d ^ (2 : ℕ) / 10000000) -
      (d : ℝ) * (earlier + 3 * cThree⁻¹ + 20 * cFive⁻¹)) :
    cFour⁻¹ * rho ≤ upsilon d / 2 * G - (d : ℝ) * F := by
  have positive := (upsilon_pos d).le
  have smallU := (upsilon_lt_one d).le
  have uSquared : upsilon d ^ (2 : ℕ) ≤ 1 := by nlinarith
  have uCubed : upsilon d ^ (3 : ℕ) ≤ upsilon d := by nlinarith
  have dimension := p1218_dimension_mul_upsilon_le_one d
  have dimensionSquared : (d : ℝ) * upsilon d ^ (2 : ℕ) ≤ upsilon d := by
    nlinarith [mul_le_mul_of_nonneg_right dimension positive]
  have scaleCube := mul_le_mul_of_nonneg_right uCubed rhoNonneg
  have scaleDimension := mul_le_mul_of_nonneg_right dimensionSquared rhoNonneg
  have weightedGain := mul_le_mul_of_nonneg_left gain positive
  have weightedFour := mul_le_mul_of_nonneg_left fourBound (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have hierarchy := mul_le_mul_of_nonneg_right constants rhoNonneg
  have lowerNonneg : 0 ≤ (d : ℝ) * cThree⁻¹ * rho :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg d) cThreeNonneg) rhoNonneg
  have positiveScale : 0 ≤ upsilon d * rho := mul_nonneg positive rhoNonneg
  nlinarith

private theorem nonweak_retained_prefix_union_equation1226
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (hbond : data.incidence.BondOrientationWellFormed)
    (U W : data.incidence.proposition1217UD)
    (P : data.incidence.proposition1217Run) (pStart : P.start = U.state) (pEnd : P.remaining = W.state)
    (pShapes : ∀ sa ∈ P.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
      data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2)
    (ud : data.incidence.proposition1217IsUDMolecule hbond W)
    (noTop : data.incidence.NoCTopFixedEndIn W.state W.upper)
    (proper : data.incidence.proposition1218StageThreeOvProper hbond W.state W.lower)
    (none : data.incidence.proposition1218SourceUpperTwoConnections W = ∅)
    {d : ℕ} (D : data.incidence.SplittingData d)
    (seedState L : Finset data.incidence.Atom) (later : W.state ⊆ seedState)
    (outside : W.lower ⊆ L \ data.incidence.proposition1218StageThreeWeakSeeds seedState D L)
    {rho3 cThree cFour cFive earlier : ℝ}
    (prefixCost : (P.fourCount : ℝ) ≤ earlier * rho3)
    (initialGood : rho3 / 6 ≤ ((data.incidence.proposition1218GoodUDConnections W).card : ℝ))
    (initialFull : (data.incidence.proposition1217FullComponentNumber W : ℝ) ≤ 10 * cFive⁻¹ * rho3)
    (initialLower : (Nat.card {c : data.incidence.BondComponent W.lower //
      data.incidence.r106IsFullIn W.state (data.incidence.componentOfClass W.lower c)} : ℝ) ≤ cThree⁻¹ * rho3)
    (constants : 20 * cFive⁻¹ * rho3 ≤ rho3 / 42)
    (rhoNonneg : 0 ≤ rho3) (cThreeNonneg : 0 ≤ cThree⁻¹)
    (hierarchy : cFour⁻¹ ≤ upsilon d / 2 * (upsilon d ^ (2 : ℕ) / 10000000) -
      (d : ℝ) * (earlier + 3 * cThree⁻¹ + 20 * cFive⁻¹)) :
    ∃ Q T : data.incidence.proposition1217Tally,
      Q.start = W.state ∧ T.start = U.state ∧ T.steps = P.steps ++ Q.steps ∧
      T.fourCount = P.fourCount + Q.fourCount ∧ T.fortyFourCount = 0 ∧
      (∀ sa ∈ T.steps, data.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
        sa.2 ⊆ W.lower ∧ data.incidence.IsGoodPiece sa.1 sa.2 D) ∧
      proposition1217Equation1226 d (nonweak_structural_count T) T.fourCount cFour rho3 ∧
      (T.fourCount : ℝ) ≤
        (earlier + 3 * cThree⁻¹ + 20 * cFive⁻¹ + upsilon d ^ (2 : ℕ) / 1000000) * rho3 ∧
      nonweak_tally_B_nondegenerate T D := by
  let M := data.incidence
  obtain ⟨_nativeT, Q, last, V, _nativeStart, qStart, _steps, _four, qNo44, qGoodB,
    _exactCrossings, _crossings, _full, branch, qNondegenerate⟩ :=
    nonweak_retained_stageFour_union_bounds data wf regular noTwo hbond W ud noTop proper none
      D seedState L later outside rhoNonneg initialGood initialFull initialLower constants
  have compatible : Q.start = P.remaining := qStart.trans pEnd.symm
  let T := P.appendTally Q compatible
  have four : T.fourCount = P.fourCount + Q.fourCount := proposition1217_appendTally_fourCount P Q compatible
  have gain : nonweak_structural_count Q ≤ nonweak_structural_count T := by
    change Q.steps.countP _ ≤ (P.steps ++ Q.steps).countP _
    rw [List.countP_append]
    exact Nat.le_add_left _ _
  have prefixNotB : ∀ sa ∈ P.steps, ¬ M.PieceIsThirtyThreeB sa.1 sa.2 := by
    intro sa member bad
    rcases pShapes sa member with two | three | single | pair
    · exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsTwo two)
        (M.pieceIsPairOfDegree_of_pieceIsThirtyThree bad.1)
    · exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsThree three)
        (M.pieceIsPairOfDegree_of_pieceIsThirtyThree bad.1)
    · exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsFour single)
        (M.pieceIsPairOfDegree_of_pieceIsThirtyThree bad.1)
    · exact bad.2 pair
  have prefixNo44 : P.steps.countP (fun sa => decide (M.PieceIsFortyFour sa.1 sa.2)) = 0 := by
    rw [List.countP_eq_zero]
    intro sa member
    simp only [decide_eq_true_eq]
    intro bad
    rcases pShapes sa member with two | three | single | pair
    · exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsTwo two)
        (M.pieceIsPairOfDegree_of_pieceIsFortyFour bad)
    · exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsThree three)
        (M.pieceIsPairOfDegree_of_pieceIsFortyFour bad)
    · exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsFour single)
        (M.pieceIsPairOfDegree_of_pieceIsFortyFour bad)
    · exact M.false_of_pieceIsPairOfDegree (M.pieceIsPairOfDegree_of_pieceIsThirtyThree pair.1)
        (M.pieceIsPairOfDegree_of_pieceIsFortyFour bad) (by decide)
  have no44 : T.fortyFourCount = 0 := by
    change (P.steps ++ Q.steps).countP (fun sa => decide (M.PieceIsFortyFour sa.1 sa.2)) = 0
    rw [List.countP_append, prefixNo44, Nat.zero_add]
    exact qNo44
  have goodB : ∀ sa ∈ T.steps, M.PieceIsThirtyThreeB sa.1 sa.2 →
      sa.2 ⊆ W.lower ∧ M.IsGoodPiece sa.1 sa.2 D := by
    intro sa member shape
    rcases List.mem_append.mp member with earlier | later
    · exact False.elim (prefixNotB sa earlier shape)
    · exact qGoodB sa later shape
  have nondegenerate : nonweak_tally_B_nondegenerate T D := by
    intro sa member shape
    rcases List.mem_append.mp member with earlier | later
    · exact False.elim (prefixNotB sa earlier shape)
    · exact qNondegenerate sa later shape
  have costReal : (T.fourCount : ℝ) = (P.fourCount : ℝ) + (Q.fourCount : ℝ) := by exact_mod_cast four
  have goodReal : (nonweak_structural_count Q : ℝ) ≤ (nonweak_structural_count T : ℝ) := Nat.cast_le.mpr gain
  have equation : proposition1217Equation1226 d (nonweak_structural_count T) T.fourCount cFour rho3 := by
    unfold proposition1217Equation1226 proposition1217Gain
    rcases branch with ⟨_large, terminalGain, terminalCost⟩ | ⟨_small, _pairGain, terminalGain, terminalCost⟩
    · have totalGain := terminalGain.trans goodReal
      have totalFour : (T.fourCount : ℝ) ≤ (earlier + 3 * cThree⁻¹ + 20 * cFive⁻¹) * rho3 := by nlinarith
      have weightedGain := mul_le_mul_of_nonneg_left totalGain (div_nonneg (upsilon_pos d).le (by norm_num : (0 : ℝ) ≤ 2))
      have weightedFour := mul_le_mul_of_nonneg_left totalFour (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
      have weightedHierarchy := mul_le_mul_of_nonneg_right hierarchy rhoNonneg
      nlinarith
    · have totalFour : (T.fourCount : ℝ) ≤
          (earlier + 2 * cThree⁻¹ + 20 * cFive⁻¹ + upsilon d ^ (2 : ℕ) / 1000000) * rho3 := by nlinarith
      exact nonweak_small_arithmetic_with_prefix d rhoNonneg cThreeNonneg totalFour
        (terminalGain.trans goodReal) hierarchy
  have independentFour : (T.fourCount : ℝ) ≤
      (earlier + 3 * cThree⁻¹ + 20 * cFive⁻¹ + upsilon d ^ (2 : ℕ) / 1000000) * rho3 := by
    have thirdNonnegative : 0 ≤ cThree⁻¹ * rho3 := mul_nonneg cThreeNonneg rhoNonneg
    have paddingNonnegative : 0 ≤ upsilon d ^ (2 : ℕ) / 1000000 * rho3 :=
      mul_nonneg (by positivity) rhoNonneg
    rcases branch with ⟨_large, _terminalGain, terminalCost⟩ |
      ⟨_small, _pairGain, _terminalGain, terminalCost⟩
    · nlinarith
    · nlinarith
  exact ⟨Q, T, qStart, pStart, rfl, four, no44, goodB, equation, independentFour,
    nondegenerate⟩

private theorem nonweak_stagesOneSix_union_equation1226
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    {hbond : data.incidence.BondOrientationWellFormed} (U : data.incidence.proposition1217UD)
    {rho3 cTwo cThree cFour cFive : ℝ}
    (red : data.incidence.proposition1217ReductionTwo hbond U rho3 cFive)
    (small : ((data.incidence.proposition1218SourceUpperTwoConnections U).card : ℝ) ≤ cTwo⁻¹ * rho3)
    (lowerSmall : (data.incidence.bondComponentNumber U.lower : ℝ) < cThree⁻¹ * rho3)
    {d : ℕ} (D : data.incidence.SplittingData d)
    (weakSmall : (data.incidence.definition1216WeakDegeneracyCount D U.lower : ℝ) < cTwo⁻¹ * rho3)
    (stageOneConstants : 2 * cTwo⁻¹ * rho3 ≤ rho3 / 20)
    (stageThreeConstants : proposition1218SelectLossCoefficient d * cTwo⁻¹ * rho3 ≤ rho3 / 30)
    (stageFourConstants : 20 * cFive⁻¹ * rho3 ≤ rho3 / 42)
    (rhoNonneg : 0 ≤ rho3) (cThreeNonneg : 0 ≤ cThree⁻¹)
    (hierarchy : cFour⁻¹ ≤ upsilon d / 2 * (upsilon d ^ (2 : ℕ) / 10000000) -
      (d : ℝ) * (3 * cTwo⁻¹ + 3 * cThree⁻¹ + 20 * cFive⁻¹))
    (largeCost : cThree⁻¹ * rho3 + 10 * cFive⁻¹ * rho3 ≤ cTwo⁻¹ * rho3)
    (largeGain : cFour⁻¹ ≤ upsilon d / 20 * ((10 / upsilon d) ^ (4 : ℕ) * cTwo⁻¹) -
      (d : ℝ) * (2 * cTwo⁻¹ + 0)) :
    let M := data.incidence
    ∃ (R : M.proposition1217Run) (V : M.proposition1217UD) (T : M.proposition1217Tally),
      R.start = U.state ∧ R.remaining = V.state ∧ V.state ⊆ U.state ∧
      M.proposition1217IsCanonicalUD hbond V ∧ T.start = U.state ∧
      T.steps.take R.steps.length = R.steps ∧ T.fortyFourCount = 0 ∧
      (∀ sa ∈ T.steps, M.PieceIsThirtyThreeB sa.1 sa.2 → M.IsGoodPiece sa.1 sa.2 D) ∧
      proposition1217Equation1226 d (nonweak_structural_count T) T.fourCount cFour rho3 ∧
      (T.fourCount : ℝ) ≤
        (3 * cTwo⁻¹ + 3 * cThree⁻¹ + 20 * cFive⁻¹ + upsilon d ^ (2 : ℕ) / 1000000) * rho3 ∧
      nonweak_tally_B_nondegenerate T D := by
  intro M
  obtain ⟨R, V, largeRun, largeT, rStart, rEnd, vInside, _vUpper, vLower, canonical,
    singletons, _qStart, _qEnd, _qTrace, largeStart, largePrefix, _largeFour, _largePair,
    largeNoB, largeNo44, largeCount, _largeRho, _largeAmbient, largeCostCallback, _largeFinish,
    none, rFour, full, good, _weakSeeds⟩ :=
    proposition1218_stageOne_exists_source_weak_seeds wf.linePathWellFormed wf.parentAcyclic
      regular wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts noTwo U red small stageOneConstants
  by_cases large : (10 / upsilon d) ^ (4 : ℕ) * cTwo⁻¹ * rho3 ≤
      (M.proposition1218OvComponentNumber V.state (M.proposition1218StageTwoZ0 V.state V.lower) : ℝ)
  · have pairCredit := nonweak_pair_count_le_structural largeT
    have raw : (M.proposition1218OvComponentNumber V.state
        (M.proposition1218StageTwoZ0 V.state V.lower) : ℝ) ≤
        10 * (nonweak_structural_count largeT : ℝ) := by
      have counted : (M.proposition1218OvComponentNumber V.state
          (M.proposition1218StageTwoZ0 V.state V.lower) : ℝ) / 10 ≤
          (nonweak_structural_count largeT : ℝ) :=
        largeCount.trans (Nat.cast_le.mpr pairCredit)
      linarith
    have equation : proposition1217Equation1226 d (nonweak_structural_count largeT)
        largeT.fourCount cFour rho3 :=
      proposition1218_threeCompBranch_equation1226 rhoNonneg large raw
        (full := largeT.fourCount) (earlierFours := 0) (a := 2 * cTwo⁻¹) (c := 0)
        (by omega) (largeCostCallback cThree (not_le_of_gt lowerSmall) largeCost)
        (by simp) largeGain
    have largeFour : (largeT.fourCount : ℝ) ≤ 2 * cTwo⁻¹ * rho3 :=
      largeCostCallback cThree (not_le_of_gt lowerSmall) largeCost
    have twoNonnegative : 0 ≤ cTwo⁻¹ * rho3 := (Nat.cast_nonneg R.fourCount).trans rFour
    have thirdNonnegative : 0 ≤ cThree⁻¹ * rho3 := mul_nonneg cThreeNonneg rhoNonneg
    have fiveNonnegative : 0 ≤ cFive⁻¹ * rho3 := by
      have sourceFull := red.fullComponents
      have fullNonnegative : 0 ≤ (M.proposition1217FullComponentNumber U : ℝ) := Nat.cast_nonneg _
      linarith
    have paddingNonnegative : 0 ≤ upsilon d ^ (2 : ℕ) / 1000000 * rho3 :=
      mul_nonneg (by positivity) rhoNonneg
    have independentFour : (largeT.fourCount : ℝ) ≤
        (3 * cTwo⁻¹ + 3 * cThree⁻¹ + 20 * cFive⁻¹ + upsilon d ^ (2 : ℕ) / 1000000) * rho3 := by
      nlinarith
    refine ⟨R, V, largeT, rStart, rEnd, vInside, canonical, largeStart, ?_,
      largeNo44, ?_, equation, independentFour, ?_⟩
    · have prefixLaw := congrArg (List.take R.steps.length) largePrefix
      simpa only [List.take_take, Nat.min_eq_left (Nat.le_add_right _ _), List.take_left] using prefixLaw
    · intro sa member shape
      exact False.elim ((List.countP_eq_zero.mp largeNoB sa member) (decide_eq_true shape))
    · intro sa member shape
      exact False.elim ((List.countP_eq_zero.mp largeNoB sa member) (decide_eq_true shape))
  · have smallZ := le_of_lt (lt_of_not_ge large)
    obtain ⟨family, n, cuts, Q, K, P, f, parts, _output, pStart, pEnd, pSteps, _pFour,
      _pBound, pShapes, wInside, _wUpper, _wLower, outside, ud, noTop, proper, wNone, wFull,
      lowerFull, _laterGood, budget, _nativeExecutions⟩ :=
      p1218_stageThree_actual_source_after_stageOne data wf regular noTwo U R V
        rStart rEnd vInside vLower canonical none rFour full good singletons D
    let W := (V.afterFreeCut (family.biUnion id)).afterFreeCut cuts.toFinset
    obtain ⟨prefixCost, wGood⟩ := budget weakSmall smallZ stageThreeConstants
    have lowerBudget : (Nat.card {c : M.BondComponent W.lower //
        M.r106IsFullIn W.state (M.componentOfClass W.lower c)} : ℝ) ≤ cThree⁻¹ * rho3 :=
      (Nat.cast_le.mpr lowerFull).trans lowerSmall.le
    obtain ⟨tail, T, _tailStart, tStart, tSteps, _cost, no44, goodB, equation,
      independentFour, nondegenerate⟩ :=
      nonweak_retained_prefix_union_equation1226 data wf regular noTwo hbond U W
        P pStart pEnd pShapes ud noTop proper wNone D V.state V.lower wInside outside
        prefixCost wGood wFull lowerBudget stageFourConstants rhoNonneg cThreeNonneg hierarchy
    refine ⟨R, V, T, rStart, rEnd, vInside, canonical, tStart, ?_, no44,
      fun sa member shape => (goodB sa member shape).2, equation, independentFour,
      nondegenerate⟩
    simp only [tSteps, pSteps, List.append_assoc, List.take_left]

private theorem nonweak_stagesOneSix_union_original_powers
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    {hbond : data.incidence.BondOrientationWellFormed} (U : data.incidence.proposition1217UD)
    {rho3 cTwo cThree cFour cFive : ℝ}
    (threePower : cThree = cTwo ^ (100 : ℕ)) (fourPower : cFour = cThree ^ (100 : ℕ))
    (fivePower : cFive = cFour ^ (100 : ℕ))
    (red : data.incidence.proposition1217ReductionTwo hbond U rho3 cFive)
    (small : ((data.incidence.proposition1218SourceUpperTwoConnections U).card : ℝ) ≤ cTwo⁻¹ * rho3)
    (lowerSmall : (data.incidence.bondComponentNumber U.lower : ℝ) < cThree⁻¹ * rho3)
    {d : ℕ} (D : data.incidence.SplittingData d)
    (weakSmall : (data.incidence.definition1216WeakDegeneracyCount D U.lower : ℝ) < cTwo⁻¹ * rho3)
    (rhoNonneg : 0 ≤ rho3)
    (large : max (2 * max 840 ((1 + 23 * (d : ℝ)) /
      (upsilon d / 2 * (upsilon d ^ (2 : ℕ) / 10000000))))
      (30 * proposition1218SelectLossCoefficient d) ≤ cTwo) :
    let M := data.incidence
    ∃ (R : M.proposition1217Run) (V : M.proposition1217UD) (T : M.proposition1217Tally),
      R.start = U.state ∧ R.remaining = V.state ∧ V.state ⊆ U.state ∧
      M.proposition1217IsCanonicalUD hbond V ∧ T.start = U.state ∧
      T.steps.take R.steps.length = R.steps ∧ T.fortyFourCount = 0 ∧
      (∀ sa ∈ T.steps, M.PieceIsThirtyThreeB sa.1 sa.2 → M.IsGoodPiece sa.1 sa.2 D) ∧
      proposition1217Equation1226 d (nonweak_structural_count T) T.fourCount cFour rho3 ∧
      (T.fourCount : ℝ) ≤
        (3 * cTwo⁻¹ + 3 * cThree⁻¹ + 20 * cFive⁻¹ + upsilon d ^ (2 : ℕ) / 1000000) * rho3 ∧
      nonweak_tally_B_nondegenerate T D := by
  subst cThree
  subst cFour
  subst cFive
  obtain ⟨_twoPositive, threePositive, _fourPositive, _fivePositive,
    stageOneConstants, stageThreeConstants, stageFourConstants, hierarchy⟩ :=
    p1218_stagesOneSix_constants_of_original_powers d rhoNonneg large
  have baseLarge : 2 * max 840 ((1 + 23 * (d : ℝ)) /
      (upsilon d / 2 * (upsilon d ^ (2 : ℕ) / 10000000))) ≤ cTwo := (le_max_left _ _).trans large
  have floor : (840 : ℝ) ≤ max 840 ((1 + 23 * (d : ℝ)) /
      (upsilon d / 2 * (upsilon d ^ (2 : ℕ) / 10000000))) := le_max_left _ _
  have twoLarge : 12 ≤ cTwo := by linarith
  obtain ⟨largeCost, largeGain⟩ := p1218_stageTwo_constants_of_original_powers d rhoNonneg twoLarge
  exact nonweak_stagesOneSix_union_equation1226 data wf regular noTwo U red small lowerSmall D
    weakSmall stageOneConstants stageThreeConstants stageFourConstants rhoNonneg
    (inv_pos.mpr threePositive).le hierarchy largeCost largeGain

private theorem nonweak_current_native_union_tail
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (noTwo : data.incidence.NoTwoOvSegments) (hbond : data.incidence.BondOrientationWellFormed)
    (V : data.incidence.proposition1217UD) (G : ℕ)
    {rho cTwo cThree cFour cFive : ℝ}
    (threePower : cThree = cTwo ^ (100 : ℕ)) (fourPower : cFour = cThree ^ (100 : ℕ))
    (fivePower : cFive = cFour ^ (100 : ℕ))
    (currentReduction : data.incidence.proposition1217ReductionTwo hbond V rho cFive)
    {d : ℕ} (D : data.incidence.SplittingData d)
    (rhoNonnegative : 0 ≤ rho)
    (alternative : data.incidence.proposition1217RemainingAlternative D V.lower G cTwo cThree rho)
    (large : max (max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ (3 : ℕ) / 512)))
      (max (2 * max 840 ((1 + 23 * (d : ℝ)) /
        (upsilon d / 2 * (upsilon d ^ (2 : ℕ) / 10000000))))
        (30 * proposition1218SelectLossCoefficient d)) ≤ cTwo) :
    let F := generalCutOutputData data wf V.stateᶜ false
    let native := (generalCutOutputData_wellFormed data wf V.stateᶜ false).linePathWellFormed.bondOrientation
    let W := p1218_actual_fixed_partition data wf V
    F.incidence.proposition1217ReductionTwo native W rho cFive →
    G ≤ F.incidence.bondComponentNumber W.lower →
    ∃ T : data.incidence.proposition1217Tally, T.start = V.state ∧
      T.fortyFourCount = 0 ∧
      (∀ sa ∈ T.steps, data.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
        data.incidence.IsGoodPiece sa.1 sa.2 D) ∧
      proposition1217Equation1226 d (nonweak_structural_count T) T.fourCount cFour rho ∧
      (cFour⁻¹ * rho ≤ proposition1217Gain d
          T.toproposition1217Run.thirtyThreeACount T.fourCount ∨
        (T.fourCount : ℝ) ≤
          (3 * cTwo⁻¹ + 3 * cThree⁻¹ + 20 * cFive⁻¹ + upsilon d ^ (2 : ℕ) / 1000000) * rho) ∧
      nonweak_tally_B_nondegenerate T D := by
  intro F native W nativeReduction nativeG
  let M := data.incidence
  by_cases sourceCase : cThree⁻¹ * rho ≤ (F.incidence.bondComponentNumber W.lower : ℝ) ∨
      cTwo⁻¹ * rho ≤ ((F.incidence.proposition1218SourceUpperTwoConnections W).card : ℝ)
  · have wfF := generalCutOutputData_wellFormed data wf V.stateᶜ false
    have regF := generalCutOutputData_isRegular data wf V.stateᶜ regular false
    have noTwoF := p1218_actual_output_noTwoOvSegments data wf noTwo V.stateᶜ false
    obtain ⟨nativeT, nativeStart, nativeNoB, nativeNo44, nativeGain⟩ :=
      p133_native_original_pair_gain F wfF regF noTwoF W rfl threePower fourPower fivePower
        nativeReduction d rhoNonnegative sourceCase ((le_max_left _ _).trans large)
    obtain ⟨T, start, _steps, four, pairCount, noB, no44⟩ :=
      p133_actual_fixed_tally_exact_pair_replay data wf regular V.state nativeT
        nativeStart nativeNoB nativeNo44
    have pairCredit := nonweak_pair_count_le_structural T
    have nativeCredit : nativeT.toproposition1217Run.thirtyThreeACount ≤ nonweak_structural_count T := by
      change nativeT.steps.countP _ ≤ _
      rw [← pairCount]
      exact pairCredit
    have weighted := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr nativeCredit)
      (show 0 ≤ upsilon d / 2 from div_nonneg (upsilon_pos d).le (by norm_num))
    have equation : proposition1217Equation1226 d (nonweak_structural_count T) T.fourCount cFour rho := by
      unfold proposition1217Equation1226 proposition1217Gain
      rw [four]
      linarith
    have rawPairGain : cFour⁻¹ * rho ≤ proposition1217Gain d
        T.toproposition1217Run.thirtyThreeACount T.fourCount := by
      change T.toproposition1217Run.thirtyThreeACount =
        nativeT.toproposition1217Run.thirtyThreeACount at pairCount
      unfold proposition1217Gain
      rw [four, pairCount]
      exact nativeGain
    refine ⟨T, start, no44, ?_, equation, Or.inl rawPairGain, ?_⟩
    · intro sa member shape
      exact False.elim ((List.countP_eq_zero.mp noB sa member) (decide_eq_true shape))
    · intro sa member shape
      exact False.elim ((List.countP_eq_zero.mp noB sa member) (decide_eq_true shape))
  · have lowerSmallNative : (F.incidence.bondComponentNumber W.lower : ℝ) < cThree⁻¹ * rho :=
      lt_of_not_ge (fun h => sourceCase (Or.inl h))
    have lowerSmall : (M.bondComponentNumber V.lower : ℝ) < cThree⁻¹ * rho :=
      lt_of_le_of_lt (Nat.cast_le.mpr (p1218_actual_fixed_lower_component_count_le
        data wf regular hbond V)) lowerSmallNative
    have upperSmallNative : ((F.incidence.proposition1218SourceUpperTwoConnections W).card : ℝ) < cTwo⁻¹ * rho :=
      lt_of_not_ge (fun h => sourceCase (Or.inr h))
    have upperCount := p1218_actual_fixed_sourceUpperTwo_card data wf regular noTwo V
      currentReduction.canonical.1.2.2.2.2
    have upperSmall : ((M.proposition1218SourceUpperTwoConnections V).card : ℝ) ≤ cTwo⁻¹ * rho := by
      exact (Nat.cast_le.mpr upperCount.ge).trans upperSmallNative.le
    have weakSmall : (M.definition1216WeakDegeneracyCount D V.lower : ℝ) < cTwo⁻¹ * rho := by
      rcases alternative with manyG | fewWeak
      · exact False.elim ((not_le_of_gt lowerSmallNative) (manyG.trans (Nat.cast_le.mpr nativeG)))
      · exact fewWeak
    obtain ⟨_stageOne, _stageOneUD, T, _start, _end, _inside, _canonical,
      tStart, _prefix, no44, goodB, equation, independentFour, nondegenerate⟩ :=
      nonweak_stagesOneSix_union_original_powers data wf regular noTwo V threePower fourPower fivePower
        currentReduction upperSmall lowerSmall D weakSmall rhoNonnegative
        ((le_max_right _ _).trans large)
    exact ⟨T, tStart, no44, goodB, equation, Or.inr independentFour, nondegenerate⟩


private theorem nonweak_numeric_prefix_union_append
    {M : RawIncidence} (R : M.proposition1217Run)
    (shapes : ∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨
      M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2)
    (T : M.proposition1217Tally) (middle : T.start = R.remaining)
    (no44 : T.fortyFourCount = 0) {d : ℕ} (D : M.SplittingData d)
    (goodB : ∀ sa ∈ T.steps, M.PieceIsThirtyThreeB sa.1 sa.2 → M.IsGoodPiece sa.1 sa.2 D)
    {cTwo cThree cFour cFive rho : ℝ}
    (cost : (R.fourCount : ℝ) ≤ 20 * cFive⁻¹ * rho)
    (gain : proposition1217Equation1226 d (nonweak_structural_count T) T.fourCount cFour rho)
    (certificate : cFour⁻¹ * rho ≤ proposition1217Gain d
        T.toproposition1217Run.thirtyThreeACount T.fourCount ∨
      (T.fourCount : ℝ) ≤
        (3 * cTwo⁻¹ + 3 * cThree⁻¹ + 20 * cFive⁻¹ + upsilon d ^ (2 : ℕ) / 1000000) * rho)
    (nondegenerate : nonweak_tally_B_nondegenerate T D) :
    let P := R.appendTally T middle
    P.start = R.start ∧ P.steps = R.steps ++ T.steps ∧
      P.fourCount = R.fourCount + T.fourCount ∧
      (P.fourCount : ℝ) ≤ (T.fourCount : ℝ) + 20 * cFive⁻¹ * rho ∧
      nonweak_structural_count T ≤ nonweak_structural_count P ∧ P.fortyFourCount = 0 ∧
      (∀ sa ∈ P.steps, M.PieceIsThirtyThreeB sa.1 sa.2 → M.IsGoodPiece sa.1 sa.2 D) ∧
      (cFour⁻¹ - (d : ℝ) * (20 * cFive⁻¹)) * rho ≤
        proposition1217Gain d (nonweak_structural_count P) P.fourCount ∧
      ((cFour⁻¹ - (d : ℝ) * (20 * cFive⁻¹)) * rho ≤ proposition1217Gain d
          P.toproposition1217Run.thirtyThreeACount P.fourCount ∨
        (P.fourCount : ℝ) ≤
          (3 * cTwo⁻¹ + 3 * cThree⁻¹ + 40 * cFive⁻¹ + upsilon d ^ (2 : ℕ) / 1000000) * rho) ∧
      nonweak_tally_B_nondegenerate P D := by
  intro P
  have prefixShapes : ∀ sa ∈ R.steps,
      ¬ M.PieceIsThirtyThreeB sa.1 sa.2 ∧ ¬ M.PieceIsFortyFour sa.1 sa.2 := by
    intro sa member
    rcases shapes sa member with two | three | four | pair
    · constructor
      · intro bad
        exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsTwo two)
          (M.pieceIsPairOfDegree_of_pieceIsThirtyThree bad.1)
      · intro bad
        exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsTwo two)
          (M.pieceIsPairOfDegree_of_pieceIsFortyFour bad)
    · constructor
      · intro bad
        exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsThree three)
          (M.pieceIsPairOfDegree_of_pieceIsThirtyThree bad.1)
      · intro bad
        exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsThree three)
          (M.pieceIsPairOfDegree_of_pieceIsFortyFour bad)
    · constructor
      · intro bad
        exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsFour four)
          (M.pieceIsPairOfDegree_of_pieceIsThirtyThree bad.1)
      · intro bad
        exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsFour four)
          (M.pieceIsPairOfDegree_of_pieceIsFortyFour bad)
    · exact ⟨fun bad => bad.2 pair, fun bad => M.false_of_pieceIsPairOfDegree
        (M.pieceIsPairOfDegree_of_pieceIsThirtyThree pair.1)
        (M.pieceIsPairOfDegree_of_pieceIsFortyFour bad) (by decide)⟩
  have four : P.fourCount = R.fourCount + T.fourCount :=
    proposition1217_appendTally_fourCount R T middle
  have count : nonweak_structural_count T ≤ nonweak_structural_count P := by
    change T.steps.countP _ ≤ (R.steps ++ T.steps).countP _
    rw [List.countP_append]
    exact Nat.le_add_left _ _
  have numericFour : (P.fourCount : ℝ) ≤ (T.fourCount : ℝ) + 20 * cFive⁻¹ * rho := by
    rw [four, Nat.cast_add]
    linarith
  refine ⟨rfl, rfl, four, numericFour, count,
    q1217_appendTally_fortyFourCount_eq_zero R T middle
      (fun sa member => (prefixShapes sa member).2) no44,
    q1217_appendTally_thirtyThreeB_good R T middle
      (fun sa member shape => False.elim ((prefixShapes sa member).1 shape)) goodB, ?_, ?_, ?_⟩
  · have positive := upsilon_pos d
    have weighted := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr count)
      (show 0 ≤ upsilon d / 2 by positivity)
    have weightedCost := mul_le_mul_of_nonneg_left numericFour (Nat.cast_nonneg d)
    unfold proposition1217Equation1226 proposition1217Gain at gain
    unfold proposition1217Gain
    nlinarith
  · rcases certificate with rawPairGain | independentFour
    · apply Or.inl
      have pairCount : T.toproposition1217Run.thirtyThreeACount ≤
          P.toproposition1217Run.thirtyThreeACount := by
        change T.steps.countP _ ≤ (R.steps ++ T.steps).countP _
        rw [List.countP_append]
        exact Nat.le_add_left _ _
      have weighted := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr pairCount)
        (show 0 ≤ upsilon d / 2 from div_nonneg (upsilon_pos d).le (by norm_num))
      have weightedCost := mul_le_mul_of_nonneg_left numericFour (Nat.cast_nonneg d)
      unfold proposition1217Gain at rawPairGain ⊢
      nlinarith
    · apply Or.inr
      nlinarith
  · intro sa member shape
    rcases List.mem_append.mp member with earlier | later
    · exact False.elim ((prefixShapes sa earlier).1 shape)
    · exact nondegenerate sa later shape


/-- The genuine bounded-error physical selection's SOME-lower nonweak
branch constructs ONE complete tally on its SAME literal free band. The
credit is exactly good-or-33A under that tally's actual physical history.
Its same-tally alternative preserves raw 33A gain from Proposition 13.3,
or the independently produced stages 1--6 Four count, including cleanup.
The final conjunct preserves weak-atom and weak-pair exclusion on every
literal B step at that same actual datum, for later physical admissibility.
No assertion of normal-only output, half-band gain, or final rate is made. -/
theorem q1217_initialGain_some_nonweak_static_thirtyThree_physical_source_of_source_clauses_with_budget_layers
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (sourceLowest : M.data.layers.bounds.ellLo = 1)
    (sourceClauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (one : AtomLayer M.data.layers.bounds)
    (budgetLayers : Finset (AtomLayer M.data.layers.bounds))
    (trace : ODeletionPrefix M.data N.data)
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
    (full : N.data.IsFull) (reduction : q1213OriginalReduction M K)
    (seven : 2 ≤ K.cSeven)
    (numericConstants : b1213ConstantRelations K (q1213BoundaryIndex sel.boundary + 1)
      sel.thinIndex lower.exponent parameters.recollisionCap)
    (thinConstants : C1215Constants N.data.layers.bounds parameters.recollisionCap K)
    (lowerLayer : ThinLayer N.data.layers.bounds) (selected : lower.zetaD = some lowerLayer)
    (d : ℕ) (originalD : M.data.incidence.SplittingData d)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (contact : ∀ atom : M.data.incidence.Atom,
      ((fun edge => (originalD.x edge, originalD.v edge)), originalD.t) ∈
        (presentations atom).definition73RegularContactStateSet originalD.eps)
    (cTwo cThree cFour : ℝ)
    (threePower : cThree = cTwo ^ (100 : ℕ))
    (fourPower : cFour = cThree ^ (100 : ℕ))
    (fivePower : K.cFive = cFour ^ (100 : ℕ))
    (large : max (max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ (3 : ℕ) / 512)))
      (max (2 * max 840 ((1 + 23 * (d : ℝ)) /
        (upsilon d / 2 * (upsilon d ^ (2 : ℕ) / 10000000))))
        (30 * proposition1218SelectLossCoefficient d)) ≤ cTwo) :
    let D := q1218_actual_prefix_splittingData trace originalD
    let Y := proposition1213Y R N.wellFormed.bondOrientation (q1213BoundaryLines N sel.boundary)
      sel.lineSet (some lowerLayer) sel.zetaU
    let originalV := N.data.incidence.definition1214LayerV N.wellFormed.bondOrientation
      R lowerLayer sel.zetaU Y
    let G := N.data.incidence.definition1214LayerG N.wellFormed.bondOrientation
      R lowerLayer sel.zetaU Y
    let A := R.atomsThinIcc lowerLayer sel.zetaU
    let band := generalCutOutputData N.data N.wellFormed A true
    let atoms := generalCutOutputAtomEquiv N.data N.wellFormed A true
    let ports := generalCutOutputPortEquiv N.data N.wellFormed A true
    let bandD := p1218_actual_output_splittingData N.data N.wellFormed A true D
    ¬ ((G : ℝ) ≤ cThree⁻¹ * (lower.rhoThird : ℝ) ∧
      cTwo⁻¹ * (lower.rhoThird : ℝ) ≤
        (N.data.incidence.definition1216WeakDegeneracyCount D originalV : ℝ)) →
    ∃ (prefixRun : band.incidence.proposition1217Run)
        (tail complete : band.incidence.proposition1217Tally),
      prefixRun.start = Finset.univ ∧ tail.start = prefixRun.remaining ∧
      complete.start = Finset.univ ∧ complete.steps = prefixRun.steps ++ tail.steps ∧
      complete.fourCount = prefixRun.fourCount + tail.fourCount ∧
      (prefixRun.fourCount : ℝ) ≤ 20 * K.cFive⁻¹ * (lower.rhoThird : ℝ) ∧
      (∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom, sa ∈ prefixRun.steps →
        band.incidence.PieceIsTwo sa.1 sa.2 ∨ band.incidence.PieceIsThree sa.1 sa.2 ∨
        band.incidence.PieceIsFour sa.1 sa.2 ∨ band.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      complete.fortyFourCount = 0 ∧
      let actual := q1217_actual_tally_splittingData bandD complete
      (∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom, sa ∈ complete.steps →
        band.incidence.PieceIsThirtyThreeB sa.1 sa.2 → band.incidence.IsGoodPiece sa.1 sa.2 actual) ∧
      (cFour⁻¹ - (d : ℝ) * (20 * K.cFive⁻¹)) * (lower.rhoThird : ℝ) ≤
        proposition1217Gain d
          (complete.steps.countP (fun sa => decide
            (band.incidence.IsGoodPiece sa.1 sa.2 actual ∨ band.incidence.PieceIsThirtyThreeA sa.1 sa.2)))
          complete.fourCount ∧
      (cFour⁻¹ - (d : ℝ) * (20 * K.cFive⁻¹)) * (lower.rhoThird : ℝ) ≤
        proposition1217Gain d
          (complete.steps.countP (fun sa => decide
            (band.incidence.PieceIsThirtyThree sa.1 sa.2))) complete.fourCount ∧
      ((cFour⁻¹ - (d : ℝ) * (20 * K.cFive⁻¹)) * (lower.rhoThird : ℝ) ≤
          proposition1217Gain d complete.toproposition1217Run.thirtyThreeACount complete.fourCount ∨
        (complete.fourCount : ℝ) ≤
          (3 * cTwo⁻¹ + 3 * cThree⁻¹ + 40 * K.cFive⁻¹ + upsilon d ^ (2 : ℕ) / 1000000) *
            (lower.rhoThird : ℝ)) ∧
      actual.eps = originalD.eps ∧
      (∀ atom : band.incidence.Atom,
        actual.t atom = originalD.t (trace.retainedAtomEmbedding (atoms atom).val)) ∧
      (∀ atom : band.incidence.Atom,
        actual.layer atom = originalD.layer (trace.retainedAtomEmbedding (atoms atom).val)) ∧
      (∀ edge : band.incidence.Edge, (actual.x edge, actual.v edge) =
        p1218_actual_output_phase_reader N.data N.wellFormed A true d
          (fun edge => (D.x edge, D.v edge)) edge) ∧
      (∀ port : band.incidence.Port,
        (actual.x (band.incidence.portEdge port), actual.v (band.incidence.portEdge port)) =
        (originalD.x (M.data.incidence.portEdge
          (q1218_actual_prefix_portEmbedding trace (ports port).val)),
          originalD.v (M.data.incidence.portEdge
            (q1218_actual_prefix_portEmbedding trace (ports port).val)))) ∧
      actual.initialLink = bandD.initialLink ∧
      (∀ B C : Finset band.incidence.Atom, actual.precedesCut B C ↔
        band.incidence.CutPrecedes (q1217StepsCutTree band.incidence complete.steps) B C) ∧
      (∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom, sa ∈ complete.steps →
        ∀ port : band.incidence.Port, actual.freeEndOrBondIn sa.2 port ↔
          band.incidence.portAtom port ∈ sa.2 ∧
          (band.incidence.piecePortForm sa.1 sa.2 port = .bond ∨
            band.incidence.piecePortForm sa.1 sa.2 port = .nonemptyEnd .free)) ∧
      (∀ (W : Type) (restriction : Set W),
        let tree := OperationTree.ofCuts band.incidence W (complete.steps.map Prod.snd) 0
        let branch := OperationTree.branchOfCuts band.incidence W (complete.steps.map Prod.snd) 0
        let state : OperationTree.State band.incidence W :=
          ⟨CutMolecule.optional (CutComponent.remainderOf band.incidence Finset.univ), restriction⟩
        tree.IsCuttingSequence ∧ tree.subCases = 1 ∧ branch.Legal state ∧
          branch.run state = ⟨q1217TallyComponents complete, restriction⟩) ∧
      (∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom,
        sa ∈ complete.steps → band.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
          (∀ a : band.incidence.Atom, a ∈ sa.2 →
            ¬ band.incidence.definition1216WeaklyDegenerateAtom actual a) ∧
          (∀ a : band.incidence.Atom, a ∈ sa.2 →
            ∀ b : band.incidence.Atom, b ∈ sa.2 →
              ¬ band.incidence.definition1216WeaklyDegeneratePair actual a b)) := by
  intro D Y originalV G A band atoms ports bandD notWeak
  let chosen := Finset.univ.filter (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)
  have lowest : N.data.layers.bounds.ellLo = 1 := trace.bounds_eq ▸ sourceLowest
  have currentReduction := bounded_error_nonweak_q1213_actual_prefix_original_reduction M N sourceForests trace K reduction
  obtain ⟨thin, selectedThin, upperEq, lines, boundary, third, inputs⟩ :=
    q1215_actual_half_thin_numeric_choice sel lower cap currentReduction seven numericConstants
      lowerLayer selected
  have sourceY : Y = proposition1213Y R N.wellFormed.bondOrientation
      (N.data.layers.linesCrossingAt thin.upper.layerBelow) thin.upper.lineSet
      (some lowerLayer) thin.upper.zetaU := by
    rw [upperEq, lines, boundary]
  have forestAt (layer : AtomLayer N.data.layers.bounds) (atMost : layer.val ≤ sel.layerOne.val)
      (k : ℕ) : N.data.incidence.IsForestIn N.wellFormed.bondOrientation (R.atomsAtThin ⟨layer, k⟩) := by
    let originalLayer := AtomLayer.cast trace.bounds_eq.symm layer
    have selectedLayer : originalLayer ∈ chosen := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa only [originalLayer, sameCutoff, AtomLayer.val_cast] using atMost
    have sameLayer : AtomLayer.cast trace.bounds_eq originalLayer = layer := by
      apply Subtype.ext
      simp only [originalLayer, AtomLayer.val_cast]
    have result := forests originalLayer selectedLayer k
    rw [sameLayer] at result
    exact result
  have lowerOrder : lowerLayer.layer.val ≤ sel.layerOne.val := by
    have order := lower.below lowerLayer selected
    change lowerLayer.layer.val < sel.layerOne.val ∨
      (lowerLayer.layer.val = sel.layerOne.val ∧ lowerLayer.index < sel.thinIndex) at order
    omega
  have forestLower := forestAt lowerLayer.layer lowerOrder lowerLayer.index
  have forestUpper : N.data.incidence.IsForestIn N.wellFormed.bondOrientation
      (R.atomsAtThin thin.upper.zetaU) := by
    rw [upperEq]
    exact forestAt sel.layerOne (le_refl _) sel.thinIndex
  have uniqueSource : N.data.incidence.ForestUnionUniqueAttachment N.wellFormed.bondOrientation
      Y (R.atomsAtThin thin.upper.zetaU) := by
    rw [upperEq]
    exact q1213_half_Y_unique_upper_attachment lowest ordered sel (some lowerLayer)
  have zeroClosed : ∀ layer : AtomLayer N.data.layers.bounds,
      N.data.incidence.tr129ZeroThinLayerClosed R layer := by
    intro layer
    have same : AtomLayer.cast trace.bounds_eq (AtomLayer.cast trace.bounds_eq.symm layer) = layer := by
      apply Subtype.ext
      simp only [AtomLayer.val_cast]
    have result := (zero (AtomLayer.cast trace.bounds_eq.symm layer)).1
    rw [same] at result
    exact result
  have cleanupProducer := bounded_error_nonweak_numeric_four_cleanup M N sourceClauseB sourceForests trace budgetLayers budget
    regular noTwo full R positive (fun layer => (zero layer).2) empty ordered zeroClosed lowerLayer Y K cap
    thin inputs thinConstants selectedThin uniqueSource forestUpper forestLower sourceY
  rw [upperEq, third] at cleanupProducer
  obtain ⟨cuts, closingCuts, S, T, _P, cleanup, Q, first, last, _pStart, _pEnd, _cleanupStart,
    inside, _keep, _zero, _forms, _degrees, qStart, qEnd, _steps, _exactCost, _budget, numericFour,
    shapes, _keepY, _freeY, _canonical, _fullCount, _newCanonical, _newFullCount, strong,
    _lowerCondition, originalG, reductionTwo, _E, _exactCard, _density, _good⟩ := cleanupProducer
  let C := q1215_actual_free_band_setup N.data N.wellFormed R lowerLayer sel.zetaU Y
  let V := (q1215_option1_terminal_partition C T).retain cleanup.remaining inside
  have zetaOrdered : lowerLayer.Lt sel.zetaU := by
    have before := lower.below lowerLayer selected
    exact before
  have yMiddle : Y ⊆ R.atomsThinIoo lowerLayer sel.zetaU :=
    proposition1213Y_subset R N.wellFormed.bondOrientation (q1213BoundaryLines N sel.boundary)
      sel.lineSet (some lowerLayer) sel.zetaU
  have initialNative : p1218_actual_output_splittingData N.data N.wellFormed A true
      (q1217_starting_splittingData D) = q1217_starting_splittingData bandD := rfl
  have initialNotWeak : ¬ ((G : ℝ) ≤ cThree⁻¹ * (lower.rhoThird : ℝ) ∧
      cTwo⁻¹ * (lower.rhoThird : ℝ) ≤
        (N.data.incidence.definition1216WeakDegeneracyCount
          (q1217_starting_splittingData D) originalV : ℝ)) := notWeak
  have alternative : band.incidence.proposition1217RemainingAlternative
      (q1217_starting_splittingData bandD) V.lower G cTwo cThree (lower.rhoThird : ℝ) := by
    rw [← initialNative]
    exact q1217_actual_boundary_remaining_alternative N.data N.wellFormed full R empty
      lowerLayer sel.zetaU Y ordered zetaOrdered yMiddle (q1217_starting_splittingData D)
      cTwo cThree (lower.rhoThird : ℝ) initialNotWeak S T cleanup.remaining cuts closingCuts first last
  let wfBand := generalCutOutputData_wellFormed N.data N.wellFormed A true
  have regularBand := generalCutOutputData_isRegular N.data N.wellFormed A regular true
  have noTwoBand := p1218_actual_output_noTwoOvSegments N.data N.wellFormed noTwo A true
  have reductionCurrent : band.incidence.proposition1217ReductionTwo C.hbond V
      (lower.rhoThird : ℝ) K.cFive := reductionTwo
  obtain ⟨nativeReduction, nativeCount⟩ := q1218_actual_current_native_entry band wfBand regularBand
    C.hbond V reductionCurrent strong
  have originalGCurrent : G ≤ band.incidence.bondComponentNumber V.lower := originalG
  have nativeG : G ≤ (generalCutOutputData band wfBand V.stateᶜ false).incidence.bondComponentNumber
      (p1218_actual_fixed_partition band wfBand V).lower := originalGCurrent.trans nativeCount
  obtain ⟨tail, tailStart, tailNo44, tailGoodB, tailGain, tailCertificate,
    tailNondegenerate⟩ := nonweak_current_native_union_tail
    band wfBand regularBand noTwoBand C.hbond V G threePower fourPower fivePower
      reductionCurrent (q1217_starting_splittingData bandD)
      (Nat.cast_nonneg _) alternative large nativeReduction nativeG
  have middle : tail.start = Q.remaining := tailStart.trans qEnd.symm
  let complete := Q.appendTally tail middle
  obtain ⟨_start, completeSteps, completeFour, _cost, _tailCredit, completeNo44,
    completeGoodB, completeGain, completeCertificate, completeNondegenerate⟩ :=
    nonweak_numeric_prefix_union_append Q
      shapes tail middle tailNo44
      (q1217_starting_splittingData bandD) tailGoodB
      numericFour tailGain tailCertificate tailNondegenerate
  let actual := q1217_actual_tally_splittingData bandD complete
  have goodB : ∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom,
      sa ∈ complete.steps → band.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
        band.incidence.IsGoodPiece sa.1 sa.2 actual := by
    intro sa entry shape
    exact q1217_starting_good_actual_tally bandD complete sa.1 sa.2 (completeGoodB sa entry shape)
  have staticGain : (cFour⁻¹ - (d : ℝ) * (20 * K.cFive⁻¹)) * (lower.rhoThird : ℝ) ≤
      proposition1217Gain d
        (complete.steps.countP (fun sa => decide
          (band.incidence.PieceIsThirtyThree sa.1 sa.2))) complete.fourCount := completeGain
  have actualCredit : nonweak_structural_count complete ≤ nonweak_union_count complete actual := by
    apply List.countP_mono_left
    intro sa entry pair
    have shape : band.incidence.PieceIsThirtyThree sa.1 sa.2 := of_decide_eq_true pair
    by_cases typeA : band.incidence.PieceIsThirtyThreeA sa.1 sa.2
    · exact decide_eq_true (Or.inr typeA)
    · exact decide_eq_true (Or.inl (goodB sa entry ⟨shape, typeA⟩))
  have weighted := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr actualCredit)
    (show 0 ≤ upsilon d / 2 from div_nonneg (upsilon_pos d).le (by norm_num))
  have actualGain : (cFour⁻¹ - (d : ℝ) * (20 * K.cFive⁻¹)) * (lower.rhoThird : ℝ) ≤
      proposition1217Gain d (nonweak_union_count complete actual) complete.fourCount := by
    unfold proposition1217Gain at completeGain ⊢
    linarith
  have actualNondegenerate : nonweak_tally_B_nondegenerate complete actual := by
    change nonweak_tally_B_nondegenerate complete (q1217_starting_splittingData bandD)
    exact completeNondegenerate
  obtain ⟨_eps, clocks, _layers, _order, _ports⟩ := q1218_actual_prefix_splittingData_readers trace originalD
  have convex := q1215_actual_thin_band_parent_convex N.data.incidence R empty ordered lowerLayer sel.zetaU
  have portPhase (port : band.incidence.Port) :
      (actual.x (band.incidence.portEdge port), actual.v (band.incidence.portEdge port)) =
        (originalD.x (M.data.incidence.portEdge
          (q1218_actual_prefix_portEmbedding trace (ports port).val)),
          originalD.v (M.data.incidence.portEdge
            (q1218_actual_prefix_portEmbedding trace (ports port).val))) := by
    change p1218_actual_output_phase_reader N.data N.wellFormed A true d
      (fun edge => (D.x edge, D.v edge)) (band.incidence.portEdge port) = _
    rw [p1218_actual_free_convex_phase_reader_port N.data N.wellFormed A convex]
    exact q1218_actual_prefix_splittingData_portPhase trace originalD presentations contact (ports port).val
  refine ⟨Q, tail, complete, qStart, middle,
    qStart, completeSteps, completeFour, numericFour, shapes,
    completeNo44, goodB, actualGain, staticGain, completeCertificate, rfl, ?_, (fun _ => rfl),
    (fun edge => p1218_actual_output_splittingData_phase N.data N.wellFormed A true D edge),
    portPhase, rfl, q1217_actual_tally_order_reader bandD complete,
    q1217_actual_tally_port_history bandD complete, ?_, actualNondegenerate⟩
  · intro atom
    exact clocks (atoms atom).val
  · intro W restriction
    have completeStart : complete.start = Finset.univ := qStart
    simpa only [completeStart] using q1217_actual_tally_operation W complete restriction

/-- Exact historical cutoff-budget head: apply the same once-produced core
with its original budget layer set; no prefix or tally is selected again. -/
theorem q1217_initialGain_some_nonweak_static_thirtyThree_physical_source_of_source_clauses
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (sourceLowest : M.data.layers.bounds.ellLo = 1)
    (sourceClauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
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
    (full : N.data.IsFull) (reduction : q1213OriginalReduction M K)
    (seven : 2 ≤ K.cSeven)
    (numericConstants : b1213ConstantRelations K (q1213BoundaryIndex sel.boundary + 1)
      sel.thinIndex lower.exponent parameters.recollisionCap)
    (thinConstants : C1215Constants N.data.layers.bounds parameters.recollisionCap K)
    (lowerLayer : ThinLayer N.data.layers.bounds) (selected : lower.zetaD = some lowerLayer)
    (d : ℕ) (originalD : M.data.incidence.SplittingData d)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (contact : ∀ atom : M.data.incidence.Atom,
      ((fun edge => (originalD.x edge, originalD.v edge)), originalD.t) ∈
        (presentations atom).definition73RegularContactStateSet originalD.eps)
    (cTwo cThree cFour : ℝ)
    (threePower : cThree = cTwo ^ (100 : ℕ))
    (fourPower : cFour = cThree ^ (100 : ℕ))
    (fivePower : K.cFive = cFour ^ (100 : ℕ))
    (large : max (max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ (3 : ℕ) / 512)))
      (max (2 * max 840 ((1 + 23 * (d : ℝ)) /
        (upsilon d / 2 * (upsilon d ^ (2 : ℕ) / 10000000))))
        (30 * proposition1218SelectLossCoefficient d)) ≤ cTwo) :
    let D := q1218_actual_prefix_splittingData trace originalD
    let Y := proposition1213Y R N.wellFormed.bondOrientation (q1213BoundaryLines N sel.boundary)
      sel.lineSet (some lowerLayer) sel.zetaU
    let originalV := N.data.incidence.definition1214LayerV N.wellFormed.bondOrientation
      R lowerLayer sel.zetaU Y
    let G := N.data.incidence.definition1214LayerG N.wellFormed.bondOrientation
      R lowerLayer sel.zetaU Y
    let A := R.atomsThinIcc lowerLayer sel.zetaU
    let band := generalCutOutputData N.data N.wellFormed A true
    let atoms := generalCutOutputAtomEquiv N.data N.wellFormed A true
    let ports := generalCutOutputPortEquiv N.data N.wellFormed A true
    let bandD := p1218_actual_output_splittingData N.data N.wellFormed A true D
    ¬ ((G : ℝ) ≤ cThree⁻¹ * (lower.rhoThird : ℝ) ∧
      cTwo⁻¹ * (lower.rhoThird : ℝ) ≤
        (N.data.incidence.definition1216WeakDegeneracyCount D originalV : ℝ)) →
    ∃ (prefixRun : band.incidence.proposition1217Run)
        (tail complete : band.incidence.proposition1217Tally),
      prefixRun.start = Finset.univ ∧ tail.start = prefixRun.remaining ∧
      complete.start = Finset.univ ∧ complete.steps = prefixRun.steps ++ tail.steps ∧
      complete.fourCount = prefixRun.fourCount + tail.fourCount ∧
      (prefixRun.fourCount : ℝ) ≤ 20 * K.cFive⁻¹ * (lower.rhoThird : ℝ) ∧
      (∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom, sa ∈ prefixRun.steps →
        band.incidence.PieceIsTwo sa.1 sa.2 ∨ band.incidence.PieceIsThree sa.1 sa.2 ∨
        band.incidence.PieceIsFour sa.1 sa.2 ∨ band.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      complete.fortyFourCount = 0 ∧
      let actual := q1217_actual_tally_splittingData bandD complete
      (∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom, sa ∈ complete.steps →
        band.incidence.PieceIsThirtyThreeB sa.1 sa.2 → band.incidence.IsGoodPiece sa.1 sa.2 actual) ∧
      (cFour⁻¹ - (d : ℝ) * (20 * K.cFive⁻¹)) * (lower.rhoThird : ℝ) ≤
        proposition1217Gain d
          (complete.steps.countP (fun sa => decide
            (band.incidence.IsGoodPiece sa.1 sa.2 actual ∨ band.incidence.PieceIsThirtyThreeA sa.1 sa.2)))
          complete.fourCount ∧
      (cFour⁻¹ - (d : ℝ) * (20 * K.cFive⁻¹)) * (lower.rhoThird : ℝ) ≤
        proposition1217Gain d
          (complete.steps.countP (fun sa => decide
            (band.incidence.PieceIsThirtyThree sa.1 sa.2))) complete.fourCount ∧
      ((cFour⁻¹ - (d : ℝ) * (20 * K.cFive⁻¹)) * (lower.rhoThird : ℝ) ≤
          proposition1217Gain d complete.toproposition1217Run.thirtyThreeACount complete.fourCount ∨
        (complete.fourCount : ℝ) ≤
          (3 * cTwo⁻¹ + 3 * cThree⁻¹ + 40 * K.cFive⁻¹ + upsilon d ^ (2 : ℕ) / 1000000) *
            (lower.rhoThird : ℝ)) ∧
      actual.eps = originalD.eps ∧
      (∀ atom : band.incidence.Atom,
        actual.t atom = originalD.t (trace.retainedAtomEmbedding (atoms atom).val)) ∧
      (∀ atom : band.incidence.Atom,
        actual.layer atom = originalD.layer (trace.retainedAtomEmbedding (atoms atom).val)) ∧
      (∀ edge : band.incidence.Edge, (actual.x edge, actual.v edge) =
        p1218_actual_output_phase_reader N.data N.wellFormed A true d
          (fun edge => (D.x edge, D.v edge)) edge) ∧
      (∀ port : band.incidence.Port,
        (actual.x (band.incidence.portEdge port), actual.v (band.incidence.portEdge port)) =
        (originalD.x (M.data.incidence.portEdge
          (q1218_actual_prefix_portEmbedding trace (ports port).val)),
          originalD.v (M.data.incidence.portEdge
            (q1218_actual_prefix_portEmbedding trace (ports port).val)))) ∧
      actual.initialLink = bandD.initialLink ∧
      (∀ B C : Finset band.incidence.Atom, actual.precedesCut B C ↔
        band.incidence.CutPrecedes (q1217StepsCutTree band.incidence complete.steps) B C) ∧
      (∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom, sa ∈ complete.steps →
        ∀ port : band.incidence.Port, actual.freeEndOrBondIn sa.2 port ↔
          band.incidence.portAtom port ∈ sa.2 ∧
          (band.incidence.piecePortForm sa.1 sa.2 port = .bond ∨
            band.incidence.piecePortForm sa.1 sa.2 port = .nonemptyEnd .free)) ∧
      (∀ (W : Type) (restriction : Set W),
        let tree := OperationTree.ofCuts band.incidence W (complete.steps.map Prod.snd) 0
        let branch := OperationTree.branchOfCuts band.incidence W (complete.steps.map Prod.snd) 0
        let state : OperationTree.State band.incidence W :=
          ⟨CutMolecule.optional (CutComponent.remainderOf band.incidence Finset.univ), restriction⟩
        tree.IsCuttingSequence ∧ tree.subCases = 1 ∧ branch.Legal state ∧
          branch.run state = ⟨q1217TallyComponents complete, restriction⟩) ∧
      (∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom,
        sa ∈ complete.steps → band.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
          (∀ a : band.incidence.Atom, a ∈ sa.2 →
            ¬ band.incidence.definition1216WeaklyDegenerateAtom actual a) ∧
          (∀ a : band.incidence.Atom, a ∈ sa.2 →
            ∀ b : band.incidence.Atom, b ∈ sa.2 →
              ¬ band.incidence.definition1216WeaklyDegeneratePair actual a b)) := by
  exact q1217_initialGain_some_nonweak_static_thirtyThree_physical_source_of_source_clauses_with_budget_layers M N sourceLowest sourceClauseB sourceForests one
    (Finset.univ.filter
        (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)) trace budget R empty cap ordered forests zero positive
    sel lower sameCutoff regular noTwo full reduction seven numericConstants thinConstants
    lowerLayer selected d originalD presentations contact cTwo cThree cFour
    threePower fourPower fivePower large

/-- Exact old natural head projects the same once-produced static cutting. -/
theorem q1217_initialGain_some_nonweak_physical_source_of_source_clauses
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (sourceLowest : M.data.layers.bounds.ellLo = 1)
    (sourceClauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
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
    (full : N.data.IsFull) (reduction : q1213OriginalReduction M K)
    (seven : 2 ≤ K.cSeven)
    (numericConstants : b1213ConstantRelations K (q1213BoundaryIndex sel.boundary + 1)
      sel.thinIndex lower.exponent parameters.recollisionCap)
    (thinConstants : C1215Constants N.data.layers.bounds parameters.recollisionCap K)
    (lowerLayer : ThinLayer N.data.layers.bounds) (selected : lower.zetaD = some lowerLayer)
    (d : ℕ) (originalD : M.data.incidence.SplittingData d)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (contact : ∀ atom : M.data.incidence.Atom,
      ((fun edge => (originalD.x edge, originalD.v edge)), originalD.t) ∈
        (presentations atom).definition73RegularContactStateSet originalD.eps)
    (cTwo cThree cFour : ℝ)
    (threePower : cThree = cTwo ^ (100 : ℕ))
    (fourPower : cFour = cThree ^ (100 : ℕ))
    (fivePower : K.cFive = cFour ^ (100 : ℕ))
    (large : max (max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ (3 : ℕ) / 512)))
      (max (2 * max 840 ((1 + 23 * (d : ℝ)) /
        (upsilon d / 2 * (upsilon d ^ (2 : ℕ) / 10000000))))
        (30 * proposition1218SelectLossCoefficient d)) ≤ cTwo) :
    let D := q1218_actual_prefix_splittingData trace originalD
    let Y := proposition1213Y R N.wellFormed.bondOrientation (q1213BoundaryLines N sel.boundary)
      sel.lineSet (some lowerLayer) sel.zetaU
    let originalV := N.data.incidence.definition1214LayerV N.wellFormed.bondOrientation
      R lowerLayer sel.zetaU Y
    let G := N.data.incidence.definition1214LayerG N.wellFormed.bondOrientation
      R lowerLayer sel.zetaU Y
    let A := R.atomsThinIcc lowerLayer sel.zetaU
    let band := generalCutOutputData N.data N.wellFormed A true
    let atoms := generalCutOutputAtomEquiv N.data N.wellFormed A true
    let ports := generalCutOutputPortEquiv N.data N.wellFormed A true
    let bandD := p1218_actual_output_splittingData N.data N.wellFormed A true D
    ¬ ((G : ℝ) ≤ cThree⁻¹ * (lower.rhoThird : ℝ) ∧
      cTwo⁻¹ * (lower.rhoThird : ℝ) ≤
        (N.data.incidence.definition1216WeakDegeneracyCount D originalV : ℝ)) →
    ∃ (prefixRun : band.incidence.proposition1217Run)
        (tail complete : band.incidence.proposition1217Tally),
      prefixRun.start = Finset.univ ∧ tail.start = prefixRun.remaining ∧
      complete.start = Finset.univ ∧ complete.steps = prefixRun.steps ++ tail.steps ∧
      complete.fourCount = prefixRun.fourCount + tail.fourCount ∧
      (prefixRun.fourCount : ℝ) ≤ 20 * K.cFive⁻¹ * (lower.rhoThird : ℝ) ∧
      (∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom, sa ∈ prefixRun.steps →
        band.incidence.PieceIsTwo sa.1 sa.2 ∨ band.incidence.PieceIsThree sa.1 sa.2 ∨
        band.incidence.PieceIsFour sa.1 sa.2 ∨ band.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      complete.fortyFourCount = 0 ∧
      let actual := q1217_actual_tally_splittingData bandD complete
      (∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom, sa ∈ complete.steps →
        band.incidence.PieceIsThirtyThreeB sa.1 sa.2 → band.incidence.IsGoodPiece sa.1 sa.2 actual) ∧
      (cFour⁻¹ - (d : ℝ) * (20 * K.cFive⁻¹)) * (lower.rhoThird : ℝ) ≤
        proposition1217Gain d
          (complete.steps.countP (fun sa => decide
            (band.incidence.IsGoodPiece sa.1 sa.2 actual ∨ band.incidence.PieceIsThirtyThreeA sa.1 sa.2)))
          complete.fourCount ∧
      ((cFour⁻¹ - (d : ℝ) * (20 * K.cFive⁻¹)) * (lower.rhoThird : ℝ) ≤
          proposition1217Gain d complete.toproposition1217Run.thirtyThreeACount complete.fourCount ∨
        (complete.fourCount : ℝ) ≤
          (3 * cTwo⁻¹ + 3 * cThree⁻¹ + 40 * K.cFive⁻¹ + upsilon d ^ (2 : ℕ) / 1000000) *
            (lower.rhoThird : ℝ)) ∧
      actual.eps = originalD.eps ∧
      (∀ atom : band.incidence.Atom,
        actual.t atom = originalD.t (trace.retainedAtomEmbedding (atoms atom).val)) ∧
      (∀ atom : band.incidence.Atom,
        actual.layer atom = originalD.layer (trace.retainedAtomEmbedding (atoms atom).val)) ∧
      (∀ edge : band.incidence.Edge, (actual.x edge, actual.v edge) =
        p1218_actual_output_phase_reader N.data N.wellFormed A true d
          (fun edge => (D.x edge, D.v edge)) edge) ∧
      (∀ port : band.incidence.Port,
        (actual.x (band.incidence.portEdge port), actual.v (band.incidence.portEdge port)) =
        (originalD.x (M.data.incidence.portEdge
          (q1218_actual_prefix_portEmbedding trace (ports port).val)),
          originalD.v (M.data.incidence.portEdge
            (q1218_actual_prefix_portEmbedding trace (ports port).val)))) ∧
      actual.initialLink = bandD.initialLink ∧
      (∀ B C : Finset band.incidence.Atom, actual.precedesCut B C ↔
        band.incidence.CutPrecedes (q1217StepsCutTree band.incidence complete.steps) B C) ∧
      (∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom, sa ∈ complete.steps →
        ∀ port : band.incidence.Port, actual.freeEndOrBondIn sa.2 port ↔
          band.incidence.portAtom port ∈ sa.2 ∧
          (band.incidence.piecePortForm sa.1 sa.2 port = .bond ∨
            band.incidence.piecePortForm sa.1 sa.2 port = .nonemptyEnd .free)) ∧
      (∀ (W : Type) (restriction : Set W),
        let tree := OperationTree.ofCuts band.incidence W (complete.steps.map Prod.snd) 0
        let branch := OperationTree.branchOfCuts band.incidence W (complete.steps.map Prod.snd) 0
        let state : OperationTree.State band.incidence W :=
          ⟨CutMolecule.optional (CutComponent.remainderOf band.incidence Finset.univ), restriction⟩
        tree.IsCuttingSequence ∧ tree.subCases = 1 ∧ branch.Legal state ∧
          branch.run state = ⟨q1217TallyComponents complete, restriction⟩) ∧
      (∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom,
        sa ∈ complete.steps → band.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
          (∀ a : band.incidence.Atom, a ∈ sa.2 →
            ¬ band.incidence.definition1216WeaklyDegenerateAtom actual a) ∧
          (∀ a : band.incidence.Atom, a ∈ sa.2 →
            ∀ b : band.incidence.Atom, b ∈ sa.2 →
              ¬ band.incidence.definition1216WeaklyDegeneratePair actual a b)) := by
  intro D Y originalV G A band atoms ports bandD notWeak
  obtain ⟨prefixRun, tail, complete, prefixStart, tailStart, completeStart, steps, four,
      prefixFour, prefixShapes, no44, goodB, unionGain, _staticGain, certificate,
      epsilon, clocks, layers, phases, portPhases, links, history, portHistory,
      operation, nondegenerate⟩ :=
    q1217_initialGain_some_nonweak_static_thirtyThree_physical_source_of_source_clauses M N
      sourceLowest sourceClauseB sourceForests one trace budget R empty cap ordered forests zero
      positive sel lower sameCutoff regular noTwo full reduction seven numericConstants thinConstants
      lowerLayer selected d originalD presentations contact cTwo cThree cFour threePower fourPower
      fivePower large notWeak
  exact ⟨prefixRun, tail, complete, prefixStart, tailStart, completeStart, steps, four,
    prefixFour, prefixShapes, no44, goodB, unionGain, certificate, epsilon, clocks, layers,
    phases, portPhases, links, history, portHistory, operation, nondegenerate⟩



end
end Boltzmann.HardSphere
