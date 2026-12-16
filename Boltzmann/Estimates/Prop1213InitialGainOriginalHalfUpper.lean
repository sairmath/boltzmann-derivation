module

public import Boltzmann.Estimates.Prop1213OriginalHalfUpper
public import Boltzmann.Estimates.Prop1217InitialGainEndpointCharges

/-!
# The original actual upper selector from author-corrected source data

The original terminal-avoidance argument uses only unchanged Clause B
(actual rooted physical components) and Clause C (the actual auxiliary
forests). Adapt those necessary internal steps to the corrected source
without demanding link-only Clause D. The original selector, physical
crossings, H0, rho, and both rho/2 tests are unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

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

private theorem initialGain_q1213_actual_selected_total_unrooted_le_recollisions
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule) (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFRepresentative parameters)
    (trace : ODeletionPrefix M.data N.data) (chosen : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer)) :
    (∑ layer : AtomLayer N.data.layers.bounds,
      (q1213UnrootedPhysicalComponents N.data layer).card) ≤
      layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation :=
  (initialGain_q1213_actual_prefix_total_unrooted_le_steps M N gain member trace).trans
    (initialGain_q1213_actual_selected_steps_le_total_recollisions M N gain member trace chosen budget)

private theorem initialGain_terminal_subset (M : LabeledMolecule)
    (lower : M.data.layers.bounds.ellLo = 1) (R : M.data.layers.Refinement) (gamma : ℕ)
    (boundary : q1213Boundary M.data.layers.bounds) (one : AtomLayer M.data.layers.bounds)
    (adjacent : q1213BoundaryIndex boundary + 1 = one.val) :
    q1213BoundaryAvoiding M R boundary one (gamma + 2) ⊆
      M.data.layers.linesCrossingAt one ∪ M.data.incidence.tr129ClauseSevenExceptions R gamma one := by
  classical
  intro line member
  obtain ⟨initial, avoids⟩ := Finset.mem_filter.mp member
  by_cases crosses : M.data.layers.LineCrossesAt line one
  · exact Finset.mem_union_left _ ((M.data.layers.mem_linesCrossingAt one line).mpr crosses)
  · apply Finset.mem_union_right
    apply (M.data.incidence.tr129mem_clauseSevenExceptions R gamma one line).mpr
    refine ⟨q1213_boundary_occurs_next M lower boundary one adjacent line initial, ?_⟩
    rintro (zero | positive | crossing)
    · exact avoids 0 (by omega) zero
    · obtain ⟨k, _, bounded, meets⟩ := positive
      exact avoids k (by omega) meets
    · exact crosses crossing

private theorem initialGain_q1213_actual_boundary_terminal_avoidance
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule) (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFRepresentative parameters)
    (trace : ODeletionPrefix M.data N.data) (chosen : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (boundary : q1213Boundary N.data.layers.bounds) (one : AtomLayer N.data.layers.bounds)
    (adjacent : q1213BoundaryIndex boundary + 1 = one.val) :
    q1213BoundaryUShift N R boundary one (parameters.recollisionCap + 2) ≤
      q1213BoundaryCount N (some one) +
        layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation := by
  classical
  have lower : N.data.layers.bounds.ellLo = 1 := by
    rw [← trace.bounds_eq]
    exact member.1
  have counts := (Finset.card_le_card (initialGain_terminal_subset N lower R parameters.recollisionCap
    boundary one adjacent)).trans (Finset.card_union_le _ _)
  have exceptionBound := q1213_actual_line_exceptions_le_unrooted N.data R
    parameters.recollisionCap empty cap one
  have pointBound : (q1213UnrootedPhysicalComponents N.data one).card ≤
      ∑ layer : AtomLayer N.data.layers.bounds, (q1213UnrootedPhysicalComponents N.data layer).card :=
    Finset.single_le_sum
      (f := fun layer : AtomLayer N.data.layers.bounds => (q1213UnrootedPhysicalComponents N.data layer).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ one)
  have totalBound := initialGain_q1213_actual_selected_total_unrooted_le_recollisions M N gain member trace chosen budget
  exact counts.trans (Nat.add_le_add_left (exceptionBound.trans (pointBound.trans totalBound)) _)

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

private theorem initialGain_q1213_actual_half_boundary_terminal
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule) (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFRepresentative parameters)
    (trace : ODeletionPrefix M.data N.data) (chosen : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (indexCap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (K : LayerSelectionConstants) (reduction : q1213OriginalReduction M K)
    (positive : 0 < M.definition71Rho) (seven : 3 ≤ K.cSeven) (ten : 4 ≤ K.cTen)
    (L : ℕ) (layerCap : M.data.layers.bounds.ellHi ≤ L)
    (top : 2 * K.cSeven ^ L < K.cTwelve)
    (thin : K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ L ≤
      K.cSix⁻¹ ^ (parameters.recollisionCap + 2)) :
    ∃ (boundary : q1213Boundary N.data.layers.bounds) (one : AtomLayer N.data.layers.bounds),
      q1213BoundaryIndex boundary + 1 = one.val ∧
      K.cSeven⁻¹ ^ q1213BoundaryIndex boundary * ((N.definition71Rho : ℝ) / 2) ≤
        (q1213BoundaryCount N boundary : ℝ) ∧
      (∀ later : q1213Boundary N.data.layers.bounds,
        q1213BoundaryIndex boundary < q1213BoundaryIndex later →
        (q1213BoundaryCount N later : ℝ) <
          K.cSeven⁻¹ ^ q1213BoundaryIndex later * ((N.definition71Rho : ℝ) / 2)) ∧
      (N.definition71Rho : ℝ) ≤
        2 * K.cSeven ^ q1213BoundaryIndex boundary * (q1213BoundaryCount N boundary : ℝ) ∧
      (q1213BoundaryUShift N R boundary one (parameters.recollisionCap + 2) : ℝ) <
        (K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ L) * (q1213BoundaryCount N boundary : ℝ) ∧
      (q1213BoundaryUShift N R boundary one (parameters.recollisionCap + 2) : ℝ) <
        K.cSix⁻¹ ^ (parameters.recollisionCap + 2) * (q1213BoundaryCount N boundary : ℝ) := by
  have lower : N.data.layers.bounds.ellLo = 1 := by rw [← trace.bounds_eq]; exact member.1
  have currentReduction := initialGain_q1213_actual_prefix_original_reduction M N gain member trace K reduction
  have currentPositive : 0 < N.definition71Rho := by
    rw [q1213_actual_prefix_original_rho M N trace (fun layer => member.2.2.2.2.2.1.1 layer)]
    exact positive
  have currentCap : N.data.layers.bounds.ellHi ≤ L := by rw [← trace.bounds_eq]; exact layerCap
  obtain ⟨boundary, one, adjacent, threshold, later, rhoBound, next⟩ :=
    q1213_original_half_boundary_choice N lower K currentReduction currentPositive seven ten L currentCap top
  have boundaryCap : q1213BoundaryIndex boundary ≤ L := by
    have high := AtomLayer.le_upper one
    omega
  have inverseNonnegative : 0 ≤ K.cTen⁻¹ := LayerSelectionConstants.inv_nonneg_of_one_le K.one_le_cTen
  have rhoGlobal : (N.definition71Rho : ℝ) ≤
      2 * K.cSeven ^ L * (q1213BoundaryCount N boundary : ℝ) := by
    refine rhoBound.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ K.one_le_cSeven boundaryCap) (by norm_num)
  have recollisions := currentReduction.recollisions_le.trans
    (mul_le_mul_of_nonneg_left rhoGlobal inverseNonnegative)
  have terminal := initialGain_q1213_actual_boundary_terminal_avoidance M N gain member trace chosen budget R empty
    indexCap boundary one adjacent
  have castTerminal : (q1213BoundaryUShift N R boundary one (parameters.recollisionCap + 2) : ℝ) ≤
      (q1213BoundaryCount N (some one) : ℝ) +
        (layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation : ℝ) := by
    exact_mod_cast terminal
  have printedEnvelope : (q1213BoundaryUShift N R boundary one (parameters.recollisionCap + 2) : ℝ) ≤
      (q1213BoundaryCount N (some one) : ℝ) +
        2 * (layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation : ℝ) := by
    have nonnegative : (0 : ℝ) ≤
        (layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation : ℝ) := Nat.cast_nonneg _
    linarith only [castTerminal, nonnegative]
  have repaired : (q1213BoundaryUShift N R boundary one (parameters.recollisionCap + 2) : ℝ) <
      (K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ L) * (q1213BoundaryCount N boundary : ℝ) := by
    calc
      _ ≤ (q1213BoundaryCount N (some one) : ℝ) +
          2 * (layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation : ℝ) := printedEnvelope
      _ < K.cSeven⁻¹ * (q1213BoundaryCount N boundary : ℝ) +
          2 * (K.cTen⁻¹ * (2 * K.cSeven ^ L * (q1213BoundaryCount N boundary : ℝ))) :=
        add_lt_add_of_lt_of_le next (mul_le_mul_of_nonneg_left recollisions (by norm_num))
      _ = _ := by ring
  exact ⟨boundary, one, adjacent, threshold, later, rhoBound, repaired,
    repaired.trans_le (mul_le_mul_of_nonneg_right thin (Nat.cast_nonneg _))⟩

/-- Construct the SAME original upper selector from the corrected actual source. -/
theorem q1213_initialGain_actual_original_half_upper_exists
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule) (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFRepresentative parameters)
    (trace : ODeletionPrefix M.data N.data) (chosen : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (indexCap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (K : LayerSelectionConstants) (reduction : q1213OriginalReduction M K)
    (positive : 0 < M.definition71Rho) (seven : 3 ≤ K.cSeven) (ten : 4 ≤ K.cTen)
    (L : ℕ) (layerCap : M.data.layers.bounds.ellHi ≤ L)
    (top : 2 * K.cSeven ^ L < K.cTwelve)
    (thin : K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ L ≤
      K.cSix⁻¹ ^ (parameters.recollisionCap + 2)) :
    Nonempty (q1213OriginalHalfUpper N R parameters.recollisionCap K) := by
  obtain ⟨boundary, one, adjacent, crossing, later, _, _, terminal⟩ :=
    initialGain_q1213_actual_half_boundary_terminal M N gain member trace chosen budget R empty indexCap K reduction
      positive seven ten L layerCap top thin
  obtain ⟨j, bounded, before, after⟩ :=
    q1213_original_boundary_thin_index N R boundary one parameters.recollisionCap K terminal
  exact ⟨{
    boundary := boundary
    layerOne := one
    adjacent := adjacent
    crossing_ge := crossing
    crossing_lt := later
    thinIndex := j
    thinIndex_le := bounded
    u_ge := before
    u_lt := after }⟩

/-- Construct the original selector and its actual mixed charge coverage together. -/
theorem q1217_initialGain_generated_selector_charge_coverage
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule) (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFRepresentative parameters)
    (trace : ODeletionPrefix M.data N.data) (chosen : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (indexCap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (K : LayerSelectionConstants) (reduction : q1213OriginalReduction M K)
    (positive : 0 < M.definition71Rho) (seven : 3 ≤ K.cSeven) (ten : 4 ≤ K.cTen)
    (L : ℕ) (layerCap : M.data.layers.bounds.ellHi ≤ L)
    (top : 2 * K.cSeven ^ L < K.cTwelve)
    (thin : K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ L ≤
      K.cSix⁻¹ ^ (parameters.recollisionCap + 2)) :
    ∃ sel : q1213OriginalHalfUpper N R parameters.recollisionCap K,
      (q1217HalfNoneRetained sel).card ≤
        (q1217HalfLinkedRetained sel).card +
          (q1217HalfGainOnlyRetained ⟨M, gain⟩ N trace sel).card +
            2 * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation := by
  obtain ⟨sel⟩ := q1213_initialGain_actual_original_half_upper_exists M N gain member trace chosen budget
    R empty indexCap K reduction positive seven ten L layerCap top thin
  have coverage := q1217_initialGain_actual_charge_coverage ⟨M, gain⟩ N trace member empty sel
  have steps := initialGain_q1213_actual_selected_steps_le_total_recollisions M N gain member trace chosen budget
  exact ⟨sel, coverage.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 steps) _)⟩

end Boltzmann.HardSphere
