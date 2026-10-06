module

public import Boltzmann.Estimates.Prop97ActualRecLargeUpperRefinement
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorSomeWeakPhysicalSource
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorSomeWeakPhysicalSourceSourceClauses
public import Boltzmann.Estimates.Prop1213ActualUpperRegions

/-!
# Actual recLarge component charge uses only the upper tail

On the same upper-only completed prefix, every positive fiber at or below
one is empty. Root defects consume the actual prefix steps and positive
fibers consume only original greater-than-one recollisions. The existing
PL ascent recursion is unchanged; no totalRecSmall or successful count is
an input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private def tail_layer_equiv {M N : MoleculeData} (trace : ODeletionPrefix M N) :
    AtomLayer M.layers.bounds ≃ AtomLayer N.layers.bounds where
  toFun := AtomLayer.cast trace.bounds_eq
  invFun := AtomLayer.cast trace.bounds_eq.symm
  left_inv := by intro layer; apply Subtype.ext; simp only [AtomLayer.val_cast]
  right_inv := by intro layer; apply Subtype.ext; simp only [AtomLayer.val_cast]

private theorem tail_sum_layers_le (data : MoleculeData)
    (lo hi : AtomLayer data.layers.bounds) (f : AtomLayer data.layers.bounds → ℕ) :
    (∑ k ∈ Finset.Icc lo.val hi.val, f (ascLayerOf data.layers lo k)) ≤ ∑ layer, f layer := by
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

private theorem upper_only_positive_fiber_bound
    (M N : LabeledMolecule)
    (forests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (trace : ODeletionPrefix M.data N.data) (one : AtomLayer M.data.layers.bounds)
    (L Gamma : ℕ) (K : LayerSelectionConstants)
    (indices : ∀ layer : AtomLayer N.data.layers.bounds,
      (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom → ℕ)
    (actual : q97ActualRecLargeUpperThinSource M N trace one L Gamma K indices) :
    let R := actualGlobalThinRefinement N.data N.wellFormed indices
    ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        if one.val < layer.val then
          layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer else 0 := by
  intro R layer k positive
  let original := AtomLayer.cast trace.bounds_eq.symm layer
  have same : AtomLayer.cast trace.bounds_eq original = layer := by
    apply Subtype.ext
    simp only [original, AtomLayer.val_cast]
  by_cases above : one.val < layer.val
  · rw [ite_eq_left above]
    have aboveOriginal : one.val < original.val := by
      simpa only [original, AtomLayer.val_cast] using above
    have bound := actual.upperPositive original aboveOriginal k positive
    rw [same] at bound
    have natural : (layerSelectionLayerRecollisions M.data.layers M.wellFormed.bondOrientation
        original : ℤ) =
        M.data.incidence.recollisionNumber M.wellFormed.bondOrientation
          (M.data.layers.atomsAt original) :=
      Int.toNat_of_nonneg (M.data.incidence.recollisionNumber_nonneg M.wellFormed.bondOrientation _)
    rw [← natural] at bound
    have rank := q1213_actual_prefix_layer_recollisions_eq M N trace original (forests original)
    rw [same] at rank
    rw [rank]
    exact_mod_cast bound
  · rw [ite_eq_right above]
    have before : original.val ≤ one.val := by
      simp only [original, AtomLayer.val_cast]
      omega
    have absent := (actual.unrefined original before).2.2 k positive
    rw [same] at absent
    simpa only [R, absent, N.data.incidence.b1213BondComponentNumber_empty] using Nat.le_refl 0

private theorem upper_only_positive_union_budget
    (M N : LabeledMolecule)
    (forests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (trace : ODeletionPrefix M.data N.data) (one : AtomLayer M.data.layers.bounds)
    (L Gamma : ℕ) (K : LayerSelectionConstants)
    (indices : ∀ layer : AtomLayer N.data.layers.bounds,
      (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom → ℕ)
    (actual : q97ActualRecLargeUpperThinSource M N trace one L Gamma K indices)
    (first : AtomLayer N.data.layers.bounds → ℕ) (firstPositive : ∀ layer, 1 ≤ first layer) :
    let R := actualGlobalThinRefinement N.data N.wellFormed indices
    (∑ layer : AtomLayer N.data.layers.bounds,
      N.data.incidence.bondComponentNumber
        ((Finset.Icc (first layer) (Gamma + 1)).biUnion
          fun k => R.atomsAtThin ⟨layer, k⟩)) ≤
      (Gamma + 1) * (∑ layer : AtomLayer N.data.layers.bounds,
        if one.val < layer.val then
          layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer else 0) := by
  intro R
  have fiber := upper_only_positive_fiber_bound M N forests trace one L Gamma K indices actual
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro layer _member
  by_cases above : one.val < layer.val
  · rw [ite_eq_left above]
    exact N.data.incidence.ascPosThinNumber_le N.wellFormed.bondOrientation R Gamma layer
      (first layer) (firstPositive layer) (fun k positive _ => by
        simpa only [ite_eq_left above] using fiber layer k positive)
  · rw [ite_eq_right above, Nat.mul_zero]
    have absent : ((Finset.Icc (first layer) (Gamma + 1)).biUnion
        fun k => R.atomsAtThin ⟨layer, k⟩) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro atom member
      obtain ⟨k, range, atFiber⟩ := Finset.mem_biUnion.mp member
      let original := AtomLayer.cast trace.bounds_eq.symm layer
      have before : original.val ≤ one.val := by
        simp only [original, AtomLayer.val_cast]
        omega
      have same : AtomLayer.cast trace.bounds_eq original = layer := by
        apply Subtype.ext
        simp only [original, AtomLayer.val_cast]
      have empty := (actual.unrefined original before).2.2 k
        ((firstPositive layer).trans (Finset.mem_Icc.mp range).1)
      rw [same] at empty
      exact Finset.notMem_empty atom (empty ▸ atFiber)
    simpa only [absent, N.data.incidence.b1213BondComponentNumber_empty] using Nat.le_refl 0

private theorem upper_only_ascent_charge
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (clauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (forests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (trace : ODeletionPrefix M.data N.data) (one : AtomLayer M.data.layers.bounds)
    (L : ℕ) (K : LayerSelectionConstants)
    (indices : ∀ layer : AtomLayer N.data.layers.bounds,
      (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom → ℕ)
    (actual : q97ActualRecLargeUpperThinSource M N trace one L parameters.recollisionCap K indices)
    (ground : Finset N.data.incidence.Atom) (lo hi : AtomLayer N.data.layers.bounds) (cut : ℕ)
    (region : q1213AscentRegion N.data (actualGlobalThinRefinement N.data N.wellFormed indices)
      parameters.recollisionCap ground lo hi cut) :
    let R := actualGlobalThinRefinement N.data N.wellFormed indices
    let C := q1213ActualAscentContext N.data R parameters.recollisionCap ground lo hi cut actual.cap region
    (∑ k ∈ Finset.Icc C.lo C.hi,
      ((C.lineExc k).card + 2 * N.data.incidence.bondComponentNumber (C.posThin k))) ≤
      2 * trace.stepCount + 2 * ((parameters.recollisionCap + 1) *
        (∑ layer : AtomLayer N.data.layers.bounds,
          if one.val < layer.val then
            layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer else 0)) := by
  intro R C
  have closed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer := by
    intro layer
    have same : AtomLayer.cast trace.bounds_eq (AtomLayer.cast trace.bounds_eq.symm layer) = layer := by
      apply Subtype.ext
      simp only [AtomLayer.val_cast]
    have result := actual.zeroClosed (AtomLayer.cast trace.bounds_eq.symm layer)
    rw [same] at result
    exact result
  have defects := q1213_actual_total_line_zero_defects_le_steps_of_source_clauses
    (parameters := parameters) M N clauseB forests trace R actual.empty actual.cap closed
  have weighted : (∑ layer : AtomLayer N.data.layers.bounds,
      ((N.data.incidence.tr129ClauseSevenExceptions R parameters.recollisionCap layer).card +
        2 * q1213ZeroRootDefect N.data R layer)) ≤ 2 * trace.stepCount := by
    calc
      _ ≤ ∑ layer : AtomLayer N.data.layers.bounds,
          2 * ((N.data.incidence.tr129ClauseSevenExceptions R parameters.recollisionCap layer).card +
            q1213ZeroRootDefect N.data R layer) := Finset.sum_le_sum fun _ _ => by omega
      _ = 2 * ∑ layer : AtomLayer N.data.layers.bounds,
          ((N.data.incidence.tr129ClauseSevenExceptions R parameters.recollisionCap layer).card +
            q1213ZeroRootDefect N.data R layer) := (Finset.mul_sum ..).symm
      _ ≤ _ := Nat.mul_le_mul_left 2 defects
  let first := fun layer : AtomLayer N.data.layers.bounds => max (pabFloorIndex lo.val cut layer.val) 1
  let inventory := fun layer : AtomLayer N.data.layers.bounds =>
    (N.data.incidence.tr129ClauseSevenExceptions R parameters.recollisionCap layer).card +
      2 * (N.data.incidence.bondComponentNumber
        ((Finset.Icc (first layer) (parameters.recollisionCap + 1)).biUnion
          fun k => R.atomsAtThin ⟨layer, k⟩) + q1213ZeroRootDefect N.data R layer)
  have positive := upper_only_positive_union_budget M N forests trace one L parameters.recollisionCap
    K indices actual first (fun _ => le_max_right _ _)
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
    exact (N.data.incidence.forestUnion_componentNumber_le_add _ _).trans
      (Nat.add_le_add_left defect _)
  have pointwise : ∀ k ∈ Finset.Icc lo.val hi.val,
      (C.lineExc k).card + 2 * N.data.incidence.bondComponentNumber (C.posThin k) ≤
        inventory (ascLayerOf N.data.layers lo k) := by
    intro k range
    have bounds := Finset.mem_Icc.mp range
    have value := ascLayerOf_val lo (ascMemIcc lo hi bounds.1 bounds.2)
    dsimp only [inventory, first]
    rw [value]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (charged k)) _
  have split : (∑ layer : AtomLayer N.data.layers.bounds, inventory layer) =
      (∑ layer : AtomLayer N.data.layers.bounds,
        ((N.data.incidence.tr129ClauseSevenExceptions R parameters.recollisionCap layer).card +
          2 * q1213ZeroRootDefect N.data R layer)) +
      2 * (∑ layer : AtomLayer N.data.layers.bounds,
        N.data.incidence.bondComponentNumber
          ((Finset.Icc (first layer) (parameters.recollisionCap + 1)).biUnion
            fun k => R.atomsAtThin ⟨layer, k⟩)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by dsimp only [inventory]; omega
  change (∑ k ∈ Finset.Icc lo.val hi.val,
    ((C.lineExc k).card + 2 * N.data.incidence.bondComponentNumber (C.posThin k))) ≤ _
  apply (Finset.sum_le_sum pointwise).trans
  apply (tail_sum_layers_le N.data lo hi inventory).trans
  rw [split]
  exact Nat.add_le_add weighted (Nat.mul_le_mul_left 2 positive)

private theorem at_or_above_region
    (N : LabeledMolecule) (R : N.data.layers.Refinement) (gamma : ℕ)
    (empty : R.deleted = ∅)
    (parent : ∀ first second, N.data.incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first))
    (lo : AtomLayer N.data.layers.bounds) :
    q1213AscentRegion N.data R gamma
      (Finset.univ.filter (fun atom => lo.val ≤ (N.data.layers.atomLayer atom).val))
      lo N.data.layers.bounds.top 0 := by
  let A := Finset.univ.filter (fun atom : N.data.incidence.Atom =>
    lo.val ≤ (N.data.layers.atomLayer atom).val)
  refine ⟨AtomLayer.le_upper _, ?_, ?_, ?_, ?_, ?_⟩
  · apply q1213_actual_thin_region_remark105 N.data N.wellFormed R empty parent A
      (fun thin => lo.val ≤ thin.layer.val)
    · intro atom
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, empty,
        Finset.notMem_empty, not_false_eq_true, LayerData.Refinement.thinLayer]
    · intro first middle _last lower _upper increasing _decreasing
      change first.layer.val < middle.layer.val ∨
        (first.layer.val = middle.layer.val ∧ first.index ≤ middle.index) at increasing
      omega
  · intro atom _member
    rw [R.mem_survivors, empty]
    exact Finset.notMem_empty _
  · intro atom member
    exact ⟨(Finset.mem_filter.mp member).2, AtomLayer.le_upper _⟩
  · exact fun _ _ _ => Nat.zero_le _
  · intro layer index above _below _cap _bottom atom member
    have thin := (R.mem_atomsAtThin ⟨layer, index⟩ atom).mp member
    have same : N.data.layers.atomLayer atom = layer := by
      exact congrArg ThinLayer.layer thin.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [same]; exact above⟩

/-- The SAME recLarge prefix pays this true top interval by its upper-only
steps and original upper ranks. These metadata come from actual execution;
no region component bound or totalRecSmall is supplied. -/
theorem q97_actual_recLarge_top_interval_component_budget
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (clauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (forests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (trace : ODeletionPrefix M.data N.data) (one : AtomLayer M.data.layers.bounds)
    (L : ℕ) (K : LayerSelectionConstants)
    (indices : ∀ layer : AtomLayer N.data.layers.bounds,
      (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom → ℕ)
    (actual : q97ActualRecLargeUpperThinSource M N trace one L parameters.recollisionCap K indices) :
    let A := Finset.univ.filter (fun atom : N.data.incidence.Atom =>
      one.val ≤ (N.data.layers.atomLayer atom).val)
    N.data.incidence.bondComponentNumber A ≤ M.data.layers.rootLineNumber +
      2 * trace.stepCount + 2 * ((parameters.recollisionCap + 1) *
        (∑ layer : AtomLayer M.data.layers.bounds,
          if one.val < layer.val then
            layerSelectionLayerRecollisions M.data.layers M.wellFormed.bondOrientation layer else 0)) := by
  intro A
  let R := actualGlobalThinRefinement N.data N.wellFormed indices
  let lo := AtomLayer.cast trace.bounds_eq one
  have region : q1213AscentRegion N.data R parameters.recollisionCap A
      lo N.data.layers.bounds.top 0 := by
    simpa only [lo, AtomLayer.val_cast] using
      at_or_above_region N R parameters.recollisionCap actual.empty actual.ordered lo
  let C := q1213ActualAscentContext N.data R parameters.recollisionCap A
    lo N.data.layers.bounds.top 0 actual.cap region
  have charged := upper_only_ascent_charge M N clauseB forests trace one L K indices actual
    A lo N.data.layers.bounds.top 0 region
  have bound := (ascComponentNumber_le C).trans (Nat.add_le_add_left charged _)
  have top : C.rline C.hi = N.data.layers.rootLines := by
    change N.data.layers.linesCrossingAt (ascLayerOf N.data.layers lo N.data.layers.bounds.top.val) = _
    have same : ascLayerOf N.data.layers lo N.data.layers.bounds.top.val = N.data.layers.bounds.top :=
      Subtype.ext (ascLayerOf_val lo N.data.layers.bounds.top.property)
    rw [same, N.data.layers.linesCrossingAt_top_eq_rootLines]
  have rankSame : (∑ layer : AtomLayer N.data.layers.bounds,
      if one.val < layer.val then
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer else 0) =
      ∑ layer : AtomLayer M.data.layers.bounds,
        if one.val < layer.val then
          layerSelectionLayerRecollisions M.data.layers M.wellFormed.bondOrientation layer else 0 := by
    symm
    apply Fintype.sum_equiv (tail_layer_equiv trace)
    intro layer
    simp only [tail_layer_equiv, Equiv.coe_fn_mk, AtomLayer.val_cast]
    by_cases above : one.val < layer.val
    · simp only [ite_eq_left above]
      exact (q1213_actual_prefix_layer_recollisions_eq M N trace layer (forests layer)).symm
    · simp only [ite_eq_right above]
  change N.data.incidence.bondComponentNumber A ≤ _ at bound
  rw [top, q1213_actual_prefix_root_count trace, rankSame] at bound
  simpa only [LayerData.rootLineNumber, Nat.add_assoc] using bound

/-- The original (12.15) tail and actual upper-prefix budget pay the real
component bound by R_one/C6. This does not rerun the maximum-layer selector. -/
theorem q97_actual_recLarge_top_interval_component_budget_real
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (clauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (forests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (trace : ODeletionPrefix M.data N.data) (one : AtomLayer M.data.layers.bounds)
    (L : ℕ) (K : LayerSelectionConstants)
    (highest : M.data.layers.bounds.ellHi ≤ L) (lowest : M.data.layers.bounds.ellLo = 1)
    (tail : ∀ later : AtomLayer M.data.layers.bounds, one.val < later.val →
      (layerSelectionLayerRecollisions M.data.layers M.wellFormed.bondOrientation later : ℝ) ≤
        K.cSix⁻¹ * (layerSelectionLayerRecollisions M.data.layers M.wellFormed.bondOrientation one : ℝ))
    (indices : ∀ layer : AtomLayer N.data.layers.bounds,
      (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom → ℕ)
    (actual : q97ActualRecLargeUpperThinSource M N trace one L parameters.recollisionCap K indices) :
    let A := Finset.univ.filter (fun atom : N.data.incidence.Atom =>
      one.val ≤ (N.data.layers.atomLayer atom).val)
    (N.data.incidence.bondComponentNumber A : ℝ) ≤ (M.data.layers.rootLineNumber : ℝ) +
      (2 * (parameters.recollisionCap : ℝ) + 4) * ((L : ℝ) *
        (K.cSix⁻¹ * (layerSelectionLayerRecollisions M.data.layers M.wellFormed.bondOrientation one : ℝ))) := by
  intro A
  have original := q97_actual_recLarge_top_interval_component_budget
    (parameters := parameters) M N clauseB forests trace one L K indices actual
  have castBound : (N.data.incidence.bondComponentNumber A : ℝ) ≤
      (M.data.layers.rootLineNumber : ℝ) + 2 * (trace.stepCount : ℝ) +
        2 * (((parameters.recollisionCap : ℝ) + 1) *
          ((∑ layer : AtomLayer M.data.layers.bounds,
            if one.val < layer.val then layerSelectionLayerRecollisions
              M.data.layers M.wellFormed.bondOrientation layer else 0 : ℕ) : ℝ)) := by
    exact_mod_cast original
  let chosen := (Finset.univ : Finset (AtomLayer M.data.layers.bounds)).filter
    (fun layer => one.val < layer.val)
  have count : chosen.card ≤ L := by
    have whole : Fintype.card (AtomLayer M.data.layers.bounds) ≤ L := by
      rw [LayerBounds.card_atomLayer, lowest]
      have nonempty := M.data.layers.bounds.nonempty
      omega
    have chosenCount : chosen.card ≤ Fintype.card (AtomLayer M.data.layers.bounds) := by
      simpa only [Finset.card_univ] using
        (Finset.card_le_card (Finset.subset_univ chosen))
    exact chosenCount.trans whole
  have rateNonnegative : 0 ≤ K.cSix⁻¹ *
      (layerSelectionLayerRecollisions M.data.layers M.wellFormed.bondOrientation one : ℝ) :=
    mul_nonneg (inv_nonneg.mpr (zero_le_one.trans K.one_le_cSix)) (Nat.cast_nonneg _)
  have tailPaid : ((∑ layer : AtomLayer M.data.layers.bounds,
      if one.val < layer.val then
        layerSelectionLayerRecollisions M.data.layers M.wellFormed.bondOrientation layer else 0 : ℕ) : ℝ) ≤
      (L : ℝ) * (K.cSix⁻¹ *
        (layerSelectionLayerRecollisions M.data.layers M.wellFormed.bondOrientation one : ℝ)) := by
    rw [Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_zero]
    rw [← Finset.sum_filter]
    calc
      _ ≤ ∑ _layer ∈ chosen, K.cSix⁻¹ *
          (layerSelectionLayerRecollisions M.data.layers M.wellFormed.bondOrientation one : ℝ) :=
        Finset.sum_le_sum (fun layer member => tail layer (Finset.mem_filter.mp member).2)
      _ = (chosen.card : ℝ) * (K.cSix⁻¹ *
          (layerSelectionLayerRecollisions M.data.layers M.wellFormed.bondOrientation one : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count) rateNonnegative
  have coefNonnegative : 0 ≤ (parameters.recollisionCap : ℝ) + 1 :=
    add_nonneg (Nat.cast_nonneg _) (by norm_num)
  have positivePaid := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left tailPaid coefNonnegative) (by norm_num : (0 : ℝ) ≤ 2)
  have prefixPaid := mul_le_mul_of_nonneg_left actual.tailBudget (by norm_num : (0 : ℝ) ≤ 2)
  calc
    _ ≤ (M.data.layers.rootLineNumber : ℝ) + 2 * (trace.stepCount : ℝ) +
        2 * (((parameters.recollisionCap : ℝ) + 1) *
          ((∑ layer : AtomLayer M.data.layers.bounds,
            if one.val < layer.val then layerSelectionLayerRecollisions
              M.data.layers M.wellFormed.bondOrientation layer else 0 : ℕ) : ℝ)) := castBound
    _ ≤ (M.data.layers.rootLineNumber : ℝ) +
        2 * ((L : ℝ) * (K.cSix⁻¹ *
          (layerSelectionLayerRecollisions M.data.layers M.wellFormed.bondOrientation one : ℝ))) +
        2 * (((parameters.recollisionCap : ℝ) + 1) *
          ((L : ℝ) * (K.cSix⁻¹ *
            (layerSelectionLayerRecollisions M.data.layers M.wellFormed.bondOrientation one : ℝ)))) :=
      add_le_add (add_le_add_right prefixPaid _) positivePaid
    _ = _ := by ring

/-- Public readback of the existing same-prefix upper-only inventory.
The original private producer and proof remain unchanged; this export is
used by the same-original U context through inventory comparison. -/
theorem q97_actual_recLarge_upper_ascent_inventory
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (clauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (forests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (trace : ODeletionPrefix M.data N.data) (one : AtomLayer M.data.layers.bounds)
    (L : ℕ) (K : LayerSelectionConstants)
    (indices : ∀ layer : AtomLayer N.data.layers.bounds,
      (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom → ℕ)
    (actual : q97ActualRecLargeUpperThinSource M N trace one L parameters.recollisionCap K indices)
    (ground : Finset N.data.incidence.Atom) (lo hi : AtomLayer N.data.layers.bounds) (cut : ℕ)
    (region : q1213AscentRegion N.data (actualGlobalThinRefinement N.data N.wellFormed indices)
      parameters.recollisionCap ground lo hi cut) :
    let R := actualGlobalThinRefinement N.data N.wellFormed indices
    let C := q1213ActualAscentContext N.data R parameters.recollisionCap ground lo hi cut actual.cap region
    (∑ k ∈ Finset.Icc C.lo C.hi,
      ((C.lineExc k).card + 2 * N.data.incidence.bondComponentNumber (C.posThin k))) ≤
      2 * trace.stepCount + 2 * ((parameters.recollisionCap + 1) *
        (∑ layer : AtomLayer N.data.layers.bounds,
          if one.val < layer.val then
            layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer else 0)) := by
  exact upper_only_ascent_charge M N clauseB forests trace one L K indices actual
    ground lo hi cut region

end
end Boltzmann.HardSphere
