module

public import Boltzmann.Estimates.Prop1213ActualComponentGrowth

/-!
# Actual selected upper thin components satisfy the printed numerical bound

Charge possible post-deletion complete-component splitting to the original
sum-rho deletion budget. The SAME actual target retains total R and the
original Reduction 1 inputs. Positive fibers use their current physical R;
zero fibers use their proved physical-component injection. Target Clause
(1b), complete Refinement.WellFormed and a final count oracle are unnecessary.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

/-- The actual selected-layer sum-rho cost is at most the target's SAME
total Definition 7.1 R. Original ExactIsF supplies all queried forests. -/
theorem q1213_actual_selected_steps_le_total_recollisions
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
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

/-- The actual target's upper selected thin count satisfies the original
10 C5^-1 rho''' bound, charging zero-fiber splitting to the SAME prefix's
proved original deletion budget. All fiber premises are the source laws
already produced together in batch 527, not the claimed output estimate. -/
theorem q1213_actual_selected_upper_component_bound
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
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
    (reduction : LayerSelectionReduction M.data.layers M.wellFormed.bondOrientation K)
    (sel : Definition1212 N.data.layers N.wellFormed.bondOrientation R parameters.recollisionCap K)
    (constants : b1213ConstantRelations K sel.upper.layerBelow.1 sel.upper.thinIndex
      (b1213Exponent sel) parameters.recollisionCap) :
    (N.data.incidence.bondComponentNumber (R.atomsAtThin sel.upper.zetaU) : ℝ) ≤
      10 * K.cFive⁻¹ * (sel.rhoThird : ℝ) := by
  have steps := q1213_actual_selected_steps_le_total_recollisions M N member trace chosen budget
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
      have physical := q1213_actual_prefix_physical_components_le_crossings_add_steps M N member trace original
      rw [same] at fiber physical
      change N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨sel.upper.layerOne, sel.upper.thinIndex⟩) ≤ _
      rw [isZero]
      omega
    · have fiber := positive sel.upper.layerOne sel.upper.thinIndex isPositive
      have total := b1213LayerRecollisions_le_total N.wellFormed.bondOrientation sel.upper.layerOne
      exact fiber.trans (total.trans (scale.trans (Nat.le_add_left _ _)))
  have targetReduction := q1213_actual_prefix_layer_selection_reduction M N member trace K reduction
  have castBound : (N.data.incidence.bondComponentNumber (R.atomsAtThin sel.upper.zetaU) : ℝ) ≤
      (layerSelectionCrossingCount N.data.layers sel.upper.layerOne : ℝ) +
        (((parameters.recollisionCap + 2) * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation : ℕ) : ℝ) := by
    exact_mod_cast coarse
  apply b1213Target K sel.rhoThird (m := 2) (by norm_num)
  calc
    _ ≤ _ := castBound
    _ ≤ K.cFive⁻¹ * (sel.rhoThird : ℝ) + K.cFive⁻¹ * (sel.rhoThird : ℝ) :=
      add_le_add (b1213Crossing_bound sel constants) (b1213LayerRecollisions_bound sel targetReduction constants)
    _ = _ := (two_mul _).symm

end Boltzmann.HardSphere
