module

public import Boltzmann.Estimates.Prop1213HalfUpperCrossingLoss
public import Boltzmann.Estimates.Prop1213ActualUpperNumeric

/-!
# Actual upper-fiber cost for the corrected half-rho selector

The original source supplies positive-fiber recollision bounds and the
zero-fiber physical-component injection. Charge physical splitting to the
SAME O-prefix budget. Combine these genuine source bounds with the actual
half-selector crossing and recollision estimates, keeping its literal
upper fiber and original full rho throughout.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

/-- Every actual thin fiber is paid by its original physical crossing
count plus two total recollision counts, including the zero fiber. -/
theorem q1213_actual_thin_fiber_coarse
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
    (layer : AtomLayer N.data.layers.bounds) (k : ℕ) :
    N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
      layerSelectionCrossingCount N.data.layers layer +
        2 * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation := by
  have steps := q1213_actual_selected_steps_le_total_recollisions M N member trace chosen budget
  rcases Nat.eq_zero_or_pos k with isZero | isPositive
  · let original := AtomLayer.cast trace.bounds_eq.symm layer
    have same : AtomLayer.cast trace.bounds_eq original = layer := by
      apply Subtype.ext
      simp only [original, AtomLayer.val_cast]
    have fiber := zero original
    have physical := q1213_actual_prefix_physical_components_le_crossings_add_steps M N member trace original
    rw [same] at fiber physical
    rw [isZero]
    omega
  · have fiber := positive layer k isPositive
    have total := b1213LayerRecollisions_le_total N.wellFormed.bondOrientation layer
    omega

/-- The corrected original selector pays the actual selected upper
fiber by 4/C6 times rhoThird, with no legacy selector or target count. -/
theorem q1213_actual_half_none_upper_component_bound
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
    {K : LayerSelectionConstants} (upper : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower upper) (absent : lower.zetaD = none) (six : 2 ≤ K.cSix)
    (reduction : q1213OriginalReduction M K) (L : ℕ) (layerCap : M.data.layers.bounds.ellHi ≤ L)
    (thin : K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ L ≤ K.cSix⁻¹ ^ (parameters.recollisionCap + 2)) :
    (N.data.incidence.bondComponentNumber (R.atomsAtThin upper.zetaU) : ℝ) ≤
      4 * K.cSix⁻¹ * (lower.rhoThird : ℝ) := by
  have coarse := q1213_actual_thin_fiber_coarse M N member trace chosen budget R positive zero upper.layerOne upper.thinIndex
  have castCount : (N.data.incidence.bondComponentNumber (R.atomsAtThin upper.zetaU) : ℝ) ≤
      (layerSelectionCrossingCount N.data.layers upper.layerOne : ℝ) +
        2 * (layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation : ℝ) := by
    exact_mod_cast coarse
  have sourceReduction := q1213_actual_prefix_original_reduction M N member trace K reduction
  have nativeCap : N.data.layers.bounds.ellHi ≤ L := by rw [← trace.bounds_eq]; exact layerCap
  have crossing := q1213_half_none_upper_crossing_bound upper lower absent six L thin
  have recollisions := q1217_half_none_recollision_bound upper lower absent six sourceReduction L nativeCap thin
  linarith

end Boltzmann.HardSphere
