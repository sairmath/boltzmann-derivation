module

public import Boltzmann.Estimates.Prop1213ActualUpperNumeric

/-!
# The same actual source bounds every initial thin range

Keep the zero term separate and charge only the remaining positive terms.
The actual deletion cost occupies the one remaining R term, yielding the
same crossing + (Gamma + 2) R bound. No all-layer forest or target root
condition is added. This is the local-range input to later interval counts.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

private theorem sum_range_positive (c : ℕ → ℕ) (C R : ℕ) (zero : c 0 ≤ C)
    (positive : ∀ k, 1 ≤ k → c k ≤ R) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), c k) ≤ C + n * R := by
  induction n with
  | zero => simpa only [Nat.zero_add, Finset.sum_range_one, Nat.zero_mul, Nat.add_zero] using zero
  | succ n ih =>
      rw [Finset.sum_range_succ]
      have bound := positive (n + 1) (by omega)
      simp only [Nat.succ_mul]
      omega

/-- Every initial thin range in the same actual physical layer satisfies
crossings + (Gamma + 2) R, including the empty range and index-zero fiber. -/
theorem q1213_actual_selected_thin_range_count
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
      have physical := q1213_actual_prefix_physical_components_le_crossings_add_steps M N member trace original
      rw [same] at fiber physical
      have unionCount := N.data.incidence.b1213BondComponentNumber_biUnion_le (Finset.range (n + 1))
        (fun k => R.atomsAtThin ⟨layer, k⟩)
      have sumBound := sum_range_positive (fun k => N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩))
        (N.data.incidence.bondComponentNumber (N.data.layers.atomsAt layer))
        (layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
        fiber (positive layer) n
      have steps := q1213_actual_selected_steps_le_total_recollisions M N member trace chosen budget
      have localBudget := b1213LayerRecollisions_le_total N.wellFormed.bondOrientation layer
      have product := Nat.mul_le_mul_left n localBudget
      have totalScale := Nat.mul_le_mul_right
        (layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation) cap
      change N.data.incidence.bondComponentNumber
        ((Finset.range (n + 1)).biUnion fun k => R.atomsAtThin ⟨layer, k⟩) ≤ _
      rw [Nat.succ_mul n] at totalScale
      omega

end Boltzmann.HardSphere
