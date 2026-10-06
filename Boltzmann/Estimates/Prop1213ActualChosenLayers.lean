module

public import Boltzmann.Estimates.Prop1213ActualPhysicalCutoff

/-!
# Actual selected thin layers belong to the original refinement range

Refine precisely the original physical layers through the cutoff ell1
chosen before the O prefix. Every later Definition 12.12 selector has this
same ell1, while any selected lower thin layer lies below its upper thin
layer. Thus both physical layers are in the actual originally chosen range.
No chosen-membership certificate or extra refinement above ell1 is supplied.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- The printed chosen range through original ell1 contains the physical
layers of BOTH later selected thin layers, whenever the lower one exists. -/
theorem q1213_actual_selected_layers_in_original_cutoff
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (trace : ODeletionPrefix M.data N.data) (K : LayerSelectionConstants)
    (below one : AtomLayer M.data.layers.bounds) (adjacent : below.val + 1 = one.val)
    (crossing : K.cSeven⁻¹ ^ below.val *
      (layerSelectionRho M.data.layers M.wellFormed.bondOrientation : ℝ) ≤
        (layerSelectionCrossingCount M.data.layers below : ℝ))
    (later : ∀ layer : AtomLayer M.data.layers.bounds, one.val ≤ layer.val →
      (layerSelectionCrossingCount M.data.layers layer : ℝ) <
        K.cSeven⁻¹ ^ layer.val * (layerSelectionRho M.data.layers M.wellFormed.bondOrientation : ℝ))
    {R : N.data.layers.Refinement} {gamma : ℕ}
    (sel : Definition1212 N.data.layers N.wellFormed.bondOrientation R gamma K) :
    let chosen := Finset.univ.filter (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)
    AtomLayer.cast trace.bounds_eq.symm sel.upper.layerOne ∈ chosen ∧
      ∀ lower, sel.zetaD = some lower →
        AtomLayer.cast trace.bounds_eq.symm lower.layer ∈ chosen := by
  intro chosen
  have cutoffs := q1213_actual_prefix_physical_cutoff M N member trace K below one
    adjacent crossing later sel.upper
  have same := congrArg Subtype.val cutoffs.2
  simp only [AtomLayer.val_cast] at same
  constructor
  · change AtomLayer.cast trace.bounds_eq.symm sel.upper.layerOne ∈
      Finset.univ.filter (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, AtomLayer.val_cast]
    exact same.le
  · intro lower selected
    change AtomLayer.cast trace.bounds_eq.symm lower.layer ∈
      Finset.univ.filter (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, AtomLayer.val_cast]
    have belowUpper := ThinLayer.lt_of_le_of_lt (sel.zetaD_le lower selected) sel.upper.zetaZero_lt
    change lower.layer.val < sel.upper.layerOne.val ∨
      lower.layer.val = sel.upper.layerOne.val ∧ lower.index < sel.upper.thinIndex at belowUpper
    omega

end Boltzmann.HardSphere
