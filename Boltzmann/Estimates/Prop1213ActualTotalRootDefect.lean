module

public import Boltzmann.Estimates.Prop1213ActualRootDefect
public import Boltzmann.Estimates.Prop1213ActualUpperNumeric

/-!
# Total missing-root budget on the same actual prefix

Sum the literal unrooted-component inventory over all physical layers.
The original rooted inventory cancels against the exact total component
balance, so a deleted O atom is charged only once, not once per layer.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

private def layerEquiv {source target : MoleculeData} (trace : ODeletionPrefix source target) :
    AtomLayer source.layers.bounds ≃ AtomLayer target.layers.bounds where
  toFun := AtomLayer.cast trace.bounds_eq
  invFun := AtomLayer.cast trace.bounds_eq.symm
  left_inv := by intro layer; apply Subtype.ext; simp only [AtomLayer.val_cast]
  right_inv := by intro layer; apply Subtype.ext; simp only [AtomLayer.val_cast]

/-- Across ALL current physical layers, rootless complete components cost
at most the number of actual O deletions in this prefix. -/
theorem q1213_actual_prefix_total_unrooted_le_steps
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (trace : ODeletionPrefix M.data N.data) :
    (∑ layer : AtomLayer N.data.layers.bounds,
      (q1213UnrootedPhysicalComponents N.data layer).card) ≤ trace.stepCount := by
  classical
  have summed := Finset.sum_le_sum (s := (Finset.univ : Finset (AtomLayer M.data.layers.bounds)))
    (fun layer _ => q1213_actual_prefix_unrooted_count_add_original_le M N member trace layer)
  have bad : (∑ layer : AtomLayer M.data.layers.bounds,
      (q1213UnrootedPhysicalComponents N.data (AtomLayer.cast trace.bounds_eq layer)).card) =
      ∑ layer : AtomLayer N.data.layers.bounds, (q1213UnrootedPhysicalComponents N.data layer).card :=
    Fintype.sum_equiv (layerEquiv trace) _ _ (fun _ => rfl)
  have all : (∑ layer : AtomLayer M.data.layers.bounds,
      Nat.card (N.data.ExactLayerComponent (AtomLayer.cast trace.bounds_eq layer))) =
      ∑ layer : AtomLayer N.data.layers.bounds, Nat.card (N.data.ExactLayerComponent layer) :=
    Fintype.sum_equiv (layerEquiv trace) _ _ (fun _ => rfl)
  rw [Finset.sum_add_distrib, bad, all] at summed
  have growth := q1213_actual_prefix_total_complete_component_count M N trace
    (fun layer => member.2.2.2.2.2.1.1 layer)
  omega

/-- The source's actual selected-layer deletion budget pays all current
missing roots using the SAME target's Definition 7.1 total R. -/
theorem q1213_actual_selected_total_unrooted_le_recollisions
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (trace : ODeletionPrefix M.data N.data) (chosen : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer)) :
    (∑ layer : AtomLayer N.data.layers.bounds,
      (q1213UnrootedPhysicalComponents N.data layer).card) ≤
      layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation :=
  (q1213_actual_prefix_total_unrooted_le_steps M N member trace).trans
    (q1213_actual_selected_steps_le_total_recollisions M N member trace chosen budget)

end Boltzmann.HardSphere
