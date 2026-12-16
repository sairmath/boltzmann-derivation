module

public import Boltzmann.Estimates.Prop1213ActualSelectionBudgets

/-!
# Actual physical atom loss is charged to the literal deletion steps

Each certified surgery identifies the retained original physical atoms
with the target physical atoms. At most its one original O site is lost
from a queried layer. Compose along the SAME actual deletion prefix.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

private def retainedPhysicalAtoms {source target : MoleculeData}
    (deletion : ODeletion source target) (layer : AtomLayer source.layers.bounds) :
    {atom // atom ∈ (source.layers.atomsAt layer).erase deletion.site.atom} ≃
      target.incidence.AtomIn (target.layers.atomsAt (AtomLayer.cast deletion.bounds_eq layer)) where
  toFun atom :=
    ⟨deletion.atomEquiv ⟨atom.1, (Finset.mem_erase.mp atom.2).1⟩,
      (target.layers.mem_atomsAt _ _).mpr (by
        rw [deletion.atomLayer_map, (source.layers.mem_atomsAt _ _).mp (Finset.mem_erase.mp atom.2).2])⟩
  invFun atom :=
    ⟨(deletion.atomEquiv.symm atom.1).1, Finset.mem_erase.mpr
      ⟨(deletion.atomEquiv.symm atom.1).2, (source.layers.mem_atomsAt _ _).mpr (by
        have same := deletion.atomLayer_map (deletion.atomEquiv.symm atom.1)
        rw [Equiv.apply_symm_apply, (target.layers.mem_atomsAt _ _).mp atom.2] at same
        apply Subtype.ext
        have values := congrArg Subtype.val same
        simpa only [AtomLayer.val_cast] using values.symm)⟩⟩
  left_inv atom := by
    apply Subtype.ext
    exact congrArg (fun retained : RetainedODeletionAtom deletion.site => retained.val)
      (deletion.atomEquiv.symm_apply_apply ⟨atom.1, (Finset.mem_erase.mp atom.2).1⟩)
  right_inv atom := by
    apply Subtype.ext
    exact deletion.atomEquiv.apply_symm_apply _

/-- A single actual deletion loses at most its literal site from any
queried physical layer, with every target atom read through atomEquiv. -/
theorem q1213_actual_step_physical_atom_count
    {source target : MoleculeData} (deletion : ODeletion source target)
    (layer : AtomLayer source.layers.bounds) :
    (source.layers.atomsAt layer).card ≤
      (target.layers.atomsAt (AtomLayer.cast deletion.bounds_eq layer)).card + 1 := by
  classical
  have count := Fintype.card_congr (retainedPhysicalAtoms deletion layer)
  simp only [Fintype.card_coe] at count
  by_cases present : deletion.site.atom ∈ source.layers.atomsAt layer
  · have erased := Finset.card_erase_add_one present
    omega
  · rw [Finset.erase_eq_of_notMem present] at count
    omega

/-- The SAME prefix's physical atom loss is bounded by its actual
stepCount. No global atom budget or successful refinement is an input. -/
theorem q1213_actual_prefix_physical_atom_count
    {source target : MoleculeData} (trace : ODeletionPrefix source target) :
    ∀ layer : AtomLayer source.layers.bounds,
      (source.layers.atomsAt layer).card ≤
        (target.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)).card + trace.stepCount := by
  induction trace with
  | done _ _ => intro layer; exact Nat.le_refl _
  | @step source middle target first rest ih =>
      intro layer
      have stepBound := q1213_actual_step_physical_atom_count first layer
      have restBound := ih (AtomLayer.cast first.bounds_eq layer)
      have same : AtomLayer.cast rest.bounds_eq (AtomLayer.cast first.bounds_eq layer) =
          AtomLayer.cast (ODeletionPrefix.step first rest).bounds_eq layer := by
        apply Subtype.ext
        simp only [AtomLayer.val_cast]
      rw [same] at restBound
      change (source.layers.atomsAt layer).card ≤
        (target.layers.atomsAt (AtomLayer.cast (ODeletionPrefix.step first rest).bounds_eq layer)).card +
          (rest.stepCount + 1)
      omega

end
end Boltzmann.HardSphere
