module

public import Boltzmann.Estimates.Prop1213ActualComponentGrowth

/-!
# Exact component and atom accounting on the actual prefix

Before replacing local losses by upper bounds, retain the exact physical
rank identity. Globally every certified O-deletion removes exactly one
atom. These identities prepare a total exceptional-component budget without
charging the same deletion separately at every physical layer.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

/-- Exact queried-layer accounting: component growth equals physical
atom loss, because the SAME actual prefix preserves lines and rank. -/
theorem q1213_actual_prefix_physical_component_atom_balance
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    (layer : AtomLayer M.data.layers.bounds)
    (forest : M.data.ExactLayerClusterGraphIsForest M.wellFormed layer) :
    Nat.card (N.data.ExactLayerComponent (AtomLayer.cast trace.bounds_eq layer)) +
        (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)).card =
      Nat.card (M.data.ExactLayerComponent layer) + (M.data.layers.atomsAt layer).card := by
  have before := q1213_physical_recollision_complete_count M layer
  have after := q1213_physical_recollision_complete_count N (AtomLayer.cast trace.bounds_eq layer)
  have rank := q1213_actual_prefix_physical_recollision_eq M N trace layer forest
  have lines := Fintype.card_congr (trace.exactLayerLineEquiv layer)
  simp only [MoleculeData.ExactLayerLine, Fintype.card_coe] at lines
  omega

private theorem step_atom_count {source target : MoleculeData} (deletion : ODeletion source target) :
    Fintype.card target.incidence.Atom + 1 = Fintype.card source.incidence.Atom := by
  classical
  let retained : RetainedODeletionAtom deletion.site ≃
      {atom // atom ∈ (Finset.univ : Finset source.incidence.Atom).erase deletion.site.atom} :=
    Equiv.subtypeEquivRight fun atom => by simp only [Finset.mem_erase, Finset.mem_univ, and_true]
  have count := Fintype.card_congr (retained.symm.trans deletion.atomEquiv)
  rw [Fintype.card_coe] at count
  have erased := Finset.card_erase_add_one (Finset.mem_univ deletion.site.atom)
  rw [Finset.card_univ, count] at erased
  exact erased

/-- Count ALL original atoms, not merely C atoms. Every actual prefix
step removes its one original O site, including off-layer deletions. -/
theorem q1213_actual_prefix_total_atom_count
    {source target : MoleculeData} (trace : ODeletionPrefix source target) :
    Fintype.card target.incidence.Atom + trace.stepCount = Fintype.card source.incidence.Atom := by
  induction trace with
  | done _ _ => rfl
  | step first rest ih =>
      have one := step_atom_count first
      change _ + (rest.stepCount + 1) = _
      omega

end Boltzmann.HardSphere
