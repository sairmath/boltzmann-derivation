module

public import Boltzmann.Estimates.Prop1213ActualPrefixExactCounts

/-!
# Count total physical-component growth only once per actual deletion

The physical atom fibers partition the whole atom carrier. Sum the exact
per-layer component/atom balance over the actual layer equivalence, then
cancel the exact whole-atom deletion count. This avoids charging every
physical layer the entire prefix length.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators

private def layerEquiv {source target : MoleculeData} (trace : ODeletionPrefix source target) :
    AtomLayer source.layers.bounds ≃ AtomLayer target.layers.bounds where
  toFun := AtomLayer.cast trace.bounds_eq
  invFun := AtomLayer.cast trace.bounds_eq.symm
  left_inv := by intro layer; apply Subtype.ext; simp only [AtomLayer.val_cast]
  right_inv := by intro layer; apply Subtype.ext; simp only [AtomLayer.val_cast]

/-- The actual physical atom fibers count each original atom exactly once. -/
theorem q1213_sum_physical_atom_count (data : MoleculeData) :
    (∑ layer : AtomLayer data.layers.bounds, (data.layers.atomsAt layer).card) =
      Fintype.card data.incidence.Atom := by
  classical
  let atoms : (Σ layer : AtomLayer data.layers.bounds,
      data.incidence.AtomIn (data.layers.atomsAt layer)) ≃ data.incidence.Atom :=
    (Equiv.sigmaCongrRight fun layer => Equiv.subtypeEquivRight fun atom =>
      data.layers.mem_atomsAt layer atom).trans (Equiv.sigmaFiberEquiv data.layers.atomLayer)
  have count := Fintype.card_congr atoms
  simpa only [Fintype.card_sigma, Fintype.card_coe] using count

/-- Under the ORIGINAL auxiliary forests, the total number of physical
complete components grows by exactly the actual prefix stepCount. All
layers, including unselected ones and empty-line components, are included. -/
theorem q1213_actual_prefix_total_complete_component_count
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    (forests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer) :
    (∑ layer : AtomLayer N.data.layers.bounds, Nat.card (N.data.ExactLayerComponent layer)) =
      (∑ layer : AtomLayer M.data.layers.bounds, Nat.card (M.data.ExactLayerComponent layer)) + trace.stepCount := by
  classical
  have total : (∑ layer : AtomLayer N.data.layers.bounds,
      (Nat.card (N.data.ExactLayerComponent layer) + (N.data.layers.atomsAt layer).card)) =
      ∑ layer : AtomLayer M.data.layers.bounds,
        (Nat.card (M.data.ExactLayerComponent layer) + (M.data.layers.atomsAt layer).card) := by
    symm
    apply Fintype.sum_equiv (layerEquiv trace)
    intro layer
    exact (q1213_actual_prefix_physical_component_atom_balance M N trace layer (forests layer)).symm
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    q1213_sum_physical_atom_count N.data, q1213_sum_physical_atom_count M.data] at total
  have loss := q1213_actual_prefix_total_atom_count trace
  omega

end Boltzmann.HardSphere
