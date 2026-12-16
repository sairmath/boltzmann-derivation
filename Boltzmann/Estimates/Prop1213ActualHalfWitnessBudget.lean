module

public import Boltzmann.Estimates.Prop1213OriginalHalfDensity

/-!
# The actual sparse-witness budget is bounded by original full rho

Each boundary count, including H0, is a term in the literal full original
rho. The source-derived inequalities rhoThird <= rhoSecond <= rhoPrime
therefore bound the sparse-witness slot budget by this same rho. Exact
transport through the actual O-prefix retains the pre-deletion quantity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

/-- Every original physical boundary, including H0, is paid by the exact
full Definition 7.1 rho with its original nonnegative recollision term. -/
theorem q1213_original_boundary_count_le_rho (M : LabeledMolecule)
    (boundary : q1213Boundary M.data.layers.bounds) : q1213BoundaryCount M boundary ≤ M.definition71Rho := by
  rw [q1213_original_rho_boundary_sum]
  exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ boundary)).trans
    (Nat.le_add_right _ _)

/-- The actual selected lower density itself is a valid O(rho) sparse
witness budget, proved from the unchanged original boundary counts. -/
theorem q1213_half_witness_budget_le_rho (M : LabeledMolecule)
    (R : M.data.layers.Refinement) {gamma : ℕ} {K : LayerSelectionConstants}
    (upper : q1213OriginalHalfUpper M R gamma K) (lower : q1213OriginalHalfLower upper)
    (six : 2 ≤ K.cSix) : lower.rhoThird ≤ M.definition71Rho := by
  exact (q1213_half_lower_density lower six).2.2.trans
    ((q1213_half_upper_density upper six).2.2.trans (q1213_original_boundary_count_le_rho M upper.boundary))

/-- The SAME actual sparse budget is bounded by the original pre-O full
rho; exact prefix transport is derived from original exact-F membership. -/
theorem q1213_actual_half_witness_budget_le_original_rho
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M) (trace : ODeletionPrefix M.data N.data)
    (R : N.data.layers.Refinement) {K : LayerSelectionConstants}
    (upper : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower upper) (six : 2 ≤ K.cSix) : lower.rhoThird ≤ M.definition71Rho := by
  have bound := q1213_half_witness_budget_le_rho N R upper lower six
  rwa [q1213_actual_prefix_original_rho M N trace (fun layer => member.2.2.2.2.2.1.1 layer)] at bound

end Boltzmann.HardSphere
