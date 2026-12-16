module

public import Boltzmann.Estimates.Prop1213DisjointRootDefects

/-!
# The actual ascent inventory retains the printed coefficient

Atomless line exceptions and nonempty zero-thin components share one
complete-root-defect budget. Charge that budget at most twice and positive
thin components twice. The result is the original (2 Gamma + 4) R, on the
same target molecule and original selected-layer deletion trace.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

/-- Literal zero-thin atom components meeting no crossing particle line. -/
noncomputable def q1213ZeroRootDefect (data : MoleculeData) (R : data.layers.Refinement)
    (layer : AtomLayer data.layers.bounds) : ℕ :=
  Nat.card {component : data.incidence.BondComponent (R.atomsAtThin ⟨layer, 0⟩) //
    ¬ ∃ line : data.incidence.Line, data.layers.LineCrossesAt line layer ∧
      data.incidence.tr129ComponentMeetsLine (R.atomsAtThin ⟨layer, 0⟩) component line}

/-- Line exceptions and zero-thin root defects together consume at most
one deletion budget, over all target physical layers. -/
theorem q1213_actual_total_line_zero_defects_le_steps
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (trace : ODeletionPrefix M.data N.data) (R : N.data.layers.Refinement)
    (empty : R.deleted = ∅) (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (closed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer) :
    (∑ layer : AtomLayer N.data.layers.bounds,
      ((N.data.incidence.tr129ClauseSevenExceptions R parameters.recollisionCap layer).card +
        q1213ZeroRootDefect N.data R layer)) ≤ trace.stepCount := by
  apply le_trans (Finset.sum_le_sum fun layer _ => ?_)
    (q1213_actual_prefix_total_unrooted_le_steps M N member trace)
  exact q1213_actual_line_and_subset_defects_le_unrooted N.data N.wellFormed R parameters.recollisionCap
    empty cap layer _ (N.data.incidence.tr129atomsAtThinZero_subset_atomsAt R layer) (closed layer)

/-- The weighted actual root-defect inventory costs at most twice the SAME
target's total R; line and nonempty component defects are not double-booked. -/
theorem q1213_actual_selected_weighted_root_defects_le
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (trace : ODeletionPrefix M.data N.data) (chosen : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (closed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer) :
    (∑ layer : AtomLayer N.data.layers.bounds,
      ((N.data.incidence.tr129ClauseSevenExceptions R parameters.recollisionCap layer).card +
        2 * q1213ZeroRootDefect N.data R layer)) ≤
      2 * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation := by
  have sumBound := q1213_actual_total_line_zero_defects_le_steps M N member trace R empty cap closed
  have steps := q1213_actual_selected_steps_le_total_recollisions M N member trace chosen budget
  calc
    _ ≤ ∑ layer : AtomLayer N.data.layers.bounds,
        2 * ((N.data.incidence.tr129ClauseSevenExceptions R parameters.recollisionCap layer).card +
          q1213ZeroRootDefect N.data R layer) :=
      Finset.sum_le_sum fun _ _ => by omega
    _ = 2 * ∑ layer : AtomLayer N.data.layers.bounds,
        ((N.data.incidence.tr129ClauseSevenExceptions R parameters.recollisionCap layer).card +
          q1213ZeroRootDefect N.data R layer) := (Finset.mul_sum ..).symm
    _ ≤ _ := Nat.mul_le_mul_left 2 (sumBound.trans steps)

/-- The actual inventory available to the ascent has exactly the printed
(2 Gamma + 4) R bound, for any choice of positive-fiber lower endpoints. -/
theorem q1213_actual_selected_ascent_inventory_bound
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (trace : ODeletionPrefix M.data N.data) (chosen : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (closed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (first : AtomLayer N.data.layers.bounds → ℕ) (firstPositive : ∀ layer, 1 ≤ first layer) :
    (∑ layer : AtomLayer N.data.layers.bounds,
      ((N.data.incidence.tr129ClauseSevenExceptions R parameters.recollisionCap layer).card +
        2 * (N.data.incidence.bondComponentNumber
          ((Finset.Icc (first layer) (parameters.recollisionCap + 1)).biUnion
            fun k => R.atomsAtThin ⟨layer, k⟩) + q1213ZeroRootDefect N.data R layer))) ≤
      (2 * parameters.recollisionCap + 4) *
        layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation := by
  have defects := q1213_actual_selected_weighted_root_defects_le M N member trace chosen budget R empty cap closed
  have pos : (∑ layer : AtomLayer N.data.layers.bounds,
      N.data.incidence.bondComponentNumber
        ((Finset.Icc (first layer) (parameters.recollisionCap + 1)).biUnion
          fun k => R.atomsAtThin ⟨layer, k⟩)) ≤
      (parameters.recollisionCap + 1) *
        layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation := by
    unfold layerSelectionTotalRecollisions
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun layer _ => N.data.incidence.ascPosThinNumber_le N.wellFormed.bondOrientation
      R parameters.recollisionCap layer (first layer) (firstPositive layer) (fun k hk _ => positive layer k hk)
  have split : (∑ layer : AtomLayer N.data.layers.bounds,
      ((N.data.incidence.tr129ClauseSevenExceptions R parameters.recollisionCap layer).card +
        2 * (N.data.incidence.bondComponentNumber
          ((Finset.Icc (first layer) (parameters.recollisionCap + 1)).biUnion
            fun k => R.atomsAtThin ⟨layer, k⟩) + q1213ZeroRootDefect N.data R layer))) =
      (∑ layer : AtomLayer N.data.layers.bounds,
        ((N.data.incidence.tr129ClauseSevenExceptions R parameters.recollisionCap layer).card +
          2 * q1213ZeroRootDefect N.data R layer)) +
      2 * (∑ layer : AtomLayer N.data.layers.bounds,
        N.data.incidence.bondComponentNumber
          ((Finset.Icc (first layer) (parameters.recollisionCap + 1)).biUnion
            fun k => R.atomsAtThin ⟨layer, k⟩)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by omega
  rw [split]
  have factor : (2 * parameters.recollisionCap + 4) *
      layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation =
      2 * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation +
        2 * ((parameters.recollisionCap + 1) *
          layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation) := by ring
  rw [factor]
  exact Nat.add_le_add defects (Nat.mul_le_mul_left 2 pos)

end Boltzmann.HardSphere
