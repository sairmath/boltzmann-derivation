module

public import Boltzmann.Estimates.Prop129ActualClosedPrefixExceptions
public import Boltzmann.Estimates.Prop1213ActualUpperNumeric

/-!
# Proposition 12.9(8) with the actual source and printed constant two

The actual post-surgery refinement has no further erased atoms. Its thin
prefix before (l+1,0) is therefore exactly the current physical closed
prefix through l. The proved actual O-prefix exception bound and the
existing source sum-rho deletion budget give the printed 2R bound for
the original Definition 3.19 alternatives. No add-back constant, original
single-set vanishing, cycle correspondence or final count is an input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

/-- With no further deletions, the real thin successor-zero prefix is
exactly the same molecule's physical closed prefix, on literal atom IDs. -/
theorem q129_actual_thin_successor_prefix (data : MoleculeData)
    (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (layer : AtomLayer data.layers.bounds) (xi : ThinLayer data.layers.bounds)
    (zero : xi.index = 0) (successor : xi.layer.val = layer.val + 1) :
    R.atomsThinIio xi = data.layers.regularClosedPrefixAtoms layer := by
  have recovered := data.incidence.tr129atomsThinIio_union_deleted R zero
  rw [empty, Finset.empty_inter, Finset.union_empty] at recovered
  rw [recovered]
  ext atom
  rw [data.layers.mem_atomsIio, data.layers.mem_regularClosedPrefixAtoms]
  omega

/-- Proposition 12.9(8) on the SAME actual molecule and actual thin prefix:
at most two exceptions per genuine O-surgery step. -/
theorem q129_actual_clause_eight_steps (M N : LabeledMolecule)
    {parameters : MoleculeData.Definition320Parameters}
    (exactF : MoleculeData.ExactIsFRepresentative parameters M)
    (trace : ODeletionPrefix M.data N.data)
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (layer : AtomLayer N.data.layers.bounds) (xi : ThinLayer N.data.layers.bounds)
    (zero : xi.index = 0) (successor : xi.layer.val = layer.val + 1) :
    (N.data.tr129SingleLines N.wellFormed layer (R.atomsThinIio xi)).card ≤ 2 * trace.stepCount := by
  rw [q129_actual_thin_successor_prefix N.data R empty layer xi zero successor]
  let original := AtomLayer.cast trace.bounds_eq.symm layer
  have same : AtomLayer.cast trace.bounds_eq original = layer := by
    apply Subtype.ext
    simp only [original, AtomLayer.val_cast]
  have count := q129_actual_closed_prefix_exceptions_le_steps M N exactF trace original
  rw [same] at count
  exact count

/-- The existing actual selected-source deletion budget supplies the
paper's SAME total R, giving the printed 2R bound for original molecular
exceptions. The budget is precisely the law emitted by the actual source. -/
theorem q129_actual_clause_eight_rho (M N : LabeledMolecule)
    {parameters : MoleculeData.Definition320Parameters}
    (exactF : MoleculeData.ExactIsFRepresentative parameters M)
    (trace : ODeletionPrefix M.data N.data) (chosen : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (layer : AtomLayer N.data.layers.bounds) (xi : ThinLayer N.data.layers.bounds)
    (zero : xi.index = 0) (successor : xi.layer.val = layer.val + 1) :
    (N.data.tr129SingleLines N.wellFormed layer (R.atomsThinIio xi)).card ≤
      2 * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation :=
  (q129_actual_clause_eight_steps M N exactF trace R empty layer xi zero successor).trans
    (Nat.mul_le_mul_left 2
      (q1213_actual_selected_steps_le_total_recollisions M N exactF trace chosen budget))

end Boltzmann.HardSphere
