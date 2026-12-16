module

public import Boltzmann.Molecule.Section14InputTwist
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The actual remainder-input subsets of Section 14.3, Point 1

Expand the original full Q, including its original positive clock shift
and strict time domain, over the literal subsets of original bottom ends.
Each subset records exactly the factors replaced by the preceding-layer
remainder. No extra phase carrier or integral source is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
open Classical
open scoped BigOperators
noncomputable section

/-- The literal summand selected by V in the expansion of the full Q. -/
def section14SubleadingInputQ {d : ℕ} (data : MoleculeData) (tau : PositiveLayerWidth)
    (f remainder : PhasePoint d → ℝ) (V : Finset data.incidence.Edge)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) : ℝ :=
  if state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau then
    (∏ edge ∈ V, remainder
      ((state.1 edge).1 + (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.val : ℝ)) • (state.1 edge).2,
        (state.1 edge).2)) *
      ∏ edge ∈ data.incidence.bottomEndEdges \ V, f
        ((state.1 edge).1 + (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.val : ℝ)) • (state.1 edge).2,
          (state.1 edge).2)
  else 0

/-- Every original Q factor is expanded once, including the V=empty and
V=all cases; the whole original time indicator is retained. -/
theorem section14InputQ_eq_sum_subleadingInputQ {d : ℕ} (data : MoleculeData)
    (tau : PositiveLayerWidth) (f remainder : PhasePoint d → ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    data.section14InputQ tau (fun phase => f phase + remainder phase) state =
      ∑ V ∈ data.incidence.bottomEndEdges.powerset, data.section14SubleadingInputQ tau f remainder V state := by
  unfold section14InputQ section14SubleadingInputQ
  split_ifs with domain
  · let phase := fun edge : data.incidence.Edge =>
      ((state.1 edge).1 + (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.val : ℝ)) • (state.1 edge).2,
        (state.1 edge).2)
    have reindex := Finset.prod_subtype (p := data.incidence.IsBottomEnd) (F := inferInstance)
      data.incidence.bottomEndEdges (fun _ => Iff.rfl) (fun edge => f (phase edge) + remainder (phase edge))
    apply reindex.symm.trans
    simpa only [phase, add_comm] using Finset.prod_add
      (fun edge => remainder
        ((state.1 edge).1 + (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.val : ℝ)) • (state.1 edge).2,
          (state.1 edge).2))
      (fun edge => f
        ((state.1 edge).1 + (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.val : ℝ)) • (state.1 edge).2,
          (state.1 edge).2)) data.incidence.bottomEndEdges
  · simp only [Finset.sum_const_zero]

/-- The full original absolute Q is bounded by the finite sum of absolute
mixed inputs, before any analytic estimate or integration is applied. -/
theorem section14InputQ_abs_le_subleadingInputQ_sum {d : ℕ} (data : MoleculeData)
    (tau : PositiveLayerWidth) (f remainder : PhasePoint d → ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    |data.section14InputQ tau (fun phase => f phase + remainder phase) state| ≤
      ∑ V ∈ data.incidence.bottomEndEdges.powerset, |data.section14SubleadingInputQ tau f remainder V state| := by
  rw [section14InputQ_eq_sum_subleadingInputQ]
  exact Finset.abs_sum_le_sum_abs _ _

end
end Boltzmann.Molecule.MoleculeData
