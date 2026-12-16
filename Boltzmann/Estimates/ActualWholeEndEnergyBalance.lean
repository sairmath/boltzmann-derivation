module

public import Boltzmann.Estimates.ActualReverseBranchEnergy

/-!
# Exact energy balance on all original ends

Locked arXiv:2408.07818v3, printed90--94, the repeated use of local
energy conservation in Proposition9.8. The existing literal equivalence
edges = bottom ends + top slots accounts for EVERY edge once. Applying
that equivalence in both orientations and summing the actual local
energy equalities cancels the common total edge energy. Thus all original
top and bottom end energies agree, including every isolated empty end.
No parent acyclicity, tree, no-empty, momentum or source premise is used.
This turns a top-end Gaussian bound into the original bottom-end one
without assigning top velocities from bottom data pointwise.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualWholeEndEnergyBalance

open Classical
open scoped BigOperators

noncomputable section

private theorem sum_edges_eq_bottom_add_top_slots
    (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (energy : M.Edge → ℝ) :
    (∑ edge : M.Edge, energy edge) = (∑ edge ∈ M.bottomEndEdges, energy edge) +
      ∑ atom : M.Atom, (energy ((presentations atom).topEdgeAtSlot 0) +
        energy ((presentations atom).topEdgeAtSlot 1)) := by
  letI : Fintype M.BottomEnd := Finset.fintypeCoeSort M.bottomEndEdges
  have reindex := (RawIncidence.definition73EdgeEquivBottomEndSumTopSlots
    hpath presentations).sum_comp energy
  have bottomSum : (∑ edge : M.BottomEnd, energy edge.1) =
      ∑ edge ∈ M.bottomEndEdges, energy edge := by
    change (∑ edge : ↥M.bottomEndEdges, energy edge.1) = _
    exact Finset.sum_coe_sort _ _
  simpa only [Fintype.sum_sum_type, Fintype.sum_prod_type,
    RawIncidence.definition73EdgeEquivBottomEndSumTopSlots_apply_inl,
    RawIncidence.definition73EdgeEquivBottomEndSumTopSlots_apply_inr,
    Fin.sum_univ_two, bottomSum] using reindex.symm

/-- Literal local energy conservation implies equality of the energies
on ALL original top and bottom ends, with empty ends retained on both sides. -/
theorem sum_topEnd_energy_eq_sum_bottomEnd_energy
    {d : ℕ} (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (velocity : M.Edge → Velocity d)
    (localEnergy : ∀ atom : M.Atom,
      ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
        ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2) :
    (∑ edge ∈ M.topEndEdges, ‖velocity edge‖ ^ 2) =
      ∑ edge ∈ M.bottomEndEdges, ‖velocity edge‖ ^ 2 := by
  let reversed : M.toyReverse.Definition73AtomBranchPresentationFamily :=
    fun atom => ActualReverseBranchEnergy.reversePresentation (presentations atom)
  have forward := sum_edges_eq_bottom_add_top_slots M hpath presentations
    (fun edge => ‖velocity edge‖ ^ 2)
  have backward := sum_edges_eq_bottom_add_top_slots M.toyReverse
    (M.toyReverse_linePath hpath) reversed (fun edge => ‖velocity edge‖ ^ 2)
  change (∑ edge : M.Edge, ‖velocity edge‖ ^ 2) =
    (∑ edge ∈ M.toyReverse.bottomEndEdges, ‖velocity edge‖ ^ 2) +
      ∑ atom : M.Atom, (‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
        ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2) at backward
  rw [RawIncidence.toyReverse_bottomEndEdges] at backward
  have conserved : (∑ atom : M.Atom,
      (‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
        ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2)) =
      ∑ atom : M.Atom,
      (‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
        ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2) :=
    Finset.sum_congr rfl (fun atom _ => localEnergy atom)
  rw [conserved] at backward
  exact add_right_cancel (backward.symm.trans forward)

end

end Boltzmann.Molecule.ActualWholeEndEnergyBalance
