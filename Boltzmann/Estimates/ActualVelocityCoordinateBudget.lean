module

public import Boltzmann.Molecule.ActualTerminalAtomBudget
public import Boltzmann.Molecule.ActualElementaryEdgeCap
public import Boltzmann.Molecule.ActualTerminalEmptyBudget

/-!
# Actual velocity-coordinate budget for Proposition 9.9


The printed velocity input set consists of original ends and edges of
unselected terminal components. We bound the sum of these literal carrier
cardinalities; a union or identified-coordinate carrier can only be smaller.
We do not silently identify two different labelled carriers as disjoint.

Actual complete terminal components retain isolated empty edges. Their
number is bounded by the actual unselected count K, because selected
whole-{3} components contain an atom. Original incidence identities then
give at most 4N+K original ends, and elementary unselected outputs contribute
at most 8K edges. The selected output count is at most N. Consequently the
scalar-coordinate count is at most 5dN+9dK. Its fixed exponential loss has
the original C^N times logarithmic-K form for sufficiently large log base.

This proves the actual count/constant prerequisite. It does not construct
the exploration map, prove its contraction, or supply an analytic source
law. No empty component is discarded to simplify the N bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualVelocityCoordinateBudget

open Classical ActualProfileCutTree ActualCutTreeFinalComponentOrder
open scoped BigOperators

noncomputable section

/-- Original ends are charged to original atoms and to the exact
unselected complete-component count, including all isolated empty ends. -/
theorem original_endEdges_card_le_four_atoms_add_complement
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (selected : Finset (TerminalComponent tree))
    (positive : ∀ terminal ∈ selected,
      0 < (terminalData tree terminal).incidence.atomCount) :
    data.incidence.endEdges.card ≤
      4 * data.incidence.atomCount + (Finset.univ \ selected).card := by
  have empty := ActualTerminalEmptyBudget.original_emptyEndEdges_card_le_unselected_terminals
    tree selected positive
  have ends := data.incidence.card_endEdges_add_card_emptyEndEdges
    wellFormed.linePathWellFormed
  have bonds := data.incidence.card_bondEdges_add_card_line
    wellFormed.linePathWellFormed wellFormed.atomsHaveTwoTopPorts
    wellFormed.atomsHaveTwoBottomPorts
  simp only [Identity.card] at ends bonds
  omega

/-- Bound the literal scalar input/output carrier sum. This is also an
upper bound when the final G carrier identifies shared original labels. -/
theorem scalar_coordinate_count_le
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (selected : Finset (TerminalComponent tree))
    (positive : ∀ terminal ∈ selected,
      0 < (terminalData tree terminal).incidence.atomCount)
    (shapes : ∀ terminal : TerminalComponent tree, terminal ∉ selected →
      (terminalData tree terminal).incidence.PieceIsElementary Finset.univ Finset.univ ∨
        (terminalData tree terminal).incidence.atomCount = 0) (d : ℕ) :
    d * (selected.card + data.incidence.endEdges.card +
      ∑ terminal ∈ Finset.univ \ selected,
        (terminalData tree terminal).incidence.edgeCount) ≤
      5 * d * data.incidence.atomCount + 9 * d * (Finset.univ \ selected).card := by
  have chosen := ActualTerminalAtomBudget.selected_card_le_atomCount tree selected positive
  have original := original_endEdges_card_le_four_atoms_add_complement tree selected positive
  have other := ActualElementaryEdgeCap.sum_unselected_terminal_edgeCount_le_eight_mul
    tree selected shapes
  have count : selected.card + data.incidence.endEdges.card +
      (∑ terminal ∈ Finset.univ \ selected,
        (terminalData tree terminal).incidence.edgeCount) ≤
      5 * data.incidence.atomCount + 9 * (Finset.univ \ selected).card := by omega
  calc
    _ ≤ d * (5 * data.incidence.atomCount + 9 * (Finset.univ \ selected).card) :=
      Nat.mul_le_mul_left d count
    _ = _ := by ring

/-- The actual dimensional exponential is absorbed without deleting the
K empty-component contribution. C and the log threshold are fixed before
the molecule, and the exponent K is the actual complement cardinality. -/
theorem coordinate_exponential_le_original_loss
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (selected : Finset (TerminalComponent tree))
    (positive : ∀ terminal ∈ selected,
      0 < (terminalData tree terminal).incidence.atomCount)
    (shapes : ∀ terminal : TerminalComponent tree, terminal ∉ selected →
      (terminalData tree terminal).incidence.PieceIsElementary Finset.univ Finset.univ ∨
        (terminalData tree terminal).incidence.atomCount = 0)
    (d : ℕ) (C L : ℝ) (one : 1 ≤ C) (threshold : C ^ (9 * d) ≤ L) :
    C ^ (d * (selected.card + data.incidence.endEdges.card +
      ∑ terminal ∈ Finset.univ \ selected,
        (terminalData tree terminal).incidence.edgeCount)) ≤
      (C ^ (5 * d)) ^ data.incidence.atomCount * L ^ (Finset.univ \ selected).card := by
  have dimension := scalar_coordinate_count_le tree selected positive shapes d
  calc
    _ ≤ C ^ (5 * d * data.incidence.atomCount + 9 * d * (Finset.univ \ selected).card) :=
      pow_le_pow_right₀ one dimension
    _ = (C ^ (5 * d)) ^ data.incidence.atomCount *
        (C ^ (9 * d)) ^ (Finset.univ \ selected).card := by
      simp only [pow_add, pow_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans one) _) threshold _)
      (pow_nonneg (pow_nonneg (zero_le_one.trans one) _) _)

end

end Boltzmann.Molecule.ActualVelocityCoordinateBudget
