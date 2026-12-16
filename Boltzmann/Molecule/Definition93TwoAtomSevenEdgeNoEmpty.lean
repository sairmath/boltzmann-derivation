module

public import Boltzmann.Molecule.LineCollisionGraph

/-!
# No omitted empty coordinates in the printed two-atom seven-edge case

Locked arXiv:2408.07818v3, Proposition 9.3,
printed page 78: two atoms and seven literal edges, with their unique bond.

The exact already proved edge/line and bond/line identities count empty
edges rather than discarding them. In the printed seven-edge case they
force their count to zero. This discharges the explicit no-empty carrier
premise used by the oriented native top-pair chart; it does not infer
seven edges from an atom-only component predicate, or prove a 33A
orientation or source identity. No fixed-end or all-C assumption is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TwoAtomSevenEdgeNoEmpty

open Classical

/-- The paper's literal seven-edge carrier excludes extra empty spectators
in a well-formed two-atom one-bond molecule, by exact incidence identities. -/
theorem no_empty_of_two_atoms_seven_edges
    (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (two : M.atomCount = 2) (seven : M.edgeCount = 7)
    (bond : M.Edge) (bondForm : M.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : M.Edge, M.edgeForm edge = .bond → edge = bond) :
    ∀ edge : M.Edge, M.edgeForm edge ≠ .emptyEnd := by
  have bond_set : M.bondEdges = {bond} := by
    ext edge
    simp only [M.mem_bondEdges, Finset.mem_singleton]
    exact ⟨uniqueBond edge, fun equal => equal.symm ▸ bondForm⟩
  have edge_count := M.card_edge_eq_two_mul_card_atom_add_card_line hpath htop hbottom
  have bond_count := M.card_bondEdges_add_card_line hpath htop hbottom
  simp only [Identity.card, two, seven] at edge_count bond_count
  rw [bond_set, Finset.card_singleton] at bond_count
  have empty_count : M.emptyEndEdges.card = 0 := by omega
  have empty_set : M.emptyEndEdges = ∅ := Finset.card_eq_zero.mp empty_count
  intro edge empty
  have member : edge ∈ M.emptyEndEdges := (M.mem_emptyEndEdges edge).mpr empty
  rw [empty_set] at member
  exact Finset.notMem_empty edge member

end Boltzmann.Molecule.TwoAtomSevenEdgeNoEmpty
