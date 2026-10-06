module

public import Boltzmann.Molecule.Definition93OriginalThirtyThreeAUniqueBond
public import Boltzmann.Molecule.Definition93OrientedTwoAtomSchedule
public import Boltzmann.Molecule.Definition93TwoAtomSevenEdgeNoEmpty

/-!
# The complete edge count of an actual whole {33A} molecule



Locked arXiv:2408.07818v3, Definition8.11, printed71, and Proposition9.3,
printed78--79. The original whole {33A} predicate and native regular/path
data derive exactly one original bond. The existing exact line/edge
identities then give edgeCount = 7 + emptyEndEdges.card. Thus the paper's
literal seven-edge condition excludes empty spectators by counting them,
not by erasing their coordinates or assuming a connected edge carrier.

No unique-bond, two-atom count or no-empty hypothesis is supplied. The
whole predicate provides the actual exhaustive two-atom carrier. No
source measure, operator identity or analytic bound is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalThirtyThreeAEdgeCount

open Classical

/-- The original edge carrier consists of seven nonempty edges plus every
isolated empty edge, with the unique bond derived from the actual {33A} cut. -/
theorem edgeCount_eq_seven_add_emptyEndEdges_card
    (M : RawIncidence) (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts)
    (shape : M.PieceIsThirtyThreeA Finset.univ Finset.univ) :
    M.edgeCount = 7 + M.emptyEndEdges.card := by
  obtain ⟨first, second, different, allAtoms, _, _, _⟩ := shape.1
  have exhaustive : ∀ atom : M.Atom, atom = first ∨ atom = second := by
    intro atom
    have member : atom ∈ ({first, second} : Finset M.Atom) := by
      rw [← allAtoms]
      exact Finset.mem_univ atom
    simpa only [Finset.mem_insert, Finset.mem_singleton] using member
  have two := OrientedTwoAtomSchedule.atomCount_eq_two first second different exhaustive
  obtain ⟨bond, bondForm, uniqueBond⟩ :=
    OriginalThirtyThreeAUniqueBond.existsUnique_original_bond M hpath hacyclic regular shape
  have bondSet : M.bondEdges = {bond} := by
    ext edge
    simp only [M.mem_bondEdges, Finset.mem_singleton]
    exact ⟨uniqueBond edge, fun equal => equal.symm ▸ bondForm⟩
  have edgeCount := M.card_edge_eq_two_mul_card_atom_add_card_line hpath top bottom
  have bondCount := M.card_bondEdges_add_card_line hpath top bottom
  simp only [Identity.card, two] at edgeCount bondCount
  rw [bondSet, Finset.card_singleton] at bondCount
  omega

/-- For an actual whole regular {33A} molecule, the literal seven-edge
condition is exactly the absence of extra empty edges. -/
theorem edgeCount_eq_seven_iff_no_empty
    (M : RawIncidence) (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts)
    (shape : M.PieceIsThirtyThreeA Finset.univ Finset.univ) :
    M.edgeCount = 7 ↔ ∀ edge : M.Edge, M.edgeForm edge ≠ .emptyEnd := by
  have count := edgeCount_eq_seven_add_emptyEndEdges_card M hpath hacyclic regular top bottom shape
  constructor
  · intro seven edge empty
    have zero : M.emptyEndEdges.card = 0 := by omega
    have none := Finset.card_eq_zero.mp zero
    have member := (M.mem_emptyEndEdges edge).mpr empty
    rw [none] at member
    exact Finset.notMem_empty edge member
  · intro noEmpty
    have none : M.emptyEndEdges = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro edge member
      exact noEmpty edge ((M.mem_emptyEndEdges edge).mp member)
    simpa only [none, Finset.card_empty, Nat.add_zero] using count

end Boltzmann.Molecule.OriginalThirtyThreeAEdgeCount
