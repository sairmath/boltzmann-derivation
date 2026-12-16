module

public import Boltzmann.Molecule.Cutting.Section15StrongPairProfiles
public import Boltzmann.Molecule.Cutting.Prop122
public import Boltzmann.Molecule.Cutting.ToyRefinementPiece

/-!
# The exact two fixed ports of a current thirty-three pair

Source: Definition 12.4 and the nonprimitive-pair paragraph of Proposition
15.1. Each degree-three atom has exactly one fixed port. The two current
fixed ends therefore select exactly two original edge identities. From
original fullness those ports were free in the first free cut of the pair.
This is the structural bridge needed to compare the later pair with the
original strong-degeneracy tests, not an assumed output-goodness criterion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

theorem section15_degree_three_unique_fixed_port
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {S A : Finset M.Atom} {a : M.Atom} (degree : M.pieceDegree S A a = 3) :
    ∃ p : M.Port, M.fixedPiecePortsAt S A a = {p} := by
  apply Finset.card_eq_one.mp
  have count := M.pieceDegree_add_card_fixedPiecePortsAt top bottom S A a
  omega

/-- At retained C-ports the piece form depends on the actual original
edge identity, including whether its original segment has been broken. -/
theorem section15_piece_form_same_original_edge
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    {S A : Finset M.Atom} {p q : M.Port}
    (insideP : M.portAtom p ∈ A) (insideQ : M.portAtom q ∈ A)
    (same : M.portEdge p = M.portEdge q) :
    M.piecePortForm S A p = M.piecePortForm S A q := by
  rw [M.toyRefinement_original_piece_form path allC insideP,
    M.toyRefinement_original_piece_form path allC insideQ, same]

theorem section15_pair_fixed_original_edges
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {S : Finset M.Atom} {a b : M.Atom}
    (shape : M.PieceIsThirtyThree S {a, b}) :
    ∃ p q : M.Port,
      p ∈ M.fixedPiecePortsAt S {a, b} a ∧ q ∈ M.fixedPiecePortsAt S {a, b} b ∧
      ∀ r : M.Port, M.portAtom r ∈ ({a, b} : Finset M.Atom) →
        (M.piecePortForm S {a, b} r = .nonemptyEnd .fixed ↔
          M.portEdge r = M.portEdge p ∨ M.portEdge r = M.portEdge q) := by
  obtain ⟨p, first⟩ := M.section15_degree_three_unique_fixed_port top bottom
    (M.pieceDegree_eq_three_of_pieceIsThirtyThree shape a (by simp))
  obtain ⟨q, second⟩ := M.section15_degree_three_unique_fixed_port top bottom
    (M.pieceDegree_eq_three_of_pieceIsThirtyThree shape b (by simp))
  have hp : p ∈ M.fixedPiecePortsAt S {a, b} a := first.symm ▸ Finset.mem_singleton_self p
  have hq : q ∈ M.fixedPiecePortsAt S {a, b} b := second.symm ▸ Finset.mem_singleton_self q
  obtain ⟨atA, pFixed⟩ := (M.mem_fixedPiecePortsAt _ _ _ _).mp hp
  obtain ⟨atB, qFixed⟩ := (M.mem_fixedPiecePortsAt _ _ _ _).mp hq
  refine ⟨p, q, hp, hq, ?_⟩
  intro r inside
  constructor
  · intro fixed
    rcases Finset.mem_insert.mp inside with atom | atom
    · have member := (M.mem_fixedPiecePortsAt S {a, b} a r).mpr ⟨atom, fixed⟩
      rw [first] at member
      exact Or.inl (congrArg M.portEdge (Finset.mem_singleton.mp member))
    · have member := (M.mem_fixedPiecePortsAt S {a, b} b r).mpr
        ⟨Finset.mem_singleton.mp atom, fixed⟩
      rw [second] at member
      exact Or.inr (congrArg M.portEdge (Finset.mem_singleton.mp member))
  · intro same
    rcases same with same | same
    · exact (M.section15_piece_form_same_original_edge path allC inside
        (by simp [atA]) same).trans pFixed
    · exact (M.section15_piece_form_same_original_edge path allC inside
        (by simp [atB]) same).trans qFixed

/-- A current fixed port came from a free end in the literal FIRST free
pair output. Original fullness, not arbitrary retagging, supplies this. -/
theorem section15_current_fixed_initial_free
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule) (full : M.IsFull)
    {S A : Finset M.Atom} (inside : A ⊆ S) {p : M.Port}
    (retained : M.portAtom p ∈ A)
    (fixed : M.piecePortForm S A p = .nonemptyEnd .fixed) :
    M.piecePortForm Finset.univ A p = .nonemptyEnd .free := by
  have broken : ¬ M.SegmentIntact S (M.portEdge p) := by
    intro intact
    rw [M.toyRefinement_original_piece_form path allC retained, ite_eq_left intact] at fixed
    by_cases inner : M.SegmentIntact A (M.portEdge p)
    · rw [ite_eq_left inner] at fixed
      exact (M.isFull_iff_no_fixedEnd.mp full _ ) fixed
    · rw [ite_eq_right inner] at fixed
      cases fixed
  have inner : ¬ M.SegmentIntact A (M.portEdge p) := fun intact => broken (intact.mono inside)
  rw [M.toyRefinement_original_piece_form path allC retained,
    ite_eq_left (M.segmentIntact_univ _), ite_eq_right inner]

end
end Boltzmann.Molecule.RawIncidence
