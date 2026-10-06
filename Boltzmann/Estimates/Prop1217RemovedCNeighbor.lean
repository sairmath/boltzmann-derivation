module

public import Boltzmann.Molecule.Cutting.Prop1217
public import Boltzmann.Molecule.Cutting.Prop124
public import Boltzmann.Molecule.Cutting.Proposition104

/-!
# Removed C-neighbors at an original singleton piece

An original ov-adjacent atom already absent from the current state breaks
the corresponding port's segment. At a C-atom that port is an actual fixed
end. A Three singleton has exactly one such port, and a port sees at most
one C-atom. Hence at most one original removed C-neighbor can be charged
to that Three step; a Four singleton cannot have a removed neighbor.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

private theorem adjacent_port {M : RawIncidence} {n m : M.Atom}
    (adjacent : M.OvAdjacent n m) : ∃ p : M.Port, M.portAtom p = n ∧ M.SeesAtom p m := by
  rcases adjacent with ⟨upper, lower, up, low, chain⟩ | ⟨upper, lower, up, low, chain⟩
  · obtain ⟨p, owner, side, edge⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp up
    exact ⟨p, owner, Or.inl ⟨side, lower, low, by rwa [edge]⟩⟩
  · obtain ⟨p, owner, side, edge⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp low
    exact ⟨p, owner, Or.inr ⟨side, upper, up, by rwa [edge]⟩⟩

private theorem seen_c_unique {M : RawIncidence} (path : M.LinePathWellFormed)
    {p : M.Port} {a b : M.Atom} (kindA : M.atomKind a = .C) (kindB : M.atomKind b = .C)
    (first : M.SeesAtom p a) (second : M.SeesAtom p b) : a = b := by
  rcases first with ⟨bottom, lowA, atA, chainA⟩ | ⟨top, highA, atA, chainA⟩
  · rcases second with ⟨_, lowB, atB, chainB⟩ | ⟨top, _⟩
    · exact M.eq_of_segmentAboveAt_cAtom path kindA kindB
        ⟨lowA, atA, M.sameMaximalOvSegment_symm
          (Relation.ReflTransGen.mono (fun _ _ h => Or.inl h) _ _ chainA)⟩
        ⟨lowB, atB, M.sameMaximalOvSegment_symm
          (Relation.ReflTransGen.mono (fun _ _ h => Or.inl h) _ _ chainB)⟩
    · exact False.elim (Side.noConfusion (bottom.symm.trans top))
  · rcases second with ⟨bottom, _⟩ | ⟨_, highB, atB, chainB⟩
    · exact False.elim (Side.noConfusion (bottom.symm.trans top))
    · exact M.eq_of_segmentBelowAt_cAtom path kindA kindB
        ⟨highA, atA, Relation.ReflTransGen.mono (fun _ _ h => Or.inl h) _ _ chainA⟩
        ⟨highB, atB, Relation.ReflTransGen.mono (fun _ _ h => Or.inl h) _ _ chainB⟩

/-- A removed original ov-neighbor determines a fixed end of the current
C singleton, with the actual port still seeing that same original atom. -/
theorem q1217_removed_neighbor_fixed_end
    {M : RawIncidence} (S : Finset M.Atom) {n m : M.Atom}
    (kind : M.atomKind n = .C) (adjacent : M.OvAdjacent n m) (removed : m ∉ S) :
    ∃ p : M.Port, M.PieceFixedEndAt S {n} n p ∧ M.SeesAtom p m := by
  obtain ⟨p, owner, sees⟩ := adjacent_port adjacent
  have broken : ¬ M.SegmentIntact S (M.portEdge p) :=
    fun intact => removed (intact (M.mem_segmentAtoms_of_seesAtom sees))
  refine ⟨p, ⟨owner, ?_⟩, sees⟩
  rw [M.piecePortForm_of_broken broken]
  exact M.portForm_of_broken_cAtom broken (owner ▸ kind)

/-- A Three singleton has at most one removed original C-neighbor.
This derives the pair-charge uniqueness from actual port arity and
ov-segment endpoint uniqueness, without a bounded-fibre hypothesis. -/
theorem q1217_removed_c_neighbors_unique_at_three
    {M : RawIncidence} (path : M.LinePathWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (S : Finset M.Atom) {n a b : M.Atom}
    (kindN : M.atomKind n = .C) (kindA : M.atomKind a = .C) (kindB : M.atomKind b = .C)
    (degree : M.pieceDegree S {n} n = 3)
    (first : M.OvAdjacent n a) (second : M.OvAdjacent n b)
    (removedA : a ∉ S) (removedB : b ∉ S) : a = b := by
  obtain ⟨p, fixedP, seesA⟩ := q1217_removed_neighbor_fixed_end S kindN first removedA
  obtain ⟨q, fixedQ, seesB⟩ := q1217_removed_neighbor_fixed_end S kindN second removedB
  have sum := M.pieceDegree_add_card_fixedPiecePortsAt top bottom S {n} n
  have count : (M.fixedPiecePortsAt S {n} n).card = 1 := by omega
  obtain ⟨r, singleton⟩ := Finset.card_eq_one.mp count
  have pMember := (M.mem_fixedPiecePortsAt S {n} n p).mpr fixedP
  have qMember := (M.mem_fixedPiecePortsAt S {n} n q).mpr fixedQ
  rw [singleton, Finset.mem_singleton] at pMember qMember
  have same : p = q := pMember.trans qMember.symm
  rw [← same] at seesB
  exact seen_c_unique path kindA kindB seesA seesB

/-- An original C singleton with a removed neighbor cannot have degree
Four. If its actual singleton degree is Three or Four, it is Three. -/
theorem q1217_removed_neighbor_singleton_three
    {M : RawIncidence} (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (S : Finset M.Atom) {n m : M.Atom}
    (kind : M.atomKind n = .C) (adjacent : M.OvAdjacent n m) (removed : m ∉ S)
    (degree : M.pieceDegree S {n} n = 3 ∨ M.pieceDegree S {n} n = 4) :
    M.pieceDegree S {n} n = 3 := by
  obtain ⟨p, fixed, _⟩ := q1217_removed_neighbor_fixed_end S kind adjacent removed
  have positive : 0 < (M.fixedPiecePortsAt S {n} n).card :=
    Finset.card_pos.mpr ⟨p, (M.mem_fixedPiecePortsAt S {n} n p).mpr fixed⟩
  have sum := M.pieceDegree_add_card_fixedPiecePortsAt top bottom S {n} n
  omega

end Boltzmann.HardSphere
