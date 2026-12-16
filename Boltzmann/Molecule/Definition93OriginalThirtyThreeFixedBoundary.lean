module

public import Boltzmann.Molecule.Cutting.Elementary

/-!
# The literal original fixed boundary of a whole {33} molecule



Locked arXiv:2408.07818v3, Definition 8.11(4), printed71, and
Proposition9.3(1), printed78--79. A whole two-atom {33} molecule has one
original fixed port at each atom. Exact nonempty-end arity turns these
ports into two distinct raw fixed edges and proves that they exhaust the
complete original fixed carrier. No fixed-shape premise is supplied.

The proof does not remove isolated empty edges, assume seven edges or a
unique bond, or assert a branch orientation, source law or analytic bound.
In particular it is valid before the remaining {33A} orientation analysis.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalThirtyThreeFixedBoundary

open Classical

private theorem whole_fixed_iff (M : RawIncidence) (atom : M.Atom) (port : M.Port) :
    port ∈ M.fixedPiecePortsAt Finset.univ Finset.univ atom ↔
      M.portAtom port = atom ∧ M.edgeForm (M.portEdge port) = .nonemptyEnd .fixed := by
  rw [M.mem_fixedPiecePortsAt,
    M.piecePortForm_of_inside (M.segmentIntact_univ _) (M.segmentIntact_univ _)]

private theorem unique_fixed_port (M : RawIncidence)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (atom : M.Atom) (degree : M.pieceDegree Finset.univ Finset.univ atom = 3) :
    ∃ port : M.Port, M.portAtom port = atom ∧
      M.edgeForm (M.portEdge port) = .nonemptyEnd .fixed ∧
      ∀ other : M.Port, M.portAtom other = atom →
        M.edgeForm (M.portEdge other) = .nonemptyEnd .fixed → other = port := by
  have balance := M.pieceDegree_add_card_fixedPiecePortsAt top bottom
    Finset.univ Finset.univ atom
  have one : (M.fixedPiecePortsAt Finset.univ Finset.univ atom).card = 1 := by omega
  obtain ⟨port, singleton⟩ := Finset.card_eq_one.mp one
  have member : port ∈ M.fixedPiecePortsAt Finset.univ Finset.univ atom := by
    rw [singleton]
    exact Finset.mem_singleton_self port
  obtain ⟨atAtom, fixed⟩ := (whole_fixed_iff M atom port).mp member
  refine ⟨port, atAtom, fixed, ?_⟩
  intro other otherAtom otherFixed
  have otherMember := (whole_fixed_iff M atom other).mpr ⟨otherAtom, otherFixed⟩
  rw [singleton] at otherMember
  exact Finset.mem_singleton.mp otherMember

/-- The actual whole {33} predicate supplies two distinct original fixed
edge labels and exact full fixed-carrier coverage, with no prescribed
orientation or exclusion of empty spectators. -/
theorem exists_original_fixed_pair_and_exact_carrier
    (M : RawIncidence) (arity : M.NonemptyEndsHaveOnePort)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (shape : M.PieceIsThirtyThree Finset.univ Finset.univ) :
    ∃ first second : M.Atom, first ≠ second ∧
      (∀ atom : M.Atom, atom = first ∨ atom = second) ∧
      ∃ firstPort secondPort : M.Port,
        M.portAtom firstPort = first ∧ M.portAtom secondPort = second ∧
        M.edgeForm (M.portEdge firstPort) = .nonemptyEnd .fixed ∧
        M.edgeForm (M.portEdge secondPort) = .nonemptyEnd .fixed ∧
        M.portEdge firstPort ≠ M.portEdge secondPort ∧
        (∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
          edge = M.portEdge firstPort ∨ edge = M.portEdge secondPort) := by
  obtain ⟨first, second, different, allAtoms, _, firstDegree, secondDegree⟩ := shape
  have exhaustive : ∀ atom : M.Atom, atom = first ∨ atom = second := by
    intro atom
    have member : atom ∈ ({first, second} : Finset M.Atom) := by
      rw [← allAtoms]
      exact Finset.mem_univ atom
    simpa only [Finset.mem_insert, Finset.mem_singleton] using member
  obtain ⟨firstPort, firstAtom, firstFixed, firstUnique⟩ :=
    unique_fixed_port M top bottom first firstDegree
  obtain ⟨secondPort, secondAtom, secondFixed, secondUnique⟩ :=
    unique_fixed_port M top bottom second secondDegree
  have edgeDifferent : M.portEdge firstPort ≠ M.portEdge secondPort := by
    intro equal
    have one := arity (M.portEdge firstPort) .fixed firstFixed
    have pMem : firstPort ∈ M.portsOfEdge (M.portEdge firstPort) := by simp
    have qMem : secondPort ∈ M.portsOfEdge (M.portEdge firstPort) := by simp [equal]
    have same := Finset.card_le_one.mp (le_of_eq one) firstPort pMem secondPort qMem
    exact different (firstAtom.symm.trans ((congrArg M.portAtom same).trans secondAtom))
  refine ⟨first, second, different, exhaustive, firstPort, secondPort,
    firstAtom, secondAtom, firstFixed, secondFixed, edgeDifferent, ?_⟩
  intro edge
  rw [M.mem_fixedEndEdges]
  constructor
  · intro fixed
    have one := arity edge .fixed fixed
    obtain ⟨port, member⟩ := Finset.card_pos.mp (by omega : 0 < (M.portsOfEdge edge).card)
    have edgeEq := (M.mem_portsOfEdge edge port).mp member
    have portFixed : M.edgeForm (M.portEdge port) = .nonemptyEnd .fixed := by
      rw [edgeEq]
      exact fixed
    rcases exhaustive (M.portAtom port) with atFirst | atSecond
    · exact Or.inl (edgeEq.symm.trans (congrArg M.portEdge (firstUnique port atFirst portFixed)))
    · exact Or.inr (edgeEq.symm.trans (congrArg M.portEdge (secondUnique port atSecond portFixed)))
  · rintro (equal | equal)
    · exact equal.symm ▸ firstFixed
    · exact equal.symm ▸ secondFixed

end Boltzmann.Molecule.OriginalThirtyThreeFixedBoundary
