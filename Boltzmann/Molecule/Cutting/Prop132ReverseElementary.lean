module

public import Boltzmann.Molecule.Cutting.Prop132ReversePiecePorts

/-!
# Elementary classification under general C/O direction reversal

The actual port correspondence preserves degrees and fixed-port serial
relations. C fixed-end sides exchange; their same-side condition is
symmetric. Live piece bonds retain their original ports and endpoints.
Thus original elementary shapes, including 33A and 33B, are transported
on the same atom sets, without an all-C premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

private theorem two_forward
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    {S A : Finset M.Atom} {n : M.Atom} (shape : M.PieceIsTwoAt S A n) :
    M.toyReverse.PieceIsTwoAt S A n := by
  classical
  obtain ⟨sigma, involutive, owner, forms, cFixed, serial, _bondFixed⟩ :=
    p132_reverse_piece_port_form_equiv path acyclic S A
  have originalFixed (p : M.Port) (member : p ∈ M.toyReverse.fixedPiecePortsAt S A n) :
      sigma p ∈ M.fixedPiecePortsAt S A n := by
    obtain ⟨atom, fixed⟩ := M.toyReverse.mem_fixedPiecePortsAt S A n p |>.mp member
    have form := forms (sigma p)
    rw [involutive] at form
    exact (M.mem_fixedPiecePortsAt S A n _).mpr ⟨(owner p).trans atom, form.symm.trans fixed⟩
  refine ⟨(p132_reverse_pieceDegree path acyclic S A n).trans shape.1, ?_, ?_⟩
  · intro kind
    have sameFixed (p : M.Port) (member : p ∈ M.toyReverse.fixedPiecePortsAt S A n) :
        p ∈ M.fixedPiecePortsAt S A n := by
      have atom := (M.toyReverse.mem_fixedPiecePortsAt S A n p).mp member |>.1
      have kindP : M.atomKind (M.portAtom p) = .C := atom ▸ kind
      simpa only [cFixed p kindP] using originalFixed p member
    rcases shape.2.1 kind with allTop | allBottom
    · exact Or.inr (fun p member => (Molecule.Side.toyReverse_eq_bottom _).mpr (allTop p (sameFixed p member)))
    · exact Or.inl (fun p member => (Molecule.Side.toyReverse_eq_top _).mpr (allBottom p (sameFixed p member)))
  · intro kind p pFixed q qFixed different pair
    have oldPair : M.SerialPortsAt p q := (p132_reverse_serialPortsAt (M := M) p q).mp pair
    exact shape.2.2 kind (sigma p) (originalFixed p pFixed) (sigma q) (originalFixed q qFixed)
      (fun equal => different (sigma.injective equal)) ((serial p q).mpr oldPair)

/-- The original two-piece test, including its O nonserial clause, is
invariant under general C/O direction reversal. -/
theorem p132_reverse_pieceIsTwoAt
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (S A : Finset M.Atom) (n : M.Atom) :
    M.toyReverse.PieceIsTwoAt S A n ↔ M.PieceIsTwoAt S A n := by
  constructor
  · intro shape
    have back := two_forward (M.toyReverse_linePath path) (M.toyReverse_parentAcyclic acyclic) shape
    have sides : (fun p : M.Port => (M.portSide p).toyReverse.toyReverse) = M.portSide := by
      funext p
      exact Molecule.Side.toyReverse_twice _
    change ({ M with portSide := fun p => (M.portSide p).toyReverse.toyReverse }).PieceIsTwoAt S A n at back
    rw [sides] at back
    exact back
  · exact two_forward path acyclic

private theorem bond_forward
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    {S A : Finset M.Atom} {m n : M.Atom} (bond : M.PieceBondBetween S A m n) :
    M.toyReverse.PieceBondBetween S A m n := by
  obtain ⟨sigma, _involutive, _owner, forms, _cFixed, _serial, bondFixed⟩ :=
    p132_reverse_piece_port_form_equiv path acyclic S A
  obtain ⟨p, q, pAtom, qAtom, pBond, qBond, pSees, qSees⟩ := bond
  have pForm := forms p
  have qForm := forms q
  rw [bondFixed p pBond] at pForm
  rw [bondFixed q qBond] at qForm
  exact ⟨p, q, pAtom, qAtom, pForm.trans pBond, qForm.trans qBond,
    (M.toyReverse_seesAtom p n).mpr pSees, (M.toyReverse_seesAtom q m).mpr qSees⟩

/-- Actual piece bonds preserve their original atoms and port identities
under direction reversal in general C/O geometry. -/
theorem p132_reverse_pieceBondBetween
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (S A : Finset M.Atom) (m n : M.Atom) :
    M.toyReverse.PieceBondBetween S A m n ↔ M.PieceBondBetween S A m n := by
  constructor
  · intro bond
    have back := bond_forward (M.toyReverse_linePath path) (M.toyReverse_parentAcyclic acyclic) bond
    have sides : (fun p : M.Port => (M.portSide p).toyReverse.toyReverse) = M.portSide := by
      funext p
      exact Molecule.Side.toyReverse_twice _
    change ({ M with portSide := fun p => (M.portSide p).toyReverse.toyReverse }).PieceBondBetween S A m n at back
    rw [sides] at back
    exact back
  · exact bond_forward path acyclic

/-- All original elementary shape predicates are preserved pointwise on
the same recorded whole state and cut atom set by general C/O reversal. -/
theorem p132_reverse_elementary_shapes
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (S A : Finset M.Atom) :
    (M.toyReverse.PieceIsTwo S A ↔ M.PieceIsTwo S A) ∧
    (M.toyReverse.PieceIsThree S A ↔ M.PieceIsThree S A) ∧
    (M.toyReverse.PieceIsFour S A ↔ M.PieceIsFour S A) ∧
    (M.toyReverse.PieceIsThirtyThree S A ↔ M.PieceIsThirtyThree S A) ∧
    (M.toyReverse.PieceIsThirtyThreeA S A ↔ M.PieceIsThirtyThreeA S A) ∧
    (M.toyReverse.PieceIsThirtyThreeB S A ↔ M.PieceIsThirtyThreeB S A) ∧
    (M.toyReverse.PieceIsFortyFour S A ↔ M.PieceIsFortyFour S A) ∧
    (M.toyReverse.PieceIsElementary S A ↔ M.PieceIsElementary S A) := by
  simp only [PieceIsTwo, PieceIsThree, PieceIsFour, PieceIsThirtyThree,
    PieceIsThirtyThreeA, PieceIsThirtyThreeB, PieceIsFortyFour, PieceIsElementary,
    p132_reverse_pieceIsTwoAt path acyclic, p132_reverse_pieceDegree path acyclic,
    p132_reverse_pieceBondBetween path acyclic, iff_self, and_self]

end Boltzmann.Molecule.RawIncidence
