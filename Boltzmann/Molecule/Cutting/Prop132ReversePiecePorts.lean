module

public import Boltzmann.Molecule.Cutting.Prop132DirectionReverse

/-!
# Actual state and piece degrees under general C/O reversal

The proved broken-O port involution also transports every free-cut piece.
It fixes all live bonds and every C port, and preserves serial pairs.
Degrees therefore agree on the original atoms without replacing O-atoms.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Serial pairing is unchanged by reversing both port sides. -/
theorem p132_reverse_serialPortsAt (p q : M.Port) :
    M.toyReverse.SerialPortsAt p q ↔ M.SerialPortsAt p q := by
  unfold SerialPortsAt
  change (_ ∧ (M.portSide p).toyReverse ≠ (M.portSide q).toyReverse ∧ _) ↔ _
  cases hp : M.portSide p <;> cases hq : M.portSide q <;> simp [Molecule.Side.toyReverse]

/-- Whole-state degrees agree in general C/O geometry through the
actual port bijection, even though broken O port forms exchange sides. -/
theorem p132_reverse_degreeIn
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (S : Finset M.Atom) (a : M.Atom) :
    M.toyReverse.degreeIn S a = M.degreeIn S a := by
  classical
  obtain ⟨sigma, _involutive, owner, forms, _cFixed, _intactFixed, _serial⟩ :=
    p132_reverse_port_form_equiv path acyclic S
  have count : (M.nonFixedPortsIn S a).card = (M.toyReverse.nonFixedPortsIn S a).card := by
    apply Finset.card_equiv sigma
    intro p
    rw [M.mem_nonFixedPortsIn, M.toyReverse.mem_nonFixedPortsIn]
    change (M.portAtom p = a ∧ _) ↔ (M.portAtom (sigma p) = a ∧ _)
    rw [owner, forms]
  exact count.symm

/-- The same port involution transports free-cut piece forms, fixes their
actual bond ports and C ports, and preserves serial pairs. -/
theorem p132_reverse_piece_port_form_equiv
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (S A : Finset M.Atom) :
    ∃ sigma : M.Port ≃ M.Port,
      (∀ p, sigma (sigma p) = p) ∧
      (∀ p, M.portAtom (sigma p) = M.portAtom p) ∧
      (∀ p, M.toyReverse.piecePortForm S A (sigma p) = M.piecePortForm S A p) ∧
      (∀ p, M.atomKind (M.portAtom p) = .C → sigma p = p) ∧
      (∀ p q, M.SerialPortsAt (sigma p) (sigma q) ↔ M.SerialPortsAt p q) ∧
      (∀ p, M.piecePortForm S A p = .bond → sigma p = p) := by
  classical
  obtain ⟨sigma, involutive, owner, forms, cFixed, intactFixed, serial⟩ :=
    p132_reverse_port_form_equiv path acyclic S
  have pieceForms (p : M.Port) : M.toyReverse.piecePortForm S A (sigma p) = M.piecePortForm S A p := by
    by_cases intact : M.SegmentIntact S (M.portEdge p)
    · rw [intactFixed p intact]
      simp only [piecePortForm, M.toyReverse_segmentIntact, M.toyReverse_seesAtom,
        not_true_eq_false, intact, ite_false]
      split_ifs <;> rfl
    · have broken : ¬ M.SegmentIntact S (M.portEdge (sigma p)) := by
        intro other
        have same : sigma p = p := (intactFixed (sigma p) other).symm.trans (involutive p)
        exact intact (same ▸ other)
      rw [M.toyReverse.piecePortForm_of_broken
        (fun h => broken ((M.toyReverse_segmentIntact S _).mp h)),
        M.piecePortForm_of_broken intact, forms]
  refine ⟨sigma, involutive, owner, pieceForms, cFixed, serial, ?_⟩
  intro p bond
  apply intactFixed
  by_contra broken
  rw [M.piecePortForm_of_broken broken] at bond
  simp only [portForm, ite_eq_right broken] at bond
  split_ifs at bond

/-- Degrees of every free-cut piece agree at each original atom under
literal direction reversal in general C/O geometry. -/
theorem p132_reverse_pieceDegree
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (S A : Finset M.Atom) (a : M.Atom) :
    M.toyReverse.pieceDegree S A a = M.pieceDegree S A a := by
  classical
  obtain ⟨sigma, _involutive, owner, forms, _cFixed, _serial, _bondFixed⟩ :=
    p132_reverse_piece_port_form_equiv path acyclic S A
  have count : (M.nonFixedPiecePortsIn S A a).card = (M.toyReverse.nonFixedPiecePortsIn S A a).card := by
    apply Finset.card_equiv sigma
    intro p
    rw [M.mem_nonFixedPiecePortsIn, M.toyReverse.mem_nonFixedPiecePortsIn]
    change (M.portAtom p = a ∧ _) ↔ (M.portAtom (sigma p) = a ∧ _)
    rw [owner, forms]
  exact count.symm

end Boltzmann.Molecule.RawIncidence
