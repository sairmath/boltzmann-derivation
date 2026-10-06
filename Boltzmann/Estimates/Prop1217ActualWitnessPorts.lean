module

public import Boltzmann.Estimates.Prop1217ActualEarlierLivePort
public import Boltzmann.Estimates.Prop1217ActualGoodWitness

/-!
# Actual ports in the original good witnesses

The finite witnesses' piece ports are exactly the ports of the recorded
Definition 9.4 component.  In particular an end cannot become an empty end
at an atom, and different edge identities give different actual ports.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

private theorem piece_port_nonempty {M : RawIncidence} (path : M.LinePathWellFormed)
    (S A : Finset M.Atom) (p : M.Port) : M.piecePortForm S A p ≠ .emptyEnd := by
  classical
  by_cases intact : M.SegmentIntact S (M.portEdge p)
  · by_cases inside : M.SegmentIntact A (M.portEdge p)
    · rw [M.piecePortForm_of_inside intact inside]
      exact M.edgeForm_portEdge_ne_emptyEnd path p
    · by_cases next : ∃ target ∈ A, target ≠ M.portAtom p ∧ M.SeesAtom p target
      · rw [M.piecePortForm_eq_bond intact inside next]
        simp
      · rw [M.piecePortForm_eq_free intact inside next]
        simp
  · rw [M.piecePortForm_of_broken intact]
    rcases M.portForm_of_broken intact with form | form <;> simp [form]

/-- The witness's free end is the same free port of its actual component. -/
theorem q1217_actual_witness_free_port {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (S A : Finset M.Atom) {n : M.Atom} (member : n ∈ A) {p : M.Port}
    (free : M.PieceFreeEndAt S A n p) :
    ((CutComponent.remainderOf M S).piece A).IsFreePort p ∧ M.portAtom p = n := by
  have inside : M.portAtom p ∈ A := free.1 ▸ member
  refine ⟨⟨inside, ?_⟩, free.1⟩
  rw [CutComponent.piece_remainderOf_portForm M path acyclic regular S A inside]
  exact free.2

/-- The witness's fixed end is the same fixed port of its actual component. -/
theorem q1217_actual_witness_fixed_port {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (S A : Finset M.Atom) {n : M.Atom} (member : n ∈ A) {p : M.Port}
    (fixed : M.PieceFixedEndAt S A n p) :
    ((CutComponent.remainderOf M S).piece A).IsFixedPort p ∧ M.portAtom p = n := by
  have inside : M.portAtom p ∈ A := fixed.1 ▸ member
  refine ⟨⟨inside, ?_⟩, fixed.1⟩
  rw [CutComponent.piece_remainderOf_portForm M path acyclic regular S A inside]
  exact fixed.2

/-- A finite witness's end is a nonempty end at the same actual atom. -/
theorem q1217_actual_witness_end_port {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (S A : Finset M.Atom) {n : M.Atom} (member : n ∈ A) {p : M.Port}
    (ending : M.PieceEndAt S A n p) :
    ((CutComponent.remainderOf M S).piece A).IsEndPort p ∧ M.portAtom p = n := by
  have inside : M.portAtom p ∈ A := ending.1 ▸ member
  refine ⟨⟨inside, ?_⟩, ending.1⟩
  cases form : M.piecePortForm S A p with
  | bond => exact (ending.2 form).elim
  | emptyEnd => exact (piece_port_nonempty path S A p form).elim
  | nonemptyEnd status =>
    exact ⟨status, (CutComponent.piece_remainderOf_portForm M path acyclic regular S A inside).trans form⟩

/-- The literal end identities and O-serial condition give the exact
Definition 9.4 end pair in the recorded component. -/
theorem q1217_actual_witness_end_pair {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (S A : Finset M.Atom) {n : M.Atom} (member : n ∈ A) {p q : M.Port}
    (first : M.PieceEndAt S A n p) (second : M.PieceEndAt S A n q)
    (different : M.portEdge p ≠ M.portEdge q)
    (serial : M.atomKind n = .O → ¬ M.SerialPortsAt p q) :
    ((CutComponent.remainderOf M S).piece A).EndPairAt n p q :=
  ⟨first.1, second.1, fun same => different (congrArg M.portEdge same),
    (q1217_actual_witness_end_port path acyclic regular S A member first).1,
    (q1217_actual_witness_end_port path acyclic regular S A member second).1, serial⟩

end Boltzmann.HardSphere
