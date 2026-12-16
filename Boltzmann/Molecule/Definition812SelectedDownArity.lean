module

public import Boltzmann.Molecule.Definition812OrderedCutIncidence

/-!
# Constructed arity of selected downward edges

All ports are the existing ordered bond-associated source ports. The second
port, when present, is obtained from the actual least selected later atom.
The complete preimage is proved from the constructed incidence map; neither
an arity certificate nor a claimed successor is assumed. These are local
ordered-model edge forms, not a global standalone molecule construction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Definition812OrderedCut.Arity

open Incidence

noncomputable section

variable {q : ℕ}

/-- The actual selected atoms strictly below the owner in high-to-low order. -/
def selectedBelow (A : Finset (Fin (q + 1))) (atom : Fin (q + 1)) :
    Finset (Fin (q + 1)) := A.filter fun later => atom.val < later.val

/-- The next selected atom is constructed as a genuine finite minimum. -/
def selectedSuccessor (A : Finset (Fin (q + 1))) (down : SelectedDown A)
    (later : (selectedBelow A down.val).Nonempty) : Fin (q + 1) :=
  (selectedBelow A down.val).min' later

theorem selectedSuccessor_mem_gt (A : Finset (Fin (q + 1))) (down : SelectedDown A)
    (later : (selectedBelow A down.val).Nonempty) :
    selectedSuccessor A down later ∈ A ∧
      down.val.val < (selectedSuccessor A down later).val := by
  classical
  exact Finset.mem_filter.mp (Finset.min'_mem (selectedBelow A down.val) later)

theorem selectedSuccessor_le (A : Finset (Fin (q + 1))) (down : SelectedDown A)
    (later : (selectedBelow A down.val).Nonempty) (atom : Fin (q + 1))
    (selected : atom ∈ A) (below : down.val.val < atom.val) :
    (selectedSuccessor A down later).val ≤ atom.val := by
  classical
  exact Finset.min'_le (selectedBelow A down.val) atom
    (Finset.mem_filter.mpr ⟨selected, below⟩)

theorem no_selected_between_successor (A : Finset (Fin (q + 1))) (down : SelectedDown A)
    (later : (selectedBelow A down.val).Nonempty) (middle : Fin (q + 1))
    (selected : middle ∈ A) (after : down.val.val < middle.val)
    (before : middle.val < (selectedSuccessor A down later).val) : False := by
  have minimum := selectedSuccessor_le A down later middle selected after
  omega

theorem selectedSuccessor_eq_of_consecutive (A : Finset (Fin (q + 1)))
    (down : SelectedDown A) (later : (selectedBelow A down.val).Nonempty)
    (atom : Fin (q + 1)) (selected : atom ∈ A) (below : down.val.val < atom.val)
    (consecutive : ∀ middle ∈ A, down.val.val < middle.val → middle.val < atom.val → False) :
    selectedSuccessor A down later = atom := by
  have member := selectedSuccessor_mem_gt A down later
  have minimum := selectedSuccessor_le A down later atom selected below
  have notEarlier : ¬ (selectedSuccessor A down later).val < atom.val :=
    fun earlier => consecutive _ member.1 member.2 earlier
  apply Fin.ext
  omega

/-- The second port exists only when there is an actual later selected atom. -/
def successorTopPort (A : Finset (Fin (q + 1))) (down : SelectedDown A)
    (later : (selectedBelow A down.val).Nonempty) : OrderedPort q :=
  topPort (selectedSuccessor A down later) (by
    have below := (selectedSuccessor_mem_gt A down later).2
    omega)

theorem successorTopPort_atom (A : Finset (Fin (q + 1))) (down : SelectedDown A)
    (later : (selectedBelow A down.val).Nonempty) :
    portAtom (successorTopPort A down later) = selectedSuccessor A down later := rfl

theorem successorTopPort_side (A : Finset (Fin (q + 1))) (down : SelectedDown A)
    (later : (selectedBelow A down.val).Nonempty) :
    portSide (successorTopPort A down later) = .top := rfl

theorem bottomPort_ne_successorTopPort (A : Finset (Fin (q + 1))) (down : SelectedDown A)
    (later : (selectedBelow A down.val).Nonempty) :
    bottomPort down.val down.property.2 ≠ successorTopPort A down later := by
  intro equal
  have sides := congrArg portSide equal
  cases sides

theorem portEdge_successorTopPort (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty)
    (down : SelectedDown A) (later : (selectedBelow A down.val).Nonempty) :
    portEdge A nonempty (successorTopPort A down later) = Sum.inl (Sum.inl down) := by
  have member := selectedSuccessor_mem_gt A down later
  have same := selected_consecutive_share_edge A nonempty down.val
    (selectedSuccessor A down later) down.property.1 member.1 member.2
    (no_selected_between_successor A down later)
  exact same.symm.trans
    (portEdge_selected_bottom A nonempty down.val down.property.1 down.property.2)

/-- Complete preimage, with the possible second port derived from the actual
selected filter. There are no other original source ports on this edge. -/
theorem portEdge_eq_selectedDown_iff (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty)
    (down : SelectedDown A) (port : OrderedPort q) :
    portEdge A nonempty port = Sum.inl (Sum.inl down) ↔
      port = bottomPort down.val down.property.2 ∨
      ∃ later : (selectedBelow A down.val).Nonempty, port = successorTopPort A down later := by
  classical
  constructor
  · intro equal
    rcases port with ⟨⟨atom, side⟩, valid⟩
    cases side with
    | bottom =>
        by_cases selected : atom ∈ A
        · have same : atom = down.val := by
            have labels := Sum.inl.inj (Sum.inl.inj
              ((portEdge_selected_bottom A nonempty atom selected valid).symm.trans equal))
            exact congrArg Subtype.val labels
          subst atom
          exact Or.inl rfl
        · simp [portEdge, selected] at equal
    | top =>
        by_cases selected : atom ∈ A
        · by_cases atAnchor : atom = anchor A nonempty
          · simp [portEdge, atAnchor, anchor_mem] at equal
          · have predecessorEq : selectedPredecessor A nonempty atom selected atAnchor =
                down.val := by
              have labels := Sum.inl.inj (Sum.inl.inj
                ((portEdge_selected_top A nonempty atom selected valid atAnchor).symm.trans equal))
              exact congrArg Subtype.val labels
            have before := (selectedPredecessor_mem_lt A nonempty atom selected atAnchor).2
            rw [predecessorEq] at before
            have later : (selectedBelow A down.val).Nonempty :=
              ⟨atom, Finset.mem_filter.mpr ⟨selected, before⟩⟩
            have consecutive : ∀ middle ∈ A,
                down.val.val < middle.val → middle.val < atom.val → False := by
              intro middle middleSelected after beforeAtom
              apply no_selected_between_predecessor A nonempty atom selected atAnchor
                middle middleSelected _ beforeAtom
              simpa only [predecessorEq] using after
            have successorEq := selectedSuccessor_eq_of_consecutive
              A down later atom selected before consecutive
            refine Or.inr ⟨later, ?_⟩
            apply Subtype.ext
            change (atom, Side.top) = (selectedSuccessor A down later, Side.top)
            rw [successorEq]
        · by_cases bounded : atom.val < q <;> simp [portEdge, selected, bounded] at equal
  · rintro (rfl | ⟨later, rfl⟩)
    · exact portEdge_selected_bottom A nonempty down.val down.property.1 down.property.2
    · exact portEdge_successorTopPort A nonempty down later

/-- With a later selected atom, precisely the two constructed ports occur. -/
theorem portEdge_eq_selectedDown_iff_of_later (A : Finset (Fin (q + 1)))
    (nonempty : A.Nonempty) (down : SelectedDown A)
    (later : (selectedBelow A down.val).Nonempty) (port : OrderedPort q) :
    portEdge A nonempty port = Sum.inl (Sum.inl down) ↔
      port = bottomPort down.val down.property.2 ∨ port = successorTopPort A down later := by
  rw [portEdge_eq_selectedDown_iff]
  constructor
  · rintro (first | ⟨_, second⟩)
    · exact Or.inl first
    · exact Or.inr second
  · rintro (first | second)
    · exact Or.inl first
    · exact Or.inr ⟨later, second⟩

/-- With no selected successor, exactly the owner's actual bottom port occurs. -/
theorem portEdge_eq_selectedDown_iff_of_no_later (A : Finset (Fin (q + 1)))
    (nonempty : A.Nonempty) (down : SelectedDown A)
    (none : ¬ (selectedBelow A down.val).Nonempty) (port : OrderedPort q) :
    portEdge A nonempty port = Sum.inl (Sum.inl down) ↔
      port = bottomPort down.val down.property.2 := by
  rw [portEdge_eq_selectedDown_iff]
  constructor
  · rintro (first | ⟨later, _⟩)
    · exact first
    · exact False.elim (none later)
  · exact Or.inl

/-- A terminal selected-down output is a one-port bottom free boundary. -/
theorem selectedDown_exactly_one_port_of_no_later (A : Finset (Fin (q + 1)))
    (nonempty : A.Nonempty) (down : SelectedDown A)
    (none : ¬ (selectedBelow A down.val).Nonempty) :
    ∃! port, portEdge A nonempty port = Sum.inl (Sum.inl down) := by
  exact ⟨bottomPort down.val down.property.2,
    portEdge_selected_bottom A nonempty down.val down.property.1 down.property.2,
    fun port equal => (portEdge_eq_selectedDown_iff_of_no_later A nonempty down none port).mp equal⟩

/-- In the bond case, the actual top-side port is unique, not chosen by arity. -/
theorem selectedDown_unique_top_port_of_later (A : Finset (Fin (q + 1)))
    (nonempty : A.Nonempty) (down : SelectedDown A)
    (later : (selectedBelow A down.val).Nonempty) :
    ∃! port, portEdge A nonempty port = Sum.inl (Sum.inl down) ∧ portSide port = .top := by
  refine ⟨successorTopPort A down later,
    ⟨portEdge_successorTopPort A nonempty down later, rfl⟩, ?_⟩
  intro port member
  rcases (portEdge_eq_selectedDown_iff_of_later A nonempty down later port).mp member.1 with
    first | second
  · rw [first] at member
    cases member.2
  · exact second

/-- An explicit finite set whose membership is proved equal to incidence. -/
def selectedDownPorts (A : Finset (Fin (q + 1))) (down : SelectedDown A) :
    Finset (OrderedPort q) := by
  classical
  exact if later : (selectedBelow A down.val).Nonempty then
    {bottomPort down.val down.property.2, successorTopPort A down later}
  else {bottomPort down.val down.property.2}

theorem mem_selectedDownPorts_iff (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty)
    (down : SelectedDown A) (port : OrderedPort q) :
    port ∈ selectedDownPorts A down ↔ portEdge A nonempty port = Sum.inl (Sum.inl down) := by
  classical
  by_cases later : (selectedBelow A down.val).Nonempty
  · rw [portEdge_eq_selectedDown_iff_of_later A nonempty down later port]
    simp only [selectedDownPorts, dite_eq_left later, Finset.mem_insert, Finset.mem_singleton]
  · rw [portEdge_eq_selectedDown_iff_of_no_later A nonempty down later port]
    simp only [selectedDownPorts, dite_eq_right later, Finset.mem_singleton]

theorem card_selectedDownPorts_of_later (A : Finset (Fin (q + 1))) (down : SelectedDown A)
    (later : (selectedBelow A down.val).Nonempty) : (selectedDownPorts A down).card = 2 := by
  classical
  simp [selectedDownPorts, later, bottomPort_ne_successorTopPort A down later]

theorem card_selectedDownPorts_of_no_later (A : Finset (Fin (q + 1))) (down : SelectedDown A)
    (none : ¬ (selectedBelow A down.val).Nonempty) : (selectedDownPorts A down).card = 1 := by
  classical
  simp [selectedDownPorts, none]

/-- The edge form is derived from the actual selected successor test. -/
def selectedDownForm (A : Finset (Fin (q + 1))) (down : SelectedDown A) : EdgeForm := by
  classical
  exact if (selectedBelow A down.val).Nonempty then .bond else .nonemptyEnd .free

theorem selectedDownForm_bond_iff (A : Finset (Fin (q + 1))) (down : SelectedDown A) :
    selectedDownForm A down = .bond ↔ (selectedBelow A down.val).Nonempty := by
  classical
  by_cases later : (selectedBelow A down.val).Nonempty <;> simp [selectedDownForm, later]

theorem selectedDownForm_free_iff (A : Finset (Fin (q + 1))) (down : SelectedDown A) :
    selectedDownForm A down = .nonemptyEnd .free ↔ ¬ (selectedBelow A down.val).Nonempty := by
  classical
  by_cases later : (selectedBelow A down.val).Nonempty <;> simp [selectedDownForm, later]

/-- Exact parent/child atoms and sides of a constructed bond. The child is
the least genuinely selected later atom, not the adjacent original atom. -/
theorem selectedDown_bond_parent_child (A : Finset (Fin (q + 1)))
    (nonempty : A.Nonempty) (down : SelectedDown A)
    (later : (selectedBelow A down.val).Nonempty) :
    selectedDownForm A down = .bond ∧
    portEdge A nonempty (bottomPort down.val down.property.2) = Sum.inl (Sum.inl down) ∧
    portEdge A nonempty (successorTopPort A down later) = Sum.inl (Sum.inl down) ∧
    portAtom (bottomPort down.val down.property.2) = down.val ∧
    portSide (bottomPort down.val down.property.2) = .bottom ∧
    portAtom (successorTopPort A down later) = selectedSuccessor A down later ∧
    portSide (successorTopPort A down later) = .top ∧
    down.val.val < (selectedSuccessor A down later).val := by
  exact ⟨(selectedDownForm_bond_iff A down).mpr later,
    portEdge_selected_bottom A nonempty down.val down.property.1 down.property.2,
    portEdge_successorTopPort A nonempty down later, rfl, rfl, rfl, rfl,
    (selectedSuccessor_mem_gt A down later).2⟩

end

end Boltzmann.Molecule.Definition812OrderedCut.Arity
