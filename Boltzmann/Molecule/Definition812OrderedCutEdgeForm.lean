module

public import Boltzmann.Molecule.Definition812SelectedDownArity

/-!
# Derived edge forms and port arities of the ordered cut model

Each form is constructed on the existing disjoint edge carrier. Its actual
port fiber is computed from the existing incidence map. Selected-down edges
are bonds exactly when a later selected atom exists; all remaining edges
are literal one-port ends. Fixed copies remain fixed, while the optional
top boundary and internal simple-pair members remain free.

The source ports still exclude inherited ends. These theorems supply local
arity/orientation facts, not the full incidence data of a global molecule.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Definition812OrderedCut.EdgeFormData

open Incidence Arity

noncomputable section

variable {q : ℕ}

/-- The form follows the actually constructed selected successor test. -/
def edgeForm (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty) :
    CutEdge A nonempty → EdgeForm
  | Sum.inl (Sum.inl down) => selectedDownForm A down
  | Sum.inl (Sum.inr (Sum.inl _)) => .nonemptyEnd .free
  | Sum.inl (Sum.inr (Sum.inr _)) => .nonemptyEnd .free
  | Sum.inr _ => .nonemptyEnd .fixed

/-- Explicit finite fibers; their equivalence to actual incidence is proved
below, rather than built into the definition of the source incidence. -/
def edgePorts (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty) :
    CutEdge A nonempty → Finset (OrderedPort q)
  | Sum.inl (Sum.inl down) => selectedDownPorts A down
  | Sum.inl (Sum.inr (Sum.inl boundary)) =>
      {topPort (anchor A nonempty) boundary.property}
  | Sum.inl (Sum.inr (Sum.inr internal)) =>
      {topPort internal.val internal.property.1}
  | Sum.inr fixed => {fixedCopyPort A nonempty fixed}

/-- These are exactly the fibers of the constructed source-port map. -/
theorem mem_edgePorts_iff (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty)
    (edge : CutEdge A nonempty) (port : OrderedPort q) :
    port ∈ edgePorts A nonempty edge ↔ portEdge A nonempty port = edge := by
  rcases edge with (down | boundary | internal) | fixed
  · exact mem_selectedDownPorts_iff A nonempty down port
  · simp only [edgePorts, Finset.mem_singleton]
    exact (portEdge_eq_topBoundary_iff A nonempty boundary port).symm
  · simp only [edgePorts, Finset.mem_singleton]
    exact (portEdge_eq_internal_iff A nonempty internal port).symm
  · simp only [edgePorts, Finset.mem_singleton]
    exact (portEdge_eq_fixed_iff A nonempty fixed port).symm

/-- No independent model edge is empty or unrepresented by source ports. -/
theorem edgePorts_nonempty (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty)
    (edge : CutEdge A nonempty) : (edgePorts A nonempty edge).Nonempty := by
  obtain ⟨port, equal⟩ := portEdge_surjective A nonempty edge
  exact ⟨port, (mem_edgePorts_iff A nonempty edge port).mpr equal⟩

theorem edgeForm_ne_emptyEnd (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty)
    (edge : CutEdge A nonempty) : edgeForm A nonempty edge ≠ .emptyEnd := by
  classical
  rcases edge with (down | boundary | internal) | fixed
  · by_cases later : (selectedBelow A down.val).Nonempty <;>
      simp [edgeForm, selectedDownForm, later]
  · simp [edgeForm]
  · simp [edgeForm]
  · simp [edgeForm]

/-- The bond criterion is the actual selected-down label and actual later
selected-atom test, not an assumed arity classification. -/
theorem edgeForm_eq_bond_iff (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty)
    (edge : CutEdge A nonempty) :
    edgeForm A nonempty edge = .bond ↔
      ∃ down : SelectedDown A, edge = Sum.inl (Sum.inl down) ∧
        (selectedBelow A down.val).Nonempty := by
  constructor
  · intro form
    rcases edge with (down | boundary | internal) | fixed
    · exact ⟨down, rfl, (selectedDownForm_bond_iff A down).mp form⟩
    · cases form
    · cases form
    · cases form
  · rintro ⟨down, rfl, later⟩
    exact (selectedDownForm_bond_iff A down).mpr later

/-- Equivalently, the label has an actual consecutive selected child. -/
theorem edgeForm_eq_bond_iff_consecutive (A : Finset (Fin (q + 1)))
    (nonempty : A.Nonempty) (edge : CutEdge A nonempty) :
    edgeForm A nonempty edge = .bond ↔
      ∃ (down : SelectedDown A) (child : Fin (q + 1)),
        edge = Sum.inl (Sum.inl down) ∧ child ∈ A ∧ down.val.val < child.val ∧
        ∀ middle ∈ A, down.val.val < middle.val → middle.val < child.val → False := by
  classical
  rw [edgeForm_eq_bond_iff]
  constructor
  · rintro ⟨down, equal, later⟩
    have member := selectedSuccessor_mem_gt A down later
    exact ⟨down, selectedSuccessor A down later, equal, member.1, member.2,
      no_selected_between_successor A down later⟩
  · rintro ⟨down, child, equal, selected, below, _⟩
    exact ⟨down, equal, ⟨child, Finset.mem_filter.mpr ⟨selected, below⟩⟩⟩

/-- Every declared bond has exactly two actual source ports. -/
theorem card_edgePorts_of_bond (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty)
    (edge : CutEdge A nonempty) (form : edgeForm A nonempty edge = .bond) :
    (edgePorts A nonempty edge).card = 2 := by
  obtain ⟨down, rfl, later⟩ := (edgeForm_eq_bond_iff A nonempty edge).mp form
  exact card_selectedDownPorts_of_later A down later

/-- Every declared nonempty end has exactly one actual source port. -/
theorem card_edgePorts_of_nonemptyEnd (A : Finset (Fin (q + 1)))
    (nonempty : A.Nonempty) (edge : CutEdge A nonempty) (status : EndStatus)
    (form : edgeForm A nonempty edge = .nonemptyEnd status) :
    (edgePorts A nonempty edge).card = 1 := by
  classical
  rcases edge with (down | boundary | internal) | fixed
  · by_cases later : (selectedBelow A down.val).Nonempty
    · have bond := (selectedDownForm_bond_iff A down).mpr later
      change selectedDownForm A down = .nonemptyEnd status at form
      rw [bond] at form
      cases form
    · exact card_selectedDownPorts_of_no_later A down later
  · simp [edgePorts]
  · simp [edgePorts]
  · simp [edgePorts]

/-- One-port arity as an exact uniqueness statement on the actual map. -/
theorem nonemptyEnd_unique_port (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty)
    (edge : CutEdge A nonempty) (status : EndStatus)
    (form : edgeForm A nonempty edge = .nonemptyEnd status) :
    ∃! port, portEdge A nonempty port = edge := by
  classical
  obtain ⟨port, singleton⟩ := Finset.card_eq_one.mp
    (card_edgePorts_of_nonemptyEnd A nonempty edge status form)
  refine ⟨port, ?_, ?_⟩
  · apply (mem_edgePorts_iff A nonempty edge port).mp
    rw [singleton]
    exact Finset.mem_singleton_self port
  · intro other equal
    have member := (mem_edgePorts_iff A nonempty edge other).mpr equal
    rw [singleton, Finset.mem_singleton] at member
    exact member

/-- Every bond's two actual ports have opposite sides and distinct, consecutive
selected atom identities, in the original high-to-low order. -/
theorem bond_ports_ordered (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty)
    (edge : CutEdge A nonempty) (form : edgeForm A nonempty edge = .bond) :
    ∃ parent child : OrderedPort q,
      edgePorts A nonempty edge = {parent, child} ∧ parent ≠ child ∧
      portSide parent = .bottom ∧ portSide child = .top ∧
      portAtom parent ∈ A ∧ portAtom child ∈ A ∧
      (portAtom parent).val < (portAtom child).val ∧
      ∀ middle ∈ A, (portAtom parent).val < middle.val →
        middle.val < (portAtom child).val → False := by
  classical
  obtain ⟨down, rfl, later⟩ := (edgeForm_eq_bond_iff A nonempty edge).mp form
  have member := selectedSuccessor_mem_gt A down later
  refine ⟨bottomPort down.val down.property.2, successorTopPort A down later, ?_,
    bottomPort_ne_successorTopPort A down later, rfl, rfl, down.property.1,
    member.1, member.2, no_selected_between_successor A down later⟩
  simp only [edgePorts, selectedDownPorts, dite_eq_left later]

/-- Fixed copies preserve their actual owner and use its bottom port, except
at the original bottom endpoint, where only its original top port exists. -/
theorem fixedCopy_orientation (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty)
    (fixed : FixedCopy A) :
    edgeForm A nonempty (Sum.inr fixed) = .nonemptyEnd .fixed ∧
    edgePorts A nonempty (Sum.inr fixed) = {fixedCopyPort A nonempty fixed} ∧
    portAtom (fixedCopyPort A nonempty fixed) = fixed.val ∧
    portSide (fixedCopyPort A nonempty fixed) =
      if fixed.val.val < q then .bottom else .top := by
  classical
  refine ⟨rfl, rfl, ?_, ?_⟩
  · unfold fixedCopyPort
    split_ifs <;> rfl
  · unfold fixedCopyPort
    split_ifs <;> rfl

/-- The optional top boundary retains the selected anchor's top side. -/
theorem topBoundary_orientation (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty)
    (boundary : TopBoundary A nonempty) :
    edgeForm A nonempty (Sum.inl (Sum.inr (Sum.inl boundary))) = .nonemptyEnd .free ∧
    edgePorts A nonempty (Sum.inl (Sum.inr (Sum.inl boundary))) =
      {topPort (anchor A nonempty) boundary.property} ∧
    portAtom (topPort (anchor A nonempty) boundary.property) = anchor A nonempty ∧
    portSide (topPort (anchor A nonempty) boundary.property) = .top :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- An internal simple pair's free member retains the unselected atom's top side. -/
theorem internalFree_orientation (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty)
    (internal : InternalUnselected A) :
    edgeForm A nonempty (Sum.inl (Sum.inr (Sum.inr internal))) = .nonemptyEnd .free ∧
    edgePorts A nonempty (Sum.inl (Sum.inr (Sum.inr internal))) =
      {topPort internal.val internal.property.1} ∧
    portAtom (topPort internal.val internal.property.1) = internal.val ∧
    portSide (topPort internal.val internal.property.1) = .top :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A selected owner without a selected successor retains its real bottom
port as the unique free end; the original bottom endpoint cannot be an owner. -/
theorem terminalSelectedDown_orientation (A : Finset (Fin (q + 1)))
    (nonempty : A.Nonempty) (down : SelectedDown A)
    (none : ¬ (selectedBelow A down.val).Nonempty) :
    edgeForm A nonempty (Sum.inl (Sum.inl down)) = .nonemptyEnd .free ∧
    edgePorts A nonempty (Sum.inl (Sum.inl down)) =
      {bottomPort down.val down.property.2} ∧
    portAtom (bottomPort down.val down.property.2) = down.val ∧
    portSide (bottomPort down.val down.property.2) = .bottom := by
  classical
  refine ⟨(selectedDownForm_free_iff A down).mpr none, ?_, rfl, rfl⟩
  simp only [edgePorts, selectedDownPorts, dite_eq_right none]

end

end Boltzmann.Molecule.Definition812OrderedCut.EdgeFormData
