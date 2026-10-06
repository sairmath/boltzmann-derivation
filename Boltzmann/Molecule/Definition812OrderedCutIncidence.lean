module

public import Boltzmann.Molecule.Definition812OrderedCutCarrier
public import Boltzmann.Molecule.Incidence

/-!
# Incidence in the ordered bond-associated cut model

The source ports retain their original atom and side. A bottom port exists
only below an atom strictly above the original bottom endpoint; a top port
exists only above an atom strictly below the original top endpoint. Inherited
ends are excluded, not turned into nonexistent source bonds.

The nonfixed identities are the independently constructed ordered output
carrier. Each unselected atom additionally has its own fixed-copy identity.
Selected top ports are routed to the greatest genuinely selected predecessor,
or to the top free boundary if they belong to the actual selected minimum.

This is segment-local ordered incidence, not a standalone cut molecule or a
global source-port equivalence. It asserts no singular-operator identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Definition812OrderedCut.Incidence

noncomputable section

variable {q : ℕ}

/-- Exactly the original ports adjacent to an original bond. -/
abbrev OrderedPort (q : ℕ) :=
  {pair : Fin (q + 1) × Side //
    match pair.2 with
    | .bottom => pair.1.val < q
    | .top => 0 < pair.1.val}

/-- Literal original atom identity. -/
def portAtom (port : OrderedPort q) : Fin (q + 1) := port.val.1

/-- Literal original side identity. -/
def portSide (port : OrderedPort q) : Side := port.val.2

def bottomPort (atom : Fin (q + 1)) (bounded : atom.val < q) : OrderedPort q :=
  ⟨(atom, .bottom), bounded⟩

def topPort (atom : Fin (q + 1)) (positive : 0 < atom.val) : OrderedPort q :=
  ⟨(atom, .top), positive⟩

theorem portAtom_bottomPort (atom : Fin (q + 1)) (bounded : atom.val < q) :
    portAtom (bottomPort atom bounded) = atom := rfl

theorem portSide_bottomPort (atom : Fin (q + 1)) (bounded : atom.val < q) :
    portSide (bottomPort atom bounded) = .bottom := rfl

theorem portAtom_topPort (atom : Fin (q + 1)) (positive : 0 < atom.val) :
    portAtom (topPort atom positive) = atom := rfl

theorem portSide_topPort (atom : Fin (q + 1)) (positive : 0 < atom.val) :
    portSide (topPort atom positive) = .top := rfl

/-- Actual selected predecessors, not an independently supplied ordering. -/
def selectedAbove (A : Finset (Fin (q + 1))) (atom : Fin (q + 1)) :
    Finset (Fin (q + 1)) := A.filter fun previous => previous.val < atom.val

theorem selectedAbove_nonempty (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty)
    (atom : Fin (q + 1)) (selected : atom ∈ A)
    (notAnchor : atom ≠ anchor A nonempty) : (selectedAbove A atom).Nonempty := by
  classical
  have minimum := anchor_le A nonempty selected
  have different : atom.val ≠ (anchor A nonempty).val := fun equal =>
    notAnchor (Fin.ext equal)
  refine ⟨anchor A nonempty, Finset.mem_filter.mpr ⟨anchor_mem A nonempty, ?_⟩⟩
  omega

/-- The predecessor is the finite maximum of actual selected earlier atoms. -/
def selectedPredecessor (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty)
    (atom : Fin (q + 1)) (selected : atom ∈ A)
    (notAnchor : atom ≠ anchor A nonempty) : Fin (q + 1) :=
  (selectedAbove A atom).max' (selectedAbove_nonempty A nonempty atom selected notAnchor)

theorem selectedPredecessor_mem_lt (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty)
    (atom : Fin (q + 1)) (selected : atom ∈ A)
    (notAnchor : atom ≠ anchor A nonempty) :
    selectedPredecessor A nonempty atom selected notAnchor ∈ A ∧
      (selectedPredecessor A nonempty atom selected notAnchor).val < atom.val := by
  classical
  exact Finset.mem_filter.mp (Finset.max'_mem (selectedAbove A atom)
    (selectedAbove_nonempty A nonempty atom selected notAnchor))

theorem le_selectedPredecessor (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty)
    (atom : Fin (q + 1)) (selected : atom ∈ A)
    (notAnchor : atom ≠ anchor A nonempty) (previous : Fin (q + 1))
    (previousSelected : previous ∈ A) (earlier : previous.val < atom.val) :
    previous.val ≤ (selectedPredecessor A nonempty atom selected notAnchor).val := by
  classical
  exact Finset.le_max' (selectedAbove A atom) previous
    (Finset.mem_filter.mpr ⟨previousSelected, earlier⟩)

/-- No selected atom lies between the actual predecessor and its successor. -/
theorem no_selected_between_predecessor (A : Finset (Fin (q + 1)))
    (nonempty : A.Nonempty) (atom : Fin (q + 1)) (selected : atom ∈ A)
    (notAnchor : atom ≠ anchor A nonempty) (middle : Fin (q + 1))
    (middleSelected : middle ∈ A)
    (after : (selectedPredecessor A nonempty atom selected notAnchor).val < middle.val)
    (before : middle.val < atom.val) : False := by
  have maximal := le_selectedPredecessor A nonempty atom selected notAnchor
    middle middleSelected before
  omega

theorem selectedPredecessor_eq_of_consecutive (A : Finset (Fin (q + 1)))
    (nonempty : A.Nonempty) (atom : Fin (q + 1)) (selected : atom ∈ A)
    (notAnchor : atom ≠ anchor A nonempty) (previous : Fin (q + 1))
    (previousSelected : previous ∈ A) (earlier : previous.val < atom.val)
    (consecutive : ∀ middle ∈ A, previous.val < middle.val → middle.val < atom.val → False) :
    selectedPredecessor A nonempty atom selected notAnchor = previous := by
  have upper := selectedPredecessor_mem_lt A nonempty atom selected notAnchor
  have lower := le_selectedPredecessor A nonempty atom selected notAnchor
    previous previousSelected earlier
  have notLater : ¬ previous.val <
      (selectedPredecessor A nonempty atom selected notAnchor).val := by
    intro later
    exact consecutive _ upper.1 later upper.2
  apply Fin.ext
  omega

abbrev FixedCopy (A : Finset (Fin (q + 1))) := {atom : Fin (q + 1) // atom ∉ A}

/-- All model edges: the original nonfixed block and disjoint fixed copies. -/
abbrev CutEdge (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty) :=
  Output A nonempty ⊕ FixedCopy A

/-- Exact new incidence, retaining every original source atom and side. -/
def portEdge (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty)
    (port : OrderedPort q) : CutEdge A nonempty := by
  classical
  rcases port with ⟨⟨atom, side⟩, valid⟩
  cases side with
  | bottom =>
      exact if selected : atom ∈ A then
        Sum.inl (Sum.inl ⟨atom, selected, valid⟩)
      else Sum.inr ⟨atom, selected⟩
  | top =>
      exact if selected : atom ∈ A then
        if atAnchor : atom = anchor A nonempty then
          Sum.inl (Sum.inr (Sum.inl ⟨(), by simpa only [← atAnchor] using valid⟩))
        else
          Sum.inl (Sum.inl ⟨selectedPredecessor A nonempty atom selected atAnchor,
            (selectedPredecessor_mem_lt A nonempty atom selected atAnchor).1, by
              have earlier := (selectedPredecessor_mem_lt A nonempty atom selected atAnchor).2
              have bound := atom.isLt
              omega⟩)
      else if internal : atom.val < q then
        Sum.inl (Sum.inr (Sum.inr ⟨atom, valid, internal, selected⟩))
      else Sum.inr ⟨atom, selected⟩

theorem portEdge_selected_bottom (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty)
    (atom : Fin (q + 1)) (selected : atom ∈ A) (bounded : atom.val < q) :
    portEdge A nonempty (bottomPort atom bounded) =
      Sum.inl (Sum.inl ⟨atom, selected, bounded⟩) := by
  classical
  simp only [portEdge, bottomPort, dite_eq_left selected]

theorem portEdge_unselected_bottom (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty)
    (atom : Fin (q + 1)) (unselected : atom ∉ A) (bounded : atom.val < q) :
    portEdge A nonempty (bottomPort atom bounded) = Sum.inr ⟨atom, unselected⟩ := by
  classical
  simp only [portEdge, bottomPort, dite_eq_right unselected]

theorem portEdge_anchor_top (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty)
    (positive : 0 < (anchor A nonempty).val) :
    portEdge A nonempty (topPort (anchor A nonempty) positive) =
      Sum.inl (Sum.inr (Sum.inl ⟨(), positive⟩)) := by
  classical
  simp [portEdge, topPort, anchor_mem]

theorem portEdge_selected_top (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty)
    (atom : Fin (q + 1)) (selected : atom ∈ A) (positive : 0 < atom.val)
    (notAnchor : atom ≠ anchor A nonempty) :
    portEdge A nonempty (topPort atom positive) =
      Sum.inl (Sum.inl ⟨selectedPredecessor A nonempty atom selected notAnchor,
        (selectedPredecessor_mem_lt A nonempty atom selected notAnchor).1, by
          have earlier := (selectedPredecessor_mem_lt A nonempty atom selected notAnchor).2
          omega⟩) := by
  classical
  simp only [portEdge, topPort, dite_eq_left selected, dite_eq_right notAnchor]

theorem portEdge_unselected_internal_top (A : Finset (Fin (q + 1)))
    (nonempty : A.Nonempty) (atom : Fin (q + 1)) (unselected : atom ∉ A)
    (positive : 0 < atom.val) (bounded : atom.val < q) :
    portEdge A nonempty (topPort atom positive) =
      Sum.inl (Sum.inr (Sum.inr ⟨atom, positive, bounded, unselected⟩)) := by
  classical
  simp only [portEdge, topPort, dite_eq_right unselected, dite_eq_left bounded]

theorem portEdge_unselected_bottom_endpoint_top (A : Finset (Fin (q + 1)))
    (nonempty : A.Nonempty) (atom : Fin (q + 1)) (unselected : atom ∉ A)
    (positive : 0 < atom.val) (notBounded : ¬ atom.val < q) :
    portEdge A nonempty (topPort atom positive) = Sum.inr ⟨atom, unselected⟩ := by
  classical
  simp only [portEdge, topPort, dite_eq_right unselected, dite_eq_right notBounded]

/-- Every unselected atom has an actual original adjacent port, even at the
bottom endpoint; nonemptiness of the selection rules out the empty chain. -/
theorem unselected_endpoint_positive (A : Finset (Fin (q + 1)))
    (nonempty : A.Nonempty) (atom : Fin (q + 1)) (unselected : atom ∉ A)
    (notBounded : ¬ atom.val < q) : 0 < atom.val := by
  have atomBound := atom.isLt
  have anchorBound := (anchor A nonempty).isLt
  by_contra notPositive
  have equal : atom = anchor A nonempty := by apply Fin.ext; omega
  apply unselected
  rw [equal]
  exact anchor_mem A nonempty

/-- The unique original port assigned to a fixed-copy edge. -/
def fixedCopyPort (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty)
    (fixed : FixedCopy A) : OrderedPort q := by
  classical
  exact if bounded : fixed.val.val < q then bottomPort fixed.val bounded
    else topPort fixed.val
      (unselected_endpoint_positive A nonempty fixed.val fixed.property bounded)

theorem portEdge_fixedCopyPort (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty)
    (fixed : FixedCopy A) : portEdge A nonempty (fixedCopyPort A nonempty fixed) =
      Sum.inr fixed := by
  classical
  unfold fixedCopyPort
  split_ifs with bounded
  · exact portEdge_unselected_bottom A nonempty fixed.val fixed.property bounded
  · exact portEdge_unselected_bottom_endpoint_top A nonempty fixed.val fixed.property _ bounded

/-- Every independently specified edge really has an original source port. -/
theorem portEdge_surjective (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty) :
    Function.Surjective (portEdge A nonempty) := by
  intro edge
  rcases edge with (down | boundary | internal) | fixed
  · exact ⟨bottomPort down.val down.property.2,
      portEdge_selected_bottom A nonempty down.val down.property.1 down.property.2⟩
  · rcases boundary with ⟨value, positive⟩
    cases value
    exact ⟨topPort (anchor A nonempty) positive, portEdge_anchor_top A nonempty positive⟩
  · exact ⟨topPort internal.val internal.property.1,
      portEdge_unselected_internal_top A nonempty internal.val internal.property.2.2
        internal.property.1 internal.property.2.1⟩
  · exact ⟨fixedCopyPort A nonempty fixed, portEdge_fixedCopyPort A nonempty fixed⟩

/-- A fixed-copy edge has exactly one actual bond-associated source port. -/
theorem portEdge_eq_fixed_iff (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty)
    (fixed : FixedCopy A) (port : OrderedPort q) :
    portEdge A nonempty port = Sum.inr fixed ↔ port = fixedCopyPort A nonempty fixed := by
  classical
  constructor
  · intro equal
    rcases port with ⟨⟨atom, side⟩, valid⟩
    cases side with
    | bottom =>
        by_cases selected : atom ∈ A
        · simp [portEdge, selected] at equal
        · have same : atom = fixed.val := by
            exact congrArg Subtype.val (Sum.inr.inj
              ((portEdge_unselected_bottom A nonempty atom selected valid).symm.trans equal))
          subst atom
          simp only [fixedCopyPort, dite_eq_left valid, bottomPort]
    | top =>
        by_cases selected : atom ∈ A
        · by_cases atAnchor : atom = anchor A nonempty
          · simp [portEdge, atAnchor, anchor_mem] at equal
          · simp [portEdge, selected, atAnchor] at equal
        · by_cases bounded : atom.val < q
          · simp [portEdge, selected, bounded] at equal
          · have same : atom = fixed.val := by
              exact congrArg Subtype.val (Sum.inr.inj
                ((portEdge_unselected_bottom_endpoint_top
                  A nonempty atom selected valid bounded).symm.trans equal))
            subst atom
            simp only [fixedCopyPort, dite_eq_right bounded, topPort]
  · rintro rfl
    exact portEdge_fixedCopyPort A nonempty fixed

theorem fixedCopy_exactly_one_port (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty)
    (fixed : FixedCopy A) : ∃! port, portEdge A nonempty port = Sum.inr fixed := by
  exact ⟨fixedCopyPort A nonempty fixed, portEdge_fixedCopyPort A nonempty fixed,
    fun port equal => (portEdge_eq_fixed_iff A nonempty fixed port).mp equal⟩

/-- The optional top boundary is incident only to the actual selected minimum. -/
theorem portEdge_eq_topBoundary_iff (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty)
    (boundary : TopBoundary A nonempty) (port : OrderedPort q) :
    portEdge A nonempty port = Sum.inl (Sum.inr (Sum.inl boundary)) ↔
      port = topPort (anchor A nonempty) boundary.property := by
  classical
  rcases boundary with ⟨value, positive⟩
  cases value
  constructor
  · intro equal
    rcases port with ⟨⟨atom, side⟩, valid⟩
    cases side with
    | bottom =>
        by_cases selected : atom ∈ A <;> simp [portEdge, selected] at equal
    | top =>
        by_cases selected : atom ∈ A
        · by_cases atAnchor : atom = anchor A nonempty
          · subst atom
            rfl
          · simp [portEdge, selected, atAnchor] at equal
        · by_cases bounded : atom.val < q <;> simp [portEdge, selected, bounded] at equal
  · rintro rfl
    exact portEdge_anchor_top A nonempty positive

theorem topBoundary_exactly_one_port (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty)
    (boundary : TopBoundary A nonempty) :
    ∃! port, portEdge A nonempty port = Sum.inl (Sum.inr (Sum.inl boundary)) := by
  rcases boundary with ⟨value, positive⟩
  cases value
  exact ⟨topPort (anchor A nonempty) positive, portEdge_anchor_top A nonempty positive,
    fun port equal => (portEdge_eq_topBoundary_iff A nonempty ⟨(), positive⟩ port).mp equal⟩

/-- The free member of an internal simple pair is exactly that atom's top port. -/
theorem portEdge_eq_internal_iff (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty)
    (internal : InternalUnselected A) (port : OrderedPort q) :
    portEdge A nonempty port = Sum.inl (Sum.inr (Sum.inr internal)) ↔
      port = topPort internal.val internal.property.1 := by
  classical
  constructor
  · intro equal
    rcases port with ⟨⟨atom, side⟩, valid⟩
    cases side with
    | bottom =>
        by_cases selected : atom ∈ A <;> simp [portEdge, selected] at equal
    | top =>
        by_cases selected : atom ∈ A
        · by_cases atAnchor : atom = anchor A nonempty
          · simp [portEdge, atAnchor, anchor_mem] at equal
          · simp [portEdge, selected, atAnchor] at equal
        · by_cases bounded : atom.val < q
          · have same : atom = internal.val := by
              have labels := Sum.inr.inj (Sum.inr.inj (Sum.inl.inj
                ((portEdge_unselected_internal_top
                  A nonempty atom selected valid bounded).symm.trans equal)))
              exact congrArg Subtype.val labels
            subst atom
            rfl
          · simp [portEdge, selected, bounded] at equal
  · rintro rfl
    exact portEdge_unselected_internal_top A nonempty internal.val internal.property.2.2
      internal.property.1 internal.property.2.1

theorem internalFree_exactly_one_port (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty)
    (internal : InternalUnselected A) :
    ∃! port, portEdge A nonempty port = Sum.inl (Sum.inr (Sum.inr internal)) := by
  exact ⟨topPort internal.val internal.property.1,
    portEdge_unselected_internal_top A nonempty internal.val internal.property.2.2
      internal.property.1 internal.property.2.1,
    fun port equal => (portEdge_eq_internal_iff A nonempty internal port).mp equal⟩

/-- A consecutive pair of actual selected atoms has the same downward edge
at the first and upward edge at the second. No child is postulated at the
original bottom endpoint. -/
theorem selected_consecutive_share_edge (A : Finset (Fin (q + 1)))
    (nonempty : A.Nonempty) (previous atom : Fin (q + 1))
    (previousSelected : previous ∈ A) (selected : atom ∈ A)
    (earlier : previous.val < atom.val)
    (consecutive : ∀ middle ∈ A, previous.val < middle.val → middle.val < atom.val → False) :
    portEdge A nonempty (bottomPort previous (by omega)) =
      portEdge A nonempty (topPort atom (by omega)) := by
  classical
  have notAnchor : atom ≠ anchor A nonempty := by
    intro same
    have minimum := anchor_le A nonempty previousSelected
    rw [← same] at minimum
    omega
  rw [portEdge_selected_bottom A nonempty previous previousSelected,
    portEdge_selected_top A nonempty atom selected _ notAnchor]
  apply congrArg Sum.inl
  apply congrArg Sum.inl
  apply Subtype.ext
  exact (selectedPredecessor_eq_of_consecutive A nonempty atom selected notAnchor
    previous previousSelected earlier consecutive).symm

/-- The source port carrier is genuinely empty at zero bonds. -/
theorem no_orderedPort_of_zero (port : OrderedPort 0) : False := by
  rcases port with ⟨⟨atom, side⟩, valid⟩
  have bound := atom.isLt
  cases side <;> dsimp at valid <;> omega

/-- Consequently no hidden fixed or nonfixed output edge appears at zero bonds. -/
theorem no_cutEdge_of_zero (A : Finset (Fin (0 + 1))) (nonempty : A.Nonempty)
    (edge : CutEdge A nonempty) : False := by
  obtain ⟨port, _⟩ := portEdge_surjective A nonempty edge
  exact no_orderedPort_of_zero port

end

end Boltzmann.Molecule.Definition812OrderedCut.Incidence
