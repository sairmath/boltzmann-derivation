module

public import Boltzmann.Molecule.Incidence

/-!
# Particle-line ends and seriality

This file implements the end and local-seriality part of paper Definitions
3.1(2) and 3.6. Bottom and top ends are derived from local ports; an empty
end belongs to both classes by convention. The line-end certificate records
only the unique bottom and top end owned by each particle line.

No connectivity or ordering of the other owned edges is asserted here. In
particular, this file does not yet claim that an `edgesOfLine` fiber forms the
oriented path required by the full molecule definition.
-/

@[expose] public section

namespace Boltzmann.Molecule

namespace RawIncidence

/-- An end on a specified local side. For a nonempty end the side is witnessed
by one of its local ports; every empty end is on both sides. -/
def IsEndOnSide (M : RawIncidence) (side : Side) (e : M.Edge) : Prop :=
  e ∈ M.endEdgesOnSide side

/-- A bottom end, including every empty end. -/
def IsBottomEnd (M : RawIncidence) (e : M.Edge) : Prop :=
  e ∈ M.bottomEndEdges

/-- A top end, including every empty end. -/
def IsTopEnd (M : RawIncidence) (e : M.Edge) : Prop :=
  e ∈ M.topEndEdges

/-- The subtype of bottom-end identities. -/
abbrev BottomEnd (M : RawIncidence) := {e : M.Edge // M.IsBottomEnd e}

/-- The subtype of top-end identities. -/
abbrev TopEnd (M : RawIncidence) := {e : M.Edge // M.IsTopEnd e}

@[simp] theorem isEndOnSide_iff (M : RawIncidence) (side : Side) (e : M.Edge) :
    M.IsEndOnSide side e ↔
      e ∈ M.endEdges ∧
        (M.edgeForm e = .emptyEnd ∨
          ∃ p ∈ M.portsOfEdge e, M.portSide p = side) := by
  exact M.mem_endEdgesOnSide side e

@[simp] theorem isBottomEnd_iff (M : RawIncidence) (e : M.Edge) :
    M.IsBottomEnd e ↔
      e ∈ M.endEdges ∧
        (M.edgeForm e = .emptyEnd ∨
          ∃ p ∈ M.portsOfEdge e, M.portSide p = .bottom) := by
  exact M.mem_bottomEndEdges e

@[simp] theorem isTopEnd_iff (M : RawIncidence) (e : M.Edge) :
    M.IsTopEnd e ↔
      e ∈ M.endEdges ∧
        (M.edgeForm e = .emptyEnd ∨
          ∃ p ∈ M.portsOfEdge e, M.portSide p = .top) := by
  exact M.mem_topEndEdges e

/-- Under nonempty-end arity, a nonempty end is on a side exactly when its
unique port is on that side. -/
theorem isEndOnSide_nonemptyEnd_iff_existsUnique_port
    (M : RawIncidence) (hArity : M.NonemptyEndsHaveOnePort) (side : Side)
    {e : M.Edge} {status : EndStatus}
    (he : M.edgeForm e = .nonemptyEnd status) :
    M.IsEndOnSide side e ↔
      ∃! p : M.Port, p ∈ M.portsOfEdge e ∧ M.portSide p = side := by
  have hu : ∃! p : M.Port, p ∈ M.portsOfEdge e :=
    Finset.card_eq_one_iff_existsUnique.mp (hArity e status he)
  constructor
  · intro hs
    rcases (M.isEndOnSide_iff side e).mp hs with
      ⟨_, hempty | ⟨p, hp, hside⟩⟩
    · simp [he] at hempty
    · refine ⟨p, ⟨hp, hside⟩, ?_⟩
      intro q hq
      exact hu.unique hq.1 hp
  · rintro ⟨p, hp, _⟩
    rw [M.isEndOnSide_iff]
    refine ⟨?_, Or.inr ⟨p, hp.1, hp.2⟩⟩
    cases status <;> simp [he]

/-- Every empty end is a bottom end. -/
theorem isBottomEnd_of_emptyEnd (M : RawIncidence) {e : M.Edge}
    (he : M.edgeForm e = .emptyEnd) : M.IsBottomEnd e := by
  exact M.emptyEnd_mem_bottomEndEdges he

/-- Every empty end is a top end. -/
theorem isTopEnd_of_emptyEnd (M : RawIncidence) {e : M.Edge}
    (he : M.edgeForm e = .emptyEnd) : M.IsTopEnd e := by
  exact M.emptyEnd_mem_topEndEdges he

/-- An edge has an incidence on a specified side of an atom. The port witness
keeps multiplicity and edge identity visible. -/
def EdgeAtAtomOnSide (M : RawIncidence) (a : M.Atom) (side : Side)
    (e : M.Edge) : Prop :=
  ∃ p ∈ M.portsAtAtomOnSide a side, M.portEdge p = e

@[simp] theorem edgeAtAtomOnSide_iff (M : RawIncidence) (a : M.Atom)
    (side : Side) (e : M.Edge) :
    M.EdgeAtAtomOnSide a side e ↔
      ∃ p : M.Port,
        M.portAtom p = a ∧ M.portSide p = side ∧ M.portEdge p = e := by
  simp [EdgeAtAtomOnSide, and_assoc]

/-- A bottom edge and a top edge are serial at an atom when they have the
corresponding local incidences there and their edge identities have the same
particle-line owner. -/
def SerialAt (M : RawIncidence) (a : M.Atom) (bottom top : M.Edge) : Prop :=
  M.EdgeAtAtomOnSide a .bottom bottom ∧
    M.EdgeAtAtomOnSide a .top top ∧
    M.lineOfEdge bottom = M.lineOfEdge top

theorem serialAt_iff (M : RawIncidence) (a : M.Atom) (bottom top : M.Edge) :
    M.SerialAt a bottom top ↔
      M.EdgeAtAtomOnSide a .bottom bottom ∧
        M.EdgeAtAtomOnSide a .top top ∧
        M.lineOfEdge bottom = M.lineOfEdge top := by
  rfl

theorem lineOfEdge_eq_of_serialAt (M : RawIncidence) {a : M.Atom}
    {bottom top : M.Edge} (h : M.SerialAt a bottom top) :
    M.lineOfEdge bottom = M.lineOfEdge top :=
  h.2.2

/-- The bottom ends owned by one particle-line identity. -/
def bottomEndsOfLine (M : RawIncidence) (line : M.Line) : Finset M.Edge :=
  M.bottomEndEdges.filter fun e => M.lineOfEdge e = line

/-- The top ends owned by one particle-line identity. -/
def topEndsOfLine (M : RawIncidence) (line : M.Line) : Finset M.Edge :=
  M.topEndEdges.filter fun e => M.lineOfEdge e = line

@[simp] theorem mem_bottomEndsOfLine (M : RawIncidence) (line : M.Line)
    (e : M.Edge) :
    e ∈ M.bottomEndsOfLine line ↔ M.IsBottomEnd e ∧ M.lineOfEdge e = line := by
  simp [bottomEndsOfLine, IsBottomEnd]

@[simp] theorem mem_topEndsOfLine (M : RawIncidence) (line : M.Line)
    (e : M.Edge) :
    e ∈ M.topEndsOfLine line ↔ M.IsTopEnd e ∧ M.lineOfEdge e = line := by
  simp [topEndsOfLine, IsTopEnd]

/-- The end-only part of particle-line well-formedness.

Each line owns exactly one bottom end and exactly one top end. This certificate
does not assert that all edges owned by the line form a connected or ordered
path; that stronger condition belongs to a later slice.
-/
structure LineEndWellFormed (M : RawIncidence) : Prop where
  bottomEnd_card : ∀ line : M.Line, (M.bottomEndsOfLine line).card = 1
  topEnd_card : ∀ line : M.Line, (M.topEndsOfLine line).card = 1

/-- A line has a unique bottom end in the global bottom-end set. -/
theorem LineEndWellFormed.existsUnique_bottomEnd {M : RawIncidence}
    (h : M.LineEndWellFormed)
    (line : M.Line) :
    ∃! e : M.Edge, e ∈ M.bottomEndEdges ∧ M.lineOfEdge e = line := by
  simpa [bottomEndsOfLine] using
    (Finset.card_eq_one_iff_existsUnique.mp (h.bottomEnd_card line))

/-- A line has a unique top end in the global top-end set. -/
theorem LineEndWellFormed.existsUnique_topEnd {M : RawIncidence}
    (h : M.LineEndWellFormed)
    (line : M.Line) :
    ∃! e : M.Edge, e ∈ M.topEndEdges ∧ M.lineOfEdge e = line := by
  simpa [topEndsOfLine] using
    (Finset.card_eq_one_iff_existsUnique.mp (h.topEnd_card line))

/-- The unique bottom end owned by a line. -/
def LineEndWellFormed.bottomEndOf {M : RawIncidence}
    (h : M.LineEndWellFormed) (line : M.Line) :
    M.BottomEnd where
  val := M.bottomEndEdges.choose (fun e => M.lineOfEdge e = line)
    (h.existsUnique_bottomEnd line)
  property := (M.bottomEndEdges.choose_spec (fun e => M.lineOfEdge e = line)
    (h.existsUnique_bottomEnd line)).1

/-- The unique top end owned by a line. -/
def LineEndWellFormed.topEndOf {M : RawIncidence}
    (h : M.LineEndWellFormed) (line : M.Line) :
    M.TopEnd where
  val := M.topEndEdges.choose (fun e => M.lineOfEdge e = line)
    (h.existsUnique_topEnd line)
  property := (M.topEndEdges.choose_spec (fun e => M.lineOfEdge e = line)
    (h.existsUnique_topEnd line)).1

@[simp] theorem LineEndWellFormed.lineOfEdge_bottomEndOf
    {M : RawIncidence} (h : M.LineEndWellFormed) (line : M.Line) :
    M.lineOfEdge (h.bottomEndOf line).1 = line := by
  exact (M.bottomEndEdges.choose_spec (fun e => M.lineOfEdge e = line)
    (h.existsUnique_bottomEnd line)).2

@[simp] theorem LineEndWellFormed.lineOfEdge_topEndOf
    {M : RawIncidence} (h : M.LineEndWellFormed) (line : M.Line) :
    M.lineOfEdge (h.topEndOf line).1 = line := by
  exact (M.topEndEdges.choose_spec (fun e => M.lineOfEdge e = line)
    (h.existsUnique_topEnd line)).2

@[simp] theorem LineEndWellFormed.bottomEndOf_lineOfEdge
    {M : RawIncidence} (h : M.LineEndWellFormed) (e : M.BottomEnd) :
    h.bottomEndOf (M.lineOfEdge e.1) = e := by
  apply Subtype.ext
  exact (M.bottomEndEdges.choose_eq_iff
    (fun edge => M.lineOfEdge edge = M.lineOfEdge e.1)
    (h.existsUnique_bottomEnd (M.lineOfEdge e.1))).2 ⟨e.2, rfl⟩

@[simp] theorem LineEndWellFormed.topEndOf_lineOfEdge
    {M : RawIncidence} (h : M.LineEndWellFormed) (e : M.TopEnd) :
    h.topEndOf (M.lineOfEdge e.1) = e := by
  apply Subtype.ext
  exact (M.topEndEdges.choose_eq_iff
    (fun edge => M.lineOfEdge edge = M.lineOfEdge e.1)
    (h.existsUnique_topEnd (M.lineOfEdge e.1))).2 ⟨e.2, rfl⟩

/-- Definition 3.6's bijection between particle lines and bottom ends. -/
def LineEndWellFormed.lineEquivBottomEnd {M : RawIncidence}
    (h : M.LineEndWellFormed) :
    M.Line ≃ M.BottomEnd where
  toFun := h.bottomEndOf
  invFun e := M.lineOfEdge e.1
  left_inv := h.lineOfEdge_bottomEndOf
  right_inv := h.bottomEndOf_lineOfEdge

/-- Definition 3.6's bijection between particle lines and top ends. -/
def LineEndWellFormed.lineEquivTopEnd {M : RawIncidence}
    (h : M.LineEndWellFormed) :
    M.Line ≃ M.TopEnd where
  toFun := h.topEndOf
  invFun e := M.lineOfEdge e.1
  left_inv := h.lineOfEdge_topEndOf
  right_inv := h.topEndOf_lineOfEdge

/-- If a line's bottom end is empty, it is also that line's top end. -/
theorem LineEndWellFormed.bottomEndOf_eq_topEndOf_of_emptyEnd
    {M : RawIncidence} (h : M.LineEndWellFormed) (line : M.Line)
    (he : M.edgeForm (h.bottomEndOf line).1 = .emptyEnd) :
    (h.bottomEndOf line).1 = (h.topEndOf line).1 := by
  symm
  exact (M.topEndEdges.choose_eq_iff
    (fun edge => M.lineOfEdge edge = line)
    (h.existsUnique_topEnd line)).2
      ⟨M.emptyEnd_mem_topEndEdges he, h.lineOfEdge_bottomEndOf line⟩

/-- If a line's top end is empty, it is also that line's bottom end. -/
theorem LineEndWellFormed.topEndOf_eq_bottomEndOf_of_emptyEnd
    {M : RawIncidence} (h : M.LineEndWellFormed) (line : M.Line)
    (he : M.edgeForm (h.topEndOf line).1 = .emptyEnd) :
    (h.topEndOf line).1 = (h.bottomEndOf line).1 := by
  symm
  exact (M.bottomEndEdges.choose_eq_iff
    (fun edge => M.lineOfEdge edge = line)
    (h.existsUnique_bottomEnd line)).2
      ⟨M.emptyEnd_mem_bottomEndEdges he, h.lineOfEdge_topEndOf line⟩

end RawIncidence

end Boltzmann.Molecule
