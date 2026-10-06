module

public import Mathlib.Data.Fintype.Card

/-!
# Finite molecule incidence data

This file implements the first finite-combinatorics layer of paper Definition
3.1. It records finite identities, local edge incidences, edge forms, and
particle-line ownership. It deliberately does not yet define particle-line
paths, seriality, layers, roots, initial-link endpoints, or a full molecule.

Edges are identities in their own finite type. In particular, nothing in this
representation collapses distinct parallel bonds to one simple-graph edge.
-/

@[expose] public section

namespace Boltzmann.Molecule

/-- The two atom kinds in paper Definition 3.1(1a). -/
inductive AtomKind where
  | C
  | O
  deriving DecidableEq, Repr

/-- The local side of an edge incidence at an atom. -/
inductive Side where
  | bottom
  | top
  deriving DecidableEq, Repr

/-- The status of a nonempty end in paper Definition 3.1(1b). -/
inductive EndStatus where
  | free
  | fixed
  deriving DecidableEq, Repr

/-- The three edge forms in paper Definition 3.1(1b).

An empty end has no `EndStatus`: the paper fixes it to be free by convention.
-/
inductive EdgeForm where
  | bond
  | nonemptyEnd (status : EndStatus)
  | emptyEnd
  deriving DecidableEq, Repr

/-- Tags that keep the five finite identity carriers nominally distinct. -/
inductive CarrierKind where
  | atom
  | edge
  | port
  | line
  | link
  deriving DecidableEq, Repr

/-- A finite identity with a phantom carrier tag. Distinct tags cannot be
confused even when their carriers have the same cardinality. -/
structure Identity (kind : CarrierKind) (count : ℕ) where
  val : Fin count
  deriving DecidableEq, Repr

/-- Forget the nominal carrier tag. -/
def Identity.equivFin {kind : CarrierKind} {count : ℕ} :
    Identity kind count ≃ Fin count where
  toFun := Identity.val
  invFun := Identity.mk
  left_inv x := by cases x; rfl
  right_inv _ := rfl

instance {kind : CarrierKind} {count : ℕ} : Fintype (Identity kind count) :=
  Fintype.ofEquiv (Fin count) Identity.equivFin.symm

@[simp]
theorem Identity.card {kind : CarrierKind} {count : ℕ} :
    Fintype.card (Identity kind count) = count := by
  rw [Fintype.card_congr Identity.equivFin]
  exact Fintype.card_fin count

/-- Atom identities, nominally distinct from every other molecule carrier. -/
abbrev AtomId (count : ℕ) := Identity .atom count

/-- Edge identities, nominally distinct from every other molecule carrier. -/
abbrev EdgeId (count : ℕ) := Identity .edge count

/-- Atomic-incidence identities, nominally distinct from every other carrier. -/
abbrev PortId (count : ℕ) := Identity .port count

/-- Particle-line identities, nominally distinct from every other carrier. -/
abbrev LineId (count : ℕ) := Identity .line count

/-- Initial-link identities, nominally distinct from every other carrier. -/
abbrev LinkId (count : ℕ) := Identity .link count

/-- Raw finite incidence data for the molecule syntax.

The five natural numbers give canonical finite identity carriers. Ports are
atomic edge incidences: `portEdge`, `portAtom`, and `portSide` retain edge
identity and the local top/bottom designation. The `lineOfEdge` map records
only ownership; the assertion that its fibers are paths belongs to a later
file. Links likewise have a finite identity carrier but no endpoint or
matching structure at this layer.
-/
structure RawIncidence where
  atomCount : ℕ
  edgeCount : ℕ
  portCount : ℕ
  lineCount : ℕ
  linkCount : ℕ
  atomKind : AtomId atomCount → AtomKind
  edgeForm : EdgeId edgeCount → EdgeForm
  portEdge : PortId portCount → EdgeId edgeCount
  portAtom : PortId portCount → AtomId atomCount
  portSide : PortId portCount → Side
  lineOfEdge : EdgeId edgeCount → LineId lineCount

namespace RawIncidence

/-- The finite atom identity type of raw incidence data. -/
abbrev Atom (M : RawIncidence) := AtomId M.atomCount

/-- The finite edge identity type of raw incidence data. -/
abbrev Edge (M : RawIncidence) := EdgeId M.edgeCount

/-- The finite atomic-incidence identity type of raw incidence data. -/
abbrev Port (M : RawIncidence) := PortId M.portCount

/-- The finite particle-line identity type of raw incidence data. -/
abbrev Line (M : RawIncidence) := LineId M.lineCount

/-- The finite initial-link identity type of raw incidence data. -/
abbrev Link (M : RawIncidence) := LinkId M.linkCount

/-- All atom identities. -/
def atomFinset (M : RawIncidence) : Finset M.Atom := Finset.univ

/-- All edge identities. -/
def edgeFinset (M : RawIncidence) : Finset M.Edge := Finset.univ

/-- All port identities. -/
def portFinset (M : RawIncidence) : Finset M.Port := Finset.univ

/-- All particle-line identities. -/
def lineFinset (M : RawIncidence) : Finset M.Line := Finset.univ

/-- All initial-link identities. This does not impose endpoint or matching data. -/
def linkFinset (M : RawIncidence) : Finset M.Link := Finset.univ

/-- The port fiber of an edge identity. -/
def portsOfEdge (M : RawIncidence) (e : M.Edge) : Finset M.Port :=
  M.portFinset.filter fun p => M.portEdge p = e

/-- The ports incident to an atom, without restricting their local side. -/
def portsAtAtom (M : RawIncidence) (a : M.Atom) : Finset M.Port :=
  M.portFinset.filter fun p => M.portAtom p = a

/-- The ports incident to an atom on a specified local side. -/
def portsAtAtomOnSide (M : RawIncidence) (a : M.Atom) (side : Side) :
    Finset M.Port :=
  M.portFinset.filter fun p => M.portAtom p = a ∧ M.portSide p = side

/-- The top ports incident to an atom. -/
def topPortsAt (M : RawIncidence) (a : M.Atom) : Finset M.Port :=
  M.portsAtAtomOnSide a .top

/-- The bottom ports incident to an atom. -/
def bottomPortsAt (M : RawIncidence) (a : M.Atom) : Finset M.Port :=
  M.portsAtAtomOnSide a .bottom

/-- The edge fiber of a particle-line identity. -/
def edgesOfLine (M : RawIncidence) (line : M.Line) : Finset M.Edge :=
  M.edgeFinset.filter fun e => M.lineOfEdge e = line

/-- The port fiber of a particle-line identity, derived through edge ownership. -/
def portsOfLine (M : RawIncidence) (line : M.Line) : Finset M.Port :=
  M.portFinset.filter fun p => M.lineOfEdge (M.portEdge p) = line

/-- All collision-atom identities. -/
def collisionAtoms (M : RawIncidence) : Finset M.Atom :=
  M.atomFinset.filter fun a => M.atomKind a = .C

/-- All overlap-atom identities. -/
def overlapAtoms (M : RawIncidence) : Finset M.Atom :=
  M.atomFinset.filter fun a => M.atomKind a = .O

/-- All bond edge identities. -/
def bondEdges (M : RawIncidence) : Finset M.Edge :=
  M.edgeFinset.filter fun e => M.edgeForm e = .bond

/-- All free nonempty-end identities. -/
def freeNonemptyEndEdges (M : RawIncidence) : Finset M.Edge :=
  M.edgeFinset.filter fun e => M.edgeForm e = .nonemptyEnd .free

/-- All fixed nonempty-end identities. -/
def fixedEndEdges (M : RawIncidence) : Finset M.Edge :=
  M.edgeFinset.filter fun e => M.edgeForm e = .nonemptyEnd .fixed

/-- All nonempty-end identities, with either status. -/
def nonemptyEndEdges (M : RawIncidence) : Finset M.Edge :=
  M.freeNonemptyEndEdges ∪ M.fixedEndEdges

/-- All empty-end identities. -/
def emptyEndEdges (M : RawIncidence) : Finset M.Edge :=
  M.edgeFinset.filter fun e => M.edgeForm e = .emptyEnd

/-- All end identities, including both nonempty and empty ends. -/
def endEdges (M : RawIncidence) : Finset M.Edge :=
  M.nonemptyEndEdges ∪ M.emptyEndEdges

/-- All free-end identities.

This includes empty ends, which are always free by the paper's convention.
-/
def freeEndEdges (M : RawIncidence) : Finset M.Edge :=
  M.freeNonemptyEndEdges ∪ M.emptyEndEdges

/-- Definition 3.6's set `E_*`: every bond and every free end, including
empty ends, but no fixed end. -/
def starEdges (M : RawIncidence) : Finset M.Edge :=
  M.bondEdges ∪ M.freeEndEdges

/-- Ends on a specified local side. Empty ends belong to both side sets by
the paper's convention; a nonempty end obtains its side from its unique port
once arity well-formedness is imposed. -/
def endEdgesOnSide (M : RawIncidence) (side : Side) : Finset M.Edge :=
  M.endEdges.filter fun e =>
    M.edgeForm e = .emptyEnd ∨
      ∃ p ∈ M.portsOfEdge e, M.portSide p = side

/-- All bottom ends, including every empty end. -/
def bottomEndEdges (M : RawIncidence) : Finset M.Edge :=
  M.endEdgesOnSide .bottom

/-- All top ends, including every empty end. -/
def topEndEdges (M : RawIncidence) : Finset M.Edge :=
  M.endEdgesOnSide .top

@[simp] theorem mem_atomFinset (M : RawIncidence) (a : M.Atom) :
    a ∈ M.atomFinset := by
  simp [atomFinset]

@[simp] theorem mem_edgeFinset (M : RawIncidence) (e : M.Edge) :
    e ∈ M.edgeFinset := by
  simp [edgeFinset]

@[simp] theorem mem_portFinset (M : RawIncidence) (p : M.Port) :
    p ∈ M.portFinset := by
  simp [portFinset]

@[simp] theorem mem_lineFinset (M : RawIncidence) (line : M.Line) :
    line ∈ M.lineFinset := by
  simp [lineFinset]

@[simp] theorem mem_linkFinset (M : RawIncidence) (link : M.Link) :
    link ∈ M.linkFinset := by
  simp [linkFinset]

@[simp] theorem card_atomFinset (M : RawIncidence) :
    M.atomFinset.card = M.atomCount := by
  simp [atomFinset]

@[simp] theorem card_edgeFinset (M : RawIncidence) :
    M.edgeFinset.card = M.edgeCount := by
  simp [edgeFinset]

@[simp] theorem card_portFinset (M : RawIncidence) :
    M.portFinset.card = M.portCount := by
  simp [portFinset]

@[simp] theorem card_lineFinset (M : RawIncidence) :
    M.lineFinset.card = M.lineCount := by
  simp [lineFinset]

@[simp] theorem card_linkFinset (M : RawIncidence) :
    M.linkFinset.card = M.linkCount := by
  simp [linkFinset]

@[simp] theorem mem_portsOfEdge (M : RawIncidence) (e : M.Edge) (p : M.Port) :
    p ∈ M.portsOfEdge e ↔ M.portEdge p = e := by
  simp [portsOfEdge]

@[simp] theorem mem_portsAtAtom (M : RawIncidence) (a : M.Atom) (p : M.Port) :
    p ∈ M.portsAtAtom a ↔ M.portAtom p = a := by
  simp [portsAtAtom]

@[simp] theorem mem_portsAtAtomOnSide (M : RawIncidence) (a : M.Atom)
    (side : Side) (p : M.Port) :
    p ∈ M.portsAtAtomOnSide a side ↔
      M.portAtom p = a ∧ M.portSide p = side := by
  simp [portsAtAtomOnSide]

@[simp] theorem mem_topPortsAt (M : RawIncidence) (a : M.Atom) (p : M.Port) :
    p ∈ M.topPortsAt a ↔ M.portAtom p = a ∧ M.portSide p = .top := by
  simp [topPortsAt]

@[simp] theorem mem_bottomPortsAt (M : RawIncidence) (a : M.Atom) (p : M.Port) :
    p ∈ M.bottomPortsAt a ↔ M.portAtom p = a ∧ M.portSide p = .bottom := by
  simp [bottomPortsAt]

@[simp] theorem mem_edgesOfLine (M : RawIncidence) (line : M.Line) (e : M.Edge) :
    e ∈ M.edgesOfLine line ↔ M.lineOfEdge e = line := by
  simp [edgesOfLine]

@[simp] theorem mem_portsOfLine (M : RawIncidence) (line : M.Line) (p : M.Port) :
    p ∈ M.portsOfLine line ↔ M.lineOfEdge (M.portEdge p) = line := by
  simp [portsOfLine]

@[simp] theorem mem_collisionAtoms (M : RawIncidence) (a : M.Atom) :
    a ∈ M.collisionAtoms ↔ M.atomKind a = .C := by
  simp [collisionAtoms]

@[simp] theorem mem_overlapAtoms (M : RawIncidence) (a : M.Atom) :
    a ∈ M.overlapAtoms ↔ M.atomKind a = .O := by
  simp [overlapAtoms]

@[simp] theorem mem_bondEdges (M : RawIncidence) (e : M.Edge) :
    e ∈ M.bondEdges ↔ M.edgeForm e = .bond := by
  simp [bondEdges]

@[simp] theorem mem_freeNonemptyEndEdges (M : RawIncidence) (e : M.Edge) :
    e ∈ M.freeNonemptyEndEdges ↔ M.edgeForm e = .nonemptyEnd .free := by
  simp [freeNonemptyEndEdges]

@[simp] theorem mem_fixedEndEdges (M : RawIncidence) (e : M.Edge) :
    e ∈ M.fixedEndEdges ↔ M.edgeForm e = .nonemptyEnd .fixed := by
  simp [fixedEndEdges]

@[simp] theorem mem_nonemptyEndEdges (M : RawIncidence) (e : M.Edge) :
    e ∈ M.nonemptyEndEdges ↔
      M.edgeForm e = .nonemptyEnd .free ∨
        M.edgeForm e = .nonemptyEnd .fixed := by
  simp [nonemptyEndEdges]

@[simp] theorem mem_emptyEndEdges (M : RawIncidence) (e : M.Edge) :
    e ∈ M.emptyEndEdges ↔ M.edgeForm e = .emptyEnd := by
  simp [emptyEndEdges]

@[simp] theorem mem_endEdges (M : RawIncidence) (e : M.Edge) :
    e ∈ M.endEdges ↔
      M.edgeForm e = .nonemptyEnd .free ∨
        M.edgeForm e = .nonemptyEnd .fixed ∨ M.edgeForm e = .emptyEnd := by
  simp [endEdges, or_assoc]

@[simp] theorem mem_freeEndEdges (M : RawIncidence) (e : M.Edge) :
    e ∈ M.freeEndEdges ↔
      M.edgeForm e = .nonemptyEnd .free ∨ M.edgeForm e = .emptyEnd := by
  simp [freeEndEdges]

@[simp] theorem mem_starEdges (M : RawIncidence) (e : M.Edge) :
    e ∈ M.starEdges ↔
      M.edgeForm e = .bond ∨
        M.edgeForm e = .nonemptyEnd .free ∨ M.edgeForm e = .emptyEnd := by
  simp [starEdges]

@[simp] theorem mem_endEdgesOnSide (M : RawIncidence) (side : Side) (e : M.Edge) :
    e ∈ M.endEdgesOnSide side ↔
      e ∈ M.endEdges ∧
        (M.edgeForm e = .emptyEnd ∨
          ∃ p ∈ M.portsOfEdge e, M.portSide p = side) := by
  simp [endEdgesOnSide]

@[simp] theorem mem_bottomEndEdges (M : RawIncidence) (e : M.Edge) :
    e ∈ M.bottomEndEdges ↔
      e ∈ M.endEdges ∧
        (M.edgeForm e = .emptyEnd ∨
          ∃ p ∈ M.portsOfEdge e, M.portSide p = .bottom) := by
  simp [bottomEndEdges]

@[simp] theorem mem_topEndEdges (M : RawIncidence) (e : M.Edge) :
    e ∈ M.topEndEdges ↔
      e ∈ M.endEdges ∧
        (M.edgeForm e = .emptyEnd ∨
          ∃ p ∈ M.portsOfEdge e, M.portSide p = .top) := by
  simp [topEndEdges]

/-- Every empty end is simultaneously a bottom end. -/
theorem emptyEnd_mem_bottomEndEdges (M : RawIncidence) {e : M.Edge}
    (he : M.edgeForm e = .emptyEnd) : e ∈ M.bottomEndEdges := by
  simp [he]

/-- Every empty end is simultaneously a top end. -/
theorem emptyEnd_mem_topEndEdges (M : RawIncidence) {e : M.Edge}
    (he : M.edgeForm e = .emptyEnd) : e ∈ M.topEndEdges := by
  simp [he]

/-- Distinct edge identities have disjoint port fibers. -/
theorem disjoint_portsOfEdge (M : RawIncidence) {e e' : M.Edge} (hne : e ≠ e') :
    Disjoint (M.portsOfEdge e) (M.portsOfEdge e') := by
  refine Finset.disjoint_left.mpr ?_
  intro p hp hp'
  exact hne ((M.mem_portsOfEdge e p).mp hp |>.symm.trans
    ((M.mem_portsOfEdge e' p).mp hp'))

/-- Distinct particle-line identities have disjoint edge fibers. -/
theorem disjoint_edgesOfLine (M : RawIncidence) {line line' : M.Line}
    (hne : line ≠ line') : Disjoint (M.edgesOfLine line) (M.edgesOfLine line') := by
  refine Finset.disjoint_left.mpr ?_
  intro e he he'
  exact hne ((M.mem_edgesOfLine line e).mp he |>.symm.trans
    ((M.mem_edgesOfLine line' e).mp he'))

/-- Top and bottom incidence fibers at one atom are disjoint. -/
theorem disjoint_topPortsAt_bottomPortsAt (M : RawIncidence) (a : M.Atom) :
    Disjoint (M.topPortsAt a) (M.bottomPortsAt a) := by
  refine Finset.disjoint_left.mpr ?_
  intro p hpTop hpBottom
  simp only [M.mem_topPortsAt a p] at hpTop
  simp only [M.mem_bottomPortsAt a p] at hpBottom
  simp [hpTop.2] at hpBottom

/-- Every port at an atom is on exactly one of its two local sides. -/
theorem topPortsAt_union_bottomPortsAt (M : RawIncidence) (a : M.Atom) :
    M.topPortsAt a ∪ M.bottomPortsAt a = M.portsAtAtom a := by
  ext p
  cases hside : M.portSide p <;>
    simp [hside]

/-- Every edge is exactly one of bond, nonempty end, or empty end. -/
theorem edgeForm_partition (M : RawIncidence) :
    (M.bondEdges ∪ M.nonemptyEndEdges) ∪ M.emptyEndEdges = M.edgeFinset := by
  ext e
  cases hform : M.edgeForm e with
  | bond => simp [hform]
  | nonemptyEnd status =>
      cases status <;> simp [hform]
  | emptyEnd => simp [hform]

/-- Collision and overlap atoms partition the complete atom carrier. -/
theorem atomKind_partition (M : RawIncidence) :
    M.collisionAtoms ∪ M.overlapAtoms = M.atomFinset := by
  ext a
  cases hkind : M.atomKind a <;> simp [hkind]

/-- The paper's requirement that every bond have exactly two atomic ports. -/
def BondsHaveTwoPorts (M : RawIncidence) : Prop :=
  ∀ e : M.Edge, M.edgeForm e = .bond → (M.portsOfEdge e).card = 2

/-- The paper's requirement that every nonempty end have exactly one atomic port. -/
def NonemptyEndsHaveOnePort (M : RawIncidence) : Prop :=
  ∀ (e : M.Edge) (status : EndStatus),
    M.edgeForm e = .nonemptyEnd status → (M.portsOfEdge e).card = 1

/-- The paper's requirement that every empty end have no atomic port. -/
def EmptyEndsHaveNoPorts (M : RawIncidence) : Prop :=
  ∀ e : M.Edge, M.edgeForm e = .emptyEnd → (M.portsOfEdge e).card = 0

/-- The paper's requirement that every atom have exactly two top incidences. -/
def AtomsHaveTwoTopPorts (M : RawIncidence) : Prop :=
  ∀ a : M.Atom, (M.topPortsAt a).card = 2

/-- The paper's requirement that every atom have exactly two bottom incidences. -/
def AtomsHaveTwoBottomPorts (M : RawIncidence) : Prop :=
  ∀ a : M.Atom, (M.bottomPortsAt a).card = 2

/-- The edge-arity and atomic-valence requirements of the incidence layer. -/
def ArityWellFormed (M : RawIncidence) : Prop :=
  M.BondsHaveTwoPorts ∧
    M.NonemptyEndsHaveOnePort ∧
    M.EmptyEndsHaveNoPorts ∧
    M.AtomsHaveTwoTopPorts ∧
    M.AtomsHaveTwoBottomPorts

theorem card_portsOfEdge_of_bond (M : RawIncidence) (h : M.BondsHaveTwoPorts)
    {e : M.Edge} (he : M.edgeForm e = .bond) :
    (M.portsOfEdge e).card = 2 :=
  h e he

theorem card_portsOfEdge_of_nonemptyEnd (M : RawIncidence)
    (h : M.NonemptyEndsHaveOnePort) {e : M.Edge} {status : EndStatus}
    (he : M.edgeForm e = .nonemptyEnd status) :
    (M.portsOfEdge e).card = 1 :=
  h e status he

theorem portsOfEdge_eq_empty_of_emptyEnd (M : RawIncidence)
    (h : M.EmptyEndsHaveNoPorts) {e : M.Edge} (he : M.edgeForm e = .emptyEnd) :
    M.portsOfEdge e = ∅ := by
  apply Finset.card_eq_zero.mp
  exact h e he

theorem card_topPortsAt (M : RawIncidence) (h : M.AtomsHaveTwoTopPorts)
    (a : M.Atom) : (M.topPortsAt a).card = 2 :=
  h a

theorem card_bottomPortsAt (M : RawIncidence) (h : M.AtomsHaveTwoBottomPorts)
    (a : M.Atom) : (M.bottomPortsAt a).card = 2 :=
  h a

/-- Edge ownership always puts an edge in the fiber of its recorded line. -/
@[simp] theorem mem_edgesOfLine_owner (M : RawIncidence) (e : M.Edge) :
    e ∈ M.edgesOfLine (M.lineOfEdge e) := by
  simp

/-- Port ownership is inherited from the line owner of its edge. -/
@[simp] theorem mem_portsOfLine_owner (M : RawIncidence) (p : M.Port) :
    p ∈ M.portsOfLine (M.lineOfEdge (M.portEdge p)) := by
  simp

end RawIncidence

end Boltzmann.Molecule
