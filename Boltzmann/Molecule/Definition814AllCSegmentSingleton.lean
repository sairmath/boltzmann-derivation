module

public import Boltzmann.Molecule.Definition83AffectedSegmentPorts
public import Boltzmann.Molecule.Definition73AtomLinearization
public import Boltzmann.Molecule.CMoleculeCSkeleton

/-!
# Exact all-C segment reduction and terminal bond orientation

For an all-C original molecule the ov-equivalence relation is equality,
so every canonical original segment is the literal one-edge list. This is
the finite geometry of the no-O case in Proposition 8.14, not a replacement
incidence or a counting-only surrogate. A last scheduled atom has no parent;
consequently each incident original bond reaches it through its bottom port.
Original edge, port and atom identities are retained throughout.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AllCSegmentSingleton

open Classical
open RawIncidence.OvSegment RawIncidence.OvSegment.AffectedSegmentPorts

noncomputable section

variable {M : RawIncidence}

/-- No genuine O transition exists when every original atom is C. -/
private theorem not_oSerialNext (allC : ∀ atom : M.Atom, M.atomKind atom = .C)
    (first second : M.Edge) : ¬ M.OSerialNext first second := by
  rintro ⟨atom, overlap, _⟩
  rw [allC atom] at overlap
  cases overlap

/-- Every oriented segment, not only a chosen class representative, has
the literal singleton edge list. The chain cannot cross a C atom. -/
theorem segment_edges_singleton
    (allC : ∀ atom : M.Atom, M.atomKind atom = .C) (segment : M.OvSegment) :
    segment.edges = [segment.firstEdge] := by
  cases edgesEq : segment.edges with
  | nil => exact False.elim (segment.nonempty edgesEq)
  | cons first tail =>
    cases tail with
    | nil => simp [RawIncidence.OvSegment.firstEdge, edgesEq]
    | cons second rest =>
      have chain := segment.chain
      rw [edgesEq, List.isChain_cons_cons] at chain
      exact False.elim (not_oSerialNext allC first second chain.1)

/-- The canonical actual representative of an original generated class
is its SAME original edge; no arbitrary singleton is substituted. -/
theorem canonicalOriginalSegment_edges_singleton
    (allC : ∀ atom : M.Atom, M.atomKind atom = .C)
    (hpath : M.LinePathWellFormed) (edge : M.Edge) :
    (canonicalOriginalSegment hpath (M.maximalOvSegmentOf edge)).edges = [edge] := by
  let segment := canonicalOriginalSegment hpath (M.maximalOvSegmentOf edge)
  have one := segment_edges_singleton allC segment
  have sameClass := canonicalOriginalSegment_edges hpath (M.maximalOvSegmentOf edge)
  change segment.edges.toFinset = M.maximalOvSegmentEdges edge at sameClass
  rw [one, List.toFinset_cons, List.toFinset_nil, Finset.insert_empty,
    RawIncidence.IsCMolecule.maximalOvSegmentEdges_eq_singleton allC] at sameClass
  have sameEdge : segment.firstEdge = edge := Finset.singleton_injective sameClass
  exact one.trans (congrArg (fun value => [value]) sameEdge)

/-- All source atoms of this original class are precisely incident to
its one original edge, with the original port witness retained. -/
theorem mem_segmentAtoms_iff_portEdge
    (allC : ∀ atom : M.Atom, M.atomKind atom = .C)
    (edge : M.Edge) (atom : M.Atom) :
    atom ∈ M.segmentAtoms edge ↔
      ∃ port : M.Port, M.portAtom port = atom ∧ M.portEdge port = edge := by
  rw [M.mem_segmentAtoms]
  simp only [RawIncidence.IsCMolecule.sameMaximalOvSegment_iff_eq allC, eq_comm]

/-- Terminality is derived from the actual lawful schedule, not a
separate graph maximality hypothesis. This holds for either atom kind. -/
theorem terminal_not_parent
    (schedule : M.Definition73AtomLinearization) (last : Fin M.atomCount)
    (hlast : last.val + 1 = M.atomCount) (parent : M.Atom) :
    ¬ M.Parent parent (schedule.atomAt last) := by
  intro parentStep
  have before := schedule.indexOf_lt_of_parent parentStep
  rw [schedule.indexOf_atomAt] at before
  have bound := (schedule.indexOf parent).isLt
  change last.val < (schedule.indexOf parent).val at before
  omega

/-- Any original bond port at the terminal atom is bottom, since a top
port would exhibit a genuine later parent. -/
theorem terminal_bond_port_bottom
    (orientation : M.BondOrientationWellFormed)
    (schedule : M.Definition73AtomLinearization) (last : Fin M.atomCount)
    (hlast : last.val + 1 = M.atomCount) (port : M.Port)
    (atLast : M.portAtom port = schedule.atomAt last)
    (bond : M.edgeForm (M.portEdge port) = .bond) :
    M.portSide port = .bottom := by
  cases sideEq : M.portSide port with
  | bottom => rfl
  | top =>
    apply False.elim
    apply terminal_not_parent schedule last hlast
      (orientation.parentAtom ⟨M.portEdge port, bond⟩)
    refine ⟨M.portEdge port, bond, ?_, ?_⟩
    · exact (orientation.parentVia_endpoints ⟨M.portEdge port, bond⟩).2.1
    · exact (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, atLast, sideEq, rfl⟩

/-- The other endpoint of any terminal incident bond is TOP on that
same original bond. Distinctness is by original atom identity. -/
theorem other_terminal_bond_port_top
    (orientation : M.BondOrientationWellFormed)
    (schedule : M.Definition73AtomLinearization) (last : Fin M.atomCount)
    (hlast : last.val + 1 = M.atomCount) (selected other : M.Port)
    (atLast : M.portAtom selected = schedule.atomAt last)
    (notLast : M.portAtom other ≠ schedule.atomAt last)
    (bond : M.edgeForm (M.portEdge selected) = .bond)
    (sameEdge : M.portEdge other = M.portEdge selected) :
    M.portSide other = .top := by
  cases sideEq : M.portSide other with
  | top => rfl
  | bottom =>
    have selectedSide := terminal_bond_port_bottom orientation schedule last hlast
      selected atLast bond
    have unique := Finset.card_eq_one_iff_existsUnique.mp
      (orientation.bottomPort_card (M.portEdge selected) bond)
    have samePort : other = selected := unique.unique
      ((M.mem_portsOfEdgeOnSide _ _ _).mpr ⟨sameEdge, sideEq⟩)
      ((M.mem_portsOfEdgeOnSide _ _ _).mpr ⟨rfl, selectedSide⟩)
    exact False.elim (notLast ((congrArg M.portAtom samePort).trans atLast))

end

end Boltzmann.Molecule.AllCSegmentSingleton
