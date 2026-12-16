module

public import Boltzmann.Molecule.DescendantClosedLineTraversalPrefix
public import Boltzmann.Molecule.Definition73LineTraversalPrefixReaders
public import Boltzmann.Molecule.Definition73FullTraversalChoiceIndependence

/-!
# An actual strict-past line prefix and its complete real path

Locked source: arXiv:2408.07818v3, Definitions 3.1(2), 3.5--3.8,
3.15--3.17 including Footnote 6, and Remark 7.4(1), printed pages
26--30 and 64. A descendant-closed selected atom set is an initial block
of the genuine full source walk. The EXACT bridge between membership
and original event time being strictly before the real terminal is explicit.

The constructed original prefix has the entire selected atom-on-line
fiber and the entire retained original edge fiber. Full-walk nodup and
the actual selected filter make the remaining list disjoint from that
block. Thus every omitted event is at or AFTER the terminal, including
an event exactly there. The actual incoming-valued path is the CLOSED
original history followed by free transport of its literal terminal phase.

Full-traversal choice independence identifies that original full path with
the existing chosen line path on ALL real queries. No time order, contact,
regularity, injective event-time map, nonnegative clock or target alignment
is assumed. This is the nonempty selected-line branch only; no line/layer
clamping, full target molecule, history oracle or prescribed law is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LinePathWellFormed

open Classical

noncomputable section

/-- Construct the actual selected original line prefix together with its
complete atom/edge fibers and exact full-real closed-history/free-continuation
law. Strict-past selection and descendant closure are explicit source facts. -/
theorem exists_definition73StrictPastLinePrefix {data : MoleculeData} {d : ℕ}
    (hpath : data.incidence.LinePathWellFormed) (selected : AtomSubmolecule data)
    (hclosed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ selected →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ selected)
    (line : data.incidence.Line)
    (intersects : data.incidence.LineIntersectsAtomSet selected line)
    (phases : Definition73AllEdgePhaseConfiguration d data.incidence)
    (times : Definition73RealAtomTimes data.incidence) (terminal : ℝ)
    (hselection : ∀ atom : data.incidence.Atom, atom ∈ selected ↔ times atom < terminal) :
    ∃ (start : data.incidence.Atom) (upper : data.incidence.Edge)
        (initial : data.incidence.LineTraversal (hpath.lineEnds.bottomEndOf line).1 start upper),
      initial.edges.Nodup ∧ initial.atoms.Nodup ∧
        data.incidence.lineOfEdge upper = line ∧
        (∀ atom : data.incidence.Atom, atom ∈ initial.atoms ↔
          atom ∈ selected ∧ data.incidence.AtomOnLine atom line) ∧
        (∀ edge : data.incidence.Edge, edge ∈ initial.edges ↔
          data.incidence.lineOfEdge edge = line ∧
            EdgeMeetsAtomSubmolecule data selected edge) ∧
        initial.definition73PhasePath phases times =
          (fun query : ℝ ↦ if query ≤ terminal then
            hpath.definition73LinePhasePath line phases times query
          else Kinetic.freeTransport (query - terminal)
            (hpath.definition73LinePhasePath line phases times terminal)) := by
  obtain ⟨witness, witnessSelected, witnessOnLine⟩ := intersects
  have nonempty : data.incidence.edgeForm (hpath.lineEnds.bottomEndOf line).1 ≠
      .emptyEnd := by
    intro empty
    have member := (data.incidence.mem_atomsOnLine line witness).mpr witnessOnLine
    rw [data.incidence.atomsOnLine_eq_empty_of_bottom_emptyEnd hpath line empty] at member
    exact Finset.notMem_empty witness member
  obtain ⟨_, start, whole, edgesNodup, atomsNodup, allEdges⟩ :=
    hpath.exists_traversal_of_bottom_not_emptyEnd line nonempty
  have allAtoms (atom : data.incidence.Atom)
      (onLine : data.incidence.AtomOnLine atom line) : atom ∈ whole.atoms :=
    List.mem_toFinset.mp
      (data.incidence.atomsOnLine_subset_traversal_atoms hpath line whole allEdges
        ((data.incidence.mem_atomsOnLine line atom).mpr onLine))
  let block := whole.atoms.filter (fun atom ↦ decide (atom ∈ selected))
  have blockNonempty : block ≠ [] := by
    have member : witness ∈ block := by
      simp only [block, List.mem_filter, decide_eq_true_eq]
      exact ⟨allAtoms witness witnessOnLine, witnessSelected⟩
    intro empty
    rw [empty] at member
    exact List.not_mem_nil member
  obtain ⟨after, split⟩ := List.prefix_iff_exists_eq_append.mp
    (whole.atoms_filter_isPrefix_of_descendantClosed selected hclosed)
  have separated : List.Disjoint block after := by
    apply List.disjoint_of_nodup_append
    rw [← split]
    exact atomsNodup
  have retained : ∀ atom ∈ block, times atom < terminal := by
    intro atom member
    exact (hselection atom).mp (of_decide_eq_true (List.mem_filter.mp member).2)
  have omitted : ∀ atom ∈ after, terminal ≤ times atom := by
    intro atom member
    apply le_of_not_gt
    intro before
    have selectedAtom := (hselection atom).mpr before
    have wholeMember : atom ∈ whole.atoms := by
      rw [split]
      exact List.mem_append.mpr (Or.inr member)
    have blockMember : atom ∈ block := by
      simp only [block, List.mem_filter, decide_eq_true_eq]
      exact ⟨wholeMember, selectedAtom⟩
    exact (List.disjoint_left.mp separated blockMember) member
  obtain ⟨upper, initial, initialAtoms, initialEdges, pathReader⟩ :=
    whole.exists_prefix_with_definition73PhasePath_freeContinuation_of_atoms_eq_append
      block after split blockNonempty
  have owner : data.incidence.lineOfEdge (hpath.lineEnds.bottomEndOf line).1 = line :=
    hpath.lineEnds.lineOfEdge_bottomEndOf line
  have atomFiber (atom : data.incidence.Atom) : atom ∈ initial.atoms ↔
      atom ∈ selected ∧ data.incidence.AtomOnLine atom line := by
    constructor
    · intro member
      refine ⟨?_, initial.atomOnLine_of_mem_atoms owner member⟩
      rw [initialAtoms] at member
      exact of_decide_eq_true (List.mem_filter.mp member).2
    · rintro ⟨selectedAtom, onLine⟩
      rw [initialAtoms]
      simp only [block, List.mem_filter, decide_eq_true_eq]
      exact ⟨allAtoms atom onLine, selectedAtom⟩
  refine ⟨start, upper, initial, ?_, ?_,
    initial.lineOfEdge_eq_of_mem_edges owner initial.top_mem_edges, atomFiber, ?_, ?_⟩
  · rw [initialEdges]
    exact edgesNodup.take
  · rw [initialAtoms]
    exact atomsNodup.filter _
  · intro edge
    constructor
    · intro member
      refine ⟨initial.lineOfEdge_eq_of_mem_edges owner member, ?_⟩
      obtain ⟨atom, atomMember, port, atomEq, edgeEq⟩ :=
        initial.exists_atom_port_of_mem_edges member
      refine ⟨port, edgeEq, ?_⟩
      rw [atomEq]
      exact ((atomFiber atom).mp atomMember).1
    · rintro ⟨edgeOwner, port, edgeEq, selectedAtom⟩
      have portOwner : data.incidence.lineOfEdge (data.incidence.portEdge port) = line :=
        (congrArg data.incidence.lineOfEdge edgeEq).trans edgeOwner
      have onLine : data.incidence.AtomOnLine (data.incidence.portAtom port) line :=
        ⟨port, rfl, portOwner⟩
      have member := initial.portEdge_mem_edges_of_atom_mem hpath owner port
        ((atomFiber _).mpr ⟨selectedAtom, onLine⟩) portOwner
      simpa only [edgeEq] using member
  · funext query
    have actualPath := hpath.definition73LinePhasePath_eq_of_fullTraversal line whole phases times
    simpa only [← actualPath] using
      pathReader phases times terminal query retained omitted

end

end Boltzmann.Molecule.RawIncidence.LinePathWellFormed
