module

public import Boltzmann.Molecule.ActualForestPathConvexity
public import Boltzmann.Molecule.DescendantClosedLineTraversalPrefix

/-!
# Actual line intervals of connected forest blocks

Locked arXiv:2408.07818v3, printed92--93, Figure17. Each connected
surviving forest block intersects an original particle line in one
consecutive interval. This follows from uniqueness of paths in the
original forest, not from global descendant closure. The resulting
genuine original subtraversal has exactly all selected atoms and all
incident original edges on that line, including its two boundary edges.
No target path certificate, supplied interval or original-end form is
assumed. Lines disjoint from the selected atoms remain separate empty
lines in the existing all-line construction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualForestLineIntervals

open Classical

noncomputable section

private theorem filter_prefix_of_path_convex
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) (selected : Finset V)
    (convex : ∀ {a b : V}, a ∈ selected → b ∈ selected →
      ∀ path : G.Walk a b, path.IsPath → ∀ vertex ∈ path.support, vertex ∈ selected)
    {a b : V} (path : G.Walk a b) (simple : path.IsPath) (inside : a ∈ selected) :
    ∃ after, path.support =
      path.support.filter (fun vertex => decide (vertex ∈ selected)) ++ after := by
  induction path with
  | nil => exact ⟨[], by simp [inside]⟩
  | @cons first next last edge rest ih =>
      obtain ⟨restSimple, fresh⟩ := (SimpleGraph.Walk.cons_isPath_iff edge rest).mp simple
      by_cases nextInside : next ∈ selected
      · obtain ⟨after, split⟩ := ih restSimple nextInside
        exact ⟨after, by simpa [inside] using congrArg (List.cons first) split⟩
      · have filtered : rest.support.filter (fun vertex => decide (vertex ∈ selected)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro vertex member
          have outside : vertex ∉ selected := by
            intro retained
            let segmentPath := rest.takeUntil vertex member
            have prefixSimple : segmentPath.IsPath := restSimple.takeUntil member
            have prefixFresh : first ∉ segmentPath.support := fun belongs =>
              fresh (rest.support_takeUntil_subset_support member belongs)
            have contradiction := convex inside retained (segmentPath.cons edge)
              (prefixSimple.cons prefixFresh) next
              (List.mem_cons_of_mem first segmentPath.start_mem_support)
            exact nextInside contradiction
          simp [outside]
        exact ⟨rest.support, by simp [SimpleGraph.Walk.support, inside, filtered]⟩

private theorem filter_infix_of_path_convex
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) (selected : Finset V)
    (convex : ∀ {a b : V}, a ∈ selected → b ∈ selected →
      ∀ path : G.Walk a b, path.IsPath → ∀ vertex ∈ path.support, vertex ∈ selected)
    {a b : V} (path : G.Walk a b) (simple : path.IsPath) :
    ∃ before after, path.support = before ++
      path.support.filter (fun vertex => decide (vertex ∈ selected)) ++ after := by
  induction path with
  | @nil vertex =>
      by_cases inside : vertex ∈ selected
      · exact ⟨[], [], by simp [inside]⟩
      · exact ⟨[vertex], [], by simp [inside]⟩
  | @cons first next last edge rest ih =>
      by_cases inside : first ∈ selected
      · obtain ⟨after, split⟩ := filter_prefix_of_path_convex G selected convex
          (rest.cons edge) simple inside
        exact ⟨[], after, by simpa using split⟩
      · obtain ⟨before, after, split⟩ := ih simple.of_cons
        exact ⟨first :: before, after, by
          simpa [inside] using congrArg (List.cons first) split⟩

/-- Every selected connected forest block is a literal consecutive atom
interval in an original duplicate-free particle-line traversal. -/
theorem atoms_filter_eq_interval
    (M : RawIncidence) (acyclic : M.ParentAcyclic) (forest : M.NoBondCycle)
    (selected : Finset M.Atom) (connected : (M.bondSimpleGraph selected).Preconnected)
    {lower upper : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal lower start upper) (nodup : walk.atoms.Nodup) :
    ∃ before after, walk.atoms = before ++
      walk.atoms.filter (fun atom => decide (atom ∈ selected)) ++ after := by
  have adjacent : ∀ {a b : M.Atom}, M.Parent a b → M.bondGraph.Adj a b := by
    intro a b relation
    obtain ⟨edge, via⟩ := relation
    exact (M.bondGraph_adj_iff a b).mpr ⟨acyclic.parent_ne ⟨edge, via⟩, edge, Or.inl via⟩
  let inclusion : M.bondSimpleGraph selected →g M.bondGraph :=
    { toFun := Subtype.val
      map_rel' := by
        intro a b relation
        obtain ⟨_different, parent | child⟩ := (M.bondSimpleGraph_adj selected a b).mp relation
        · exact adjacent parent
        · exact (adjacent child).symm }
  have injective : Function.Injective inclusion := fun _ _ equal => Subtype.ext equal
  have convex : ∀ {a b : M.Atom}, a ∈ selected → b ∈ selected →
      ∀ path : M.bondGraph.Walk a b, path.IsPath →
        ∀ vertex ∈ path.support, vertex ∈ selected := by
    intro a b aMember bMember path simple vertex member
    obtain ⟨original, image⟩ :=
      ActualForestPathConvexity.path_support_mem_range_of_preconnected
        forest.1 connected inclusion injective ⟨a, aMember⟩ ⟨b, bMember⟩ path simple member
    exact image ▸ original.2
  have nonempty : walk.atoms ≠ [] := by
    intro empty
    have member := walk.current_mem_atoms
    rw [empty] at member
    exact List.not_mem_nil member
  have chain : walk.atoms.IsChain M.bondGraph.Adj :=
    walk.atoms_isChain_child.imp (fun _ _ relation => (adjacent relation).symm)
  let path := SimpleGraph.Walk.ofSupport walk.atoms nonempty chain
  have support : path.support = walk.atoms := SimpleGraph.Walk.support_ofSupport nonempty chain
  have simple : path.IsPath := (SimpleGraph.Walk.isPath_def path).mpr (support.symm ▸ nodup)
  simpa only [support] using filter_infix_of_path_convex M.bondGraph selected convex path simple

/-- Each original line meeting a connected forest block has a genuine
nodup subtraversal covering exactly its selected atom and incident-edge
fibers. Its lower edge is derived, not required to be the original bottom. -/
theorem exists_connected_forest_lineRestriction
    (data : MoleculeData) (hpath : data.incidence.LinePathWellFormed)
    (acyclic : data.incidence.ParentAcyclic) (forest : data.incidence.NoBondCycle)
    (selected : AtomSubmolecule data)
    (connected : (data.incidence.bondSimpleGraph selected).Preconnected)
    (line : data.incidence.Line)
    (intersects : data.incidence.LineIntersectsAtomSet selected line) :
    ∃ (lower upper : data.incidence.Edge) (start : data.incidence.Atom)
        (segment : data.incidence.LineTraversal lower start upper),
      segment.edges.Nodup ∧ segment.atoms.Nodup ∧
        data.incidence.lineOfEdge lower = line ∧
        data.incidence.lineOfEdge upper = line ∧
        (∀ atom, atom ∈ segment.atoms ↔
          atom ∈ selected ∧ data.incidence.AtomOnLine atom line) ∧
        (∀ edge, edge ∈ segment.edges ↔ data.incidence.lineOfEdge edge = line ∧
          EdgeMeetsAtomSubmolecule data selected edge) := by
  obtain ⟨witness, witnessSelected, witnessOnLine⟩ := intersects
  have nonempty : data.incidence.edgeForm (hpath.lineEnds.bottomEndOf line).1 ≠ .emptyEnd := by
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
  let block := whole.atoms.filter (fun atom => decide (atom ∈ selected))
  have blockNonempty : block ≠ [] := by
    have member : witness ∈ block := List.mem_filter.mpr
      ⟨allAtoms witness witnessOnLine, by simpa using witnessSelected⟩
    intro empty
    rw [empty] at member
    exact List.not_mem_nil member
  obtain ⟨before, after, split⟩ :=
    atoms_filter_eq_interval data.incidence acyclic forest selected connected whole atomsNodup
  obtain ⟨lower, upper, first, segment, segmentAtoms, segmentEdges, edgeNodup, atomNodup⟩ :=
    whole.exists_nodup_restriction_of_atoms_eq_append before block after split blockNonempty
      edgesNodup atomsNodup
  have originalOwner : data.incidence.lineOfEdge (hpath.lineEnds.bottomEndOf line).1 = line :=
    hpath.lineEnds.lineOfEdge_bottomEndOf line
  have lowerMember : lower ∈ whole.edges := by
    have member := segment.incoming_mem_edges
    rw [segmentEdges] at member
    exact List.mem_of_mem_drop (List.mem_of_mem_take member)
  have owner : data.incidence.lineOfEdge lower = line :=
    whole.lineOfEdge_eq_of_mem_edges originalOwner lowerMember
  have atomMembership (atom : data.incidence.Atom) : atom ∈ segment.atoms ↔
      atom ∈ selected ∧ data.incidence.AtomOnLine atom line := by
    constructor
    · intro member
      refine ⟨?_, segment.atomOnLine_of_mem_atoms owner member⟩
      rw [segmentAtoms] at member
      exact of_decide_eq_true (List.mem_filter.mp member).2
    · rintro ⟨retained, onLine⟩
      rw [segmentAtoms]
      exact List.mem_filter.mpr ⟨allAtoms atom onLine, by simpa using retained⟩
  refine ⟨lower, upper, first, segment, edgeNodup, atomNodup, owner,
    segment.lineOfEdge_eq_of_mem_edges owner segment.top_mem_edges, atomMembership, ?_⟩
  intro edge
  constructor
  · intro member
    refine ⟨segment.lineOfEdge_eq_of_mem_edges owner member, ?_⟩
    obtain ⟨atom, atomMem, port, atomEq, edgeEq⟩ := segment.exists_atom_port_of_mem_edges member
    refine ⟨port, edgeEq, ?_⟩
    rw [atomEq]
    exact ((atomMembership atom).mp atomMem).1
  · rintro ⟨edgeOwner, port, edgeEq, retained⟩
    have portOwner : data.incidence.lineOfEdge (data.incidence.portEdge port) = line :=
      (congrArg data.incidence.lineOfEdge edgeEq).trans edgeOwner
    have onLine : data.incidence.AtomOnLine (data.incidence.portAtom port) line :=
      ⟨port, rfl, portOwner⟩
    have member := segment.portEdge_mem_edges_of_atom_mem hpath owner port
      ((atomMembership _).mpr ⟨retained, onLine⟩) portOwner
    simpa only [edgeEq] using member

end

end Boltzmann.Molecule.ActualForestLineIntervals
