module

public import Boltzmann.Estimates.Prop129ActualPrefixLineGraph
public import Boltzmann.Molecule.Cutting.Prop1213ActualThinLineConvex

/-!
# Exact line-graph connectivity and Definition 3.19 connections

For an actual line-convex atom region, connectedness in its collision
edge graph means literal line equality or a bond connection through that
same region. Empty lines retain their reflexive components. This bridges
the actual O-prefix graph reader to the original connection predicate;
it makes no convexity assertion about an erased original bond graph.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Combinatorics

/-- All lines at one retained atom are connected by its actual collision
edge in the region graph, with no path or component witness assumed. -/
theorem q129_line_graph_same_on_atom (data : MoleculeData) (wf : data.WellFormed)
    (A : Finset data.incidence.Atom) (atom : data.incidence.Atom) (inside : atom ∈ A)
    {first second : data.incidence.Line} (firstOn : data.incidence.AtomOnLine atom first)
    (secondOn : data.incidence.AtomOnLine atom second) :
    ((data.incidence.lineCollisionGraph wf.atomsHaveTwoBottomPorts).edgeSubgraph A).SameComponent first second := by
  by_cases same : first = second
  · exact same ▸ Relation.EqvGen.refl first
  · apply Relation.EqvGen.rel
    refine ⟨⟨atom, inside⟩, ?_⟩
    apply (Sym2.mem_and_mem_iff same).mp
    exact ⟨(data.incidence.mem_lineEndpoints_iff_atomOnLine wf.linePathWellFormed
      wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts atom first).mpr firstOn,
      (data.incidence.mem_lineEndpoints_iff_atomOnLine wf.linePathWellFormed
      wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts atom second).mpr secondOn⟩

/-- A genuine bond connection through A gives collision-graph
connectivity using only the very same atoms of A. -/
theorem q129_line_graph_same_of_lines_connected (data : MoleculeData) (wf : data.WellFormed)
    (A : Finset data.incidence.Atom) {first second : data.incidence.Line}
    (connected : data.incidence.LinesConnectedVia A first second) :
    ((data.incidence.lineCollisionGraph wf.atomsHaveTwoBottomPorts).edgeSubgraph A).SameComponent first second := by
  have along (a b : data.incidence.AtomIn A) (path : data.incidence.SameBondComponentWithin A a b) :
      ∀ p q : data.incidence.Line, data.incidence.AtomOnLine a.val p → data.incidence.AtomOnLine b.val q →
        ((data.incidence.lineCollisionGraph wf.atomsHaveTwoBottomPorts).edgeSubgraph A).SameComponent p q := by
    induction path with
    | rel a b adjacent =>
        intro p q pOn qOn
        have common : ∃ line, data.incidence.AtomOnLine a.val line ∧ data.incidence.AtomOnLine b.val line := by
          rcases adjacent with forward | backward
          · obtain ⟨edge, parent⟩ := forward
            exact ⟨data.incidence.lineOfEdge edge, data.incidence.parentVia_atomsOnLine parent⟩
          · obtain ⟨edge, parent⟩ := backward
            exact ⟨data.incidence.lineOfEdge edge, (data.incidence.parentVia_atomsOnLine parent).symm⟩
        obtain ⟨line, aOn, bOn⟩ := common
        exact Relation.EqvGen.trans _ _ _
          (q129_line_graph_same_on_atom data wf A a.val a.property pOn aOn)
          (q129_line_graph_same_on_atom data wf A b.val b.property bOn qOn)
    | refl a =>
        intro p q pOn qOn
        exact q129_line_graph_same_on_atom data wf A a.val a.property pOn qOn
    | symm a b _ ih =>
        intro p q pOn qOn
        exact Relation.EqvGen.symm _ _ (ih q p qOn pOn)
    | trans a b c _ _ firstIH secondIH =>
        intro p q pOn qOn
        let middle := data.incidence.lineOfAtom wf.atomsHaveTwoBottomPorts b.val
        have middleOn : data.incidence.AtomOnLine b.val middle :=
          (data.incidence.mem_linesAtAtom b.val middle).mp
            (data.incidence.lineOfAtom_mem_linesAtAtom wf.atomsHaveTwoBottomPorts b.val)
        exact Relation.EqvGen.trans _ _ _ (firstIH p middle pOn middleOn) (secondIH middle q middleOn qOn)
  obtain ⟨a, b, aInside, bInside, aOn, bOn, path⟩ := connected
  exact along ⟨a, aInside⟩ ⟨b, bInside⟩ path first second aOn bOn

/-- In a line-convex region the collision graph has exactly the original
line connections, together with equality for atomless or identical lines. -/
theorem q129_line_graph_connected_iff (data : MoleculeData) (wf : data.WellFormed)
    (A : Finset data.incidence.Atom) (convex : data.incidence.r105LineConvex A)
    (first second : data.incidence.Line) :
    ((data.incidence.lineCollisionGraph wf.atomsHaveTwoBottomPorts).edgeSubgraph A).SameComponent first second ↔
      first = second ∨ data.incidence.LinesConnectedVia A first second := by
  constructor
  · intro connected
    induction connected with
    | rel first second adjacent =>
        obtain ⟨atom, endpoints⟩ := adjacent
        change data.incidence.lineEndpoints wf.atomsHaveTwoBottomPorts atom.val = Sym2.mk first second at endpoints
        have firstOn := (data.incidence.mem_lineEndpoints_iff_atomOnLine wf.linePathWellFormed
          wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts atom.val first).mp
            (endpoints.symm ▸ Sym2.mem_mk_left first second)
        have secondOn := (data.incidence.mem_lineEndpoints_iff_atomOnLine wf.linePathWellFormed
          wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts atom.val second).mp
            (endpoints.symm ▸ Sym2.mem_mk_right first second)
        exact Or.inr ⟨atom.val, atom.val, atom.property, atom.property, firstOn, secondOn, Relation.EqvGen.refl _⟩
    | refl => exact Or.inl rfl
    | symm first second _ ih =>
        exact ih.elim (fun same => Or.inl same.symm)
          (fun joined => Or.inr (data.incidence.linesConnectedVia_symm A joined))
    | trans first middle last _ _ firstIH secondIH =>
        rcases firstIH with same | firstJoined
        · subst middle
          exact secondIH
        rcases secondIH with same | secondJoined
        · subst last
          exact Or.inr firstJoined
        exact Or.inr (data.incidence.r105Remark105ii wf.linePathWellFormed convex firstJoined
          (data.incidence.linesConnectedVia_symm A secondJoined))
  · rintro (same | joined)
    · exact same ▸ Relation.EqvGen.refl first
    · exact q129_line_graph_same_of_lines_connected data wf A joined

/-- Read actual target Definition 3.19 connectivity on the original
collision graph after the SAME prefix's literal atom-edge deletions. -/
theorem q129_actual_prefix_line_connection_iff {source target : MoleculeData}
    (trace : ODeletionPrefix source target) (A : Finset source.incidence.Atom)
    (convex : target.incidence.r105LineConvex
      (Finset.univ.filter fun atom => trace.retainedAtomEmbedding atom ∈ A))
    (first second : source.incidence.Line) :
    ((source.incidence.lineCollisionGraph trace.source_wellFormed.atomsHaveTwoBottomPorts).edgeSubgraph
      (A \ q1217ActualPrefixDeletedAtoms trace)).SameComponent first second ↔
      first = second ∨ target.incidence.LinesConnectedVia
        (Finset.univ.filter fun atom => trace.retainedAtomEmbedding atom ∈ A)
        (trace.lineEquiv first) (trace.lineEquiv second) := by
  rw [← q129_actual_prefix_line_graph_connected trace A first second,
    q129_line_graph_connected_iff target trace.target_wellFormed _ convex,
    trace.lineEquiv.injective.eq_iff]

end Boltzmann.HardSphere
