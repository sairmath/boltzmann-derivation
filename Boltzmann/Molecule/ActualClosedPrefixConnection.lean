module

public import Boltzmann.Molecule.ComponentRestrictionLineGraph
public import Boltzmann.Molecule.Section10.RegularClosedPrefixPaths

/-!
# Actual closed-prefix line-graph connectivity

Source: Definition 3.19 and the proof of Proposition 12.9(8), Part 3,
printed pages 138--139. The graph below has every original particle line
as a vertex and precisely the original atoms in the closed physical prefix
as its edges. It is the same literal graph used by C2630, not a newly
defined carrier. Equality is kept separately because an atom-free line is
connected to itself in this graph without intersecting the selected atoms.

Only connectivity is identified here. No cycle, rank, deletion count or
single-root bound is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

open Boltzmann.Combinatorics

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)

private theorem c2631_connection_trans (wf : data.WellFormed)
    (upper : AtomLayer data.layers.bounds)
    {first middle last : data.incidence.Line}
    (firstConnection : data.incidence.LinesConnectedVia
      (data.layers.regularClosedPrefixAtoms upper) first middle)
    (lastConnection : data.incidence.LinesConnectedVia
      (data.layers.regularClosedPrefixAtoms upper) middle last) :
    data.incidence.LinesConnectedVia
      (data.layers.regularClosedPrefixAtoms upper) first last := by
  classical
  obtain ⟨a, b, ha, hb, firstOn, middleOnB, hab⟩ := firstConnection
  obtain ⟨c, d, hc, hd, middleOnC, lastOn, hcd⟩ := lastConnection
  have sameLine := data.layers.regularClosedPrefix_sameLine_kept_connected
    wf.layerWellFormed wf.linePathWellFormed wf.bondOrientation upper middle
    Finset.univ (fun _ _ => Finset.mem_univ _) ⟨b, hb⟩ ⟨c, hc⟩ middleOnB middleOnC
  have sameBond := (data.incidence.inducedBondMultigraph_sameComponent_iff
    wf.bondOrientation _ _ _).mp
    ((data.incidence.inducedBondMultigraph wf.bondOrientation
      (data.layers.regularClosedPrefixAtoms upper)).sameComponent_of_edgeSubgraph
        Finset.univ sameLine)
  exact ⟨a, d, ha, hd, firstOn, lastOn,
    Relation.EqvGen.trans _ _ _ hab (Relation.EqvGen.trans _ _ _ sameBond hcd)⟩

private theorem c2631_componentOf_eq_of_atomOnLine
    (upper : AtomLayer data.layers.bounds)
    (atom : data.incidence.AtomIn (data.layers.regularClosedPrefixAtoms upper))
    {first second : data.incidence.Line}
    (firstOn : data.incidence.AtomOnLine atom.1 first)
    (secondOn : data.incidence.AtomOnLine atom.1 second) :
    ((data.incidence.lineCollisionGraph wf.atomsHaveTwoBottomPorts).edgeSubgraph
      (data.layers.regularClosedPrefixAtoms upper)).componentOf first =
    ((data.incidence.lineCollisionGraph wf.atomsHaveTwoBottomPorts).edgeSubgraph
      (data.layers.regularClosedPrefixAtoms upper)).componentOf second := by
  apply FiniteUndirectedMultigraph.componentOf_eq_of_mem_endpoints (edge := atom)
  · exact (data.incidence.mem_lineEndpoints_iff_atomOnLine wf.linePathWellFormed
      wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts atom.1 first).mpr firstOn
  · exact (data.incidence.mem_lineEndpoints_iff_atomOnLine wf.linePathWellFormed
      wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts atom.1 second).mpr secondOn

private theorem c2631_componentOf_lineOfAtom_congr
    (upper : AtomLayer data.layers.bounds)
    {first second : data.incidence.AtomIn (data.layers.regularClosedPrefixAtoms upper)}
    (same : data.incidence.SameBondComponentWithin
      (data.layers.regularClosedPrefixAtoms upper) first second) :
    ((data.incidence.lineCollisionGraph wf.atomsHaveTwoBottomPorts).edgeSubgraph
      (data.layers.regularClosedPrefixAtoms upper)).componentOf
        (data.incidence.lineOfAtom wf.atomsHaveTwoBottomPorts first.1) =
    ((data.incidence.lineCollisionGraph wf.atomsHaveTwoBottomPorts).edgeSubgraph
      (data.layers.regularClosedPrefixAtoms upper)).componentOf
        (data.incidence.lineOfAtom wf.atomsHaveTwoBottomPorts second.1) := by
  have chosenOn (atom : data.incidence.Atom) :
      data.incidence.AtomOnLine atom
        (data.incidence.lineOfAtom wf.atomsHaveTwoBottomPorts atom) :=
    (data.incidence.mem_linesAtAtom atom _).mp
      (data.incidence.lineOfAtom_mem_linesAtAtom wf.atomsHaveTwoBottomPorts atom)
  have parentStep
      (parent child : data.incidence.AtomIn (data.layers.regularClosedPrefixAtoms upper))
      (related : data.incidence.Parent parent.1 child.1) :
      ((data.incidence.lineCollisionGraph wf.atomsHaveTwoBottomPorts).edgeSubgraph
        (data.layers.regularClosedPrefixAtoms upper)).componentOf
          (data.incidence.lineOfAtom wf.atomsHaveTwoBottomPorts parent.1) =
      ((data.incidence.lineCollisionGraph wf.atomsHaveTwoBottomPorts).edgeSubgraph
        (data.layers.regularClosedPrefixAtoms upper)).componentOf
          (data.incidence.lineOfAtom wf.atomsHaveTwoBottomPorts child.1) := by
    obtain ⟨edge, via⟩ := related
    obtain ⟨line, parentOn, childOn⟩ := data.incidence.exists_line_of_parentVia via
    exact (data.c2631_componentOf_eq_of_atomOnLine wf upper parent
      (chosenOn parent.1) parentOn).trans
      (data.c2631_componentOf_eq_of_atomOnLine wf upper child
        (chosenOn child.1) childOn).symm
  induction same with
  | rel first second adjacent =>
      rcases adjacent with forward | backward
      · exact parentStep first second forward
      · exact (parentStep second first backward).symm
  | refl atom => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ firstEq secondEq => exact firstEq.trans secondEq

/-- The literal closed-prefix line graph represents Definition 3.19
connectivity exactly, with equality accounting for all atom-free lines.
No full-source, forest, root or deletion hypothesis is needed. -/
theorem closedPrefixLineGraph_sameComponent_iff
    (upper : AtomLayer data.layers.bounds) (first second : data.incidence.Line) :
    ((data.incidence.lineCollisionGraph wf.atomsHaveTwoBottomPorts).edgeSubgraph
      (data.layers.regularClosedPrefixAtoms upper)).SameComponent first second ↔
      first = second ∨ data.incidence.LinesConnectedVia
        (data.layers.regularClosedPrefixAtoms upper) first second := by
  constructor
  · intro same
    induction same with
    | rel first second adjacent =>
        obtain ⟨atom, endpoints⟩ := adjacent
        change data.incidence.lineEndpoints wf.atomsHaveTwoBottomPorts atom.1 =
          Sym2.mk first second at endpoints
        have firstOn := (data.incidence.mem_lineEndpoints_iff_atomOnLine
          wf.linePathWellFormed wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts
          atom.1 first).mp (by rw [endpoints]; exact Sym2.mem_mk_left _ _)
        have secondOn := (data.incidence.mem_lineEndpoints_iff_atomOnLine
          wf.linePathWellFormed wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts
          atom.1 second).mp (by rw [endpoints]; exact Sym2.mem_mk_right _ _)
        exact Or.inr ⟨atom.1, atom.1, atom.2, atom.2,
          firstOn, secondOn, Relation.EqvGen.refl _⟩
    | refl line => exact Or.inl rfl
    | symm _ _ _ ih =>
        rcases ih with equal | connected
        · exact Or.inl equal.symm
        · exact Or.inr (data.incidence.linesConnectedVia_symm _ connected)
    | trans first middle last _ _ left right =>
        rcases left with equal | firstConnection
        · subst middle
          exact right
        rcases right with equal | lastConnection
        · subst last
          exact Or.inr firstConnection
        exact Or.inr (data.c2631_connection_trans wf upper firstConnection lastConnection)
  · rintro (rfl | connected)
    · exact Relation.EqvGen.refl _
    · obtain ⟨a, b, ha, hb, firstOn, secondOn, sameBond⟩ := connected
      have chosenOn (atom : data.incidence.Atom) :
          data.incidence.AtomOnLine atom
            (data.incidence.lineOfAtom wf.atomsHaveTwoBottomPorts atom) :=
        (data.incidence.mem_linesAtAtom atom _).mp
          (data.incidence.lineOfAtom_mem_linesAtAtom wf.atomsHaveTwoBottomPorts atom)
      apply (FiniteUndirectedMultigraph.componentOf_eq_iff _ _ _).mp
      exact (data.c2631_componentOf_eq_of_atomOnLine wf upper ⟨a, ha⟩
        firstOn (chosenOn a)).trans
        ((data.c2631_componentOf_lineOfAtom_congr wf upper sameBond).trans
          (data.c2631_componentOf_eq_of_atomOnLine wf upper ⟨b, hb⟩
            (chosenOn b) secondOn))

end
end Boltzmann.Molecule.MoleculeData
