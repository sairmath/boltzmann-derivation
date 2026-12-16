module

public import Boltzmann.Estimates.Prop129ActualLineGraphConnections
public import Boltzmann.Molecule.ComponentRecollisionLineGraphRank
public import Boltzmann.Molecule.ActualThinComponentOwner

/-!
# The original whole-molecule cycle predicate in the line graph

Identify the actual bond component at an incident atom with the complete
component of that SAME line. The existing componentwise rank theorem then
reads Definition 3.19 exactly. Positive line-component rank supplies an
actual atom on the line; empty lines are included and cannot carry a cycle.
This is a whole-carrier reader, to be applied to a genuine closed-prefix
restriction only after its literal bond and line graphs are identified.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Combinatorics

/-- The actual whole-atom bond component through an incident atom is the
complete molecular component of the same original particle line. -/
theorem q129_whole_component_atoms_at_line (data : MoleculeData) (wf : data.WellFormed)
    (atom : data.incidence.Atom) (line : data.incidence.Line)
    (onLine : data.incidence.AtomOnLine atom line) :
    data.incidence.connectedComponentAtomsAt Finset.univ ⟨atom, Finset.mem_univ _⟩ =
      data.incidence.moleculeComponentAtoms
        (data.incidence.moleculeComponentOfLine wf.lineEndWellFormed line) := by
  have component : data.incidence.connectedComponentAtomsAt Finset.univ ⟨atom, Finset.mem_univ _⟩ =
      data.incidence.def128CompOf Finset.univ atom := by
    ext other
    rw [data.incidence.mem_connectedComponentAtomsAt, data.incidence.def128_mem_compOf]
    constructor
    · rintro ⟨member, connected⟩
      exact ⟨member, Finset.mem_univ _, Relation.EqvGen.symm _ _ connected⟩
    · rintro ⟨member, _, connected⟩
      exact ⟨member, Relation.EqvGen.symm _ _ connected⟩
  rw [component, wf.def128CompOf_univ_eq_moleculeComponentAtoms]
  apply congrArg data.incidence.moleculeComponentAtoms
  obtain ⟨port, atAtom, owner⟩ := onLine
  have incident : data.incidence.EdgeAtAtomOnSide atom (data.incidence.portSide port)
      (data.incidence.portEdge port) := by
    rw [data.incidence.edgeAtAtomOnSide_iff]
    exact ⟨port, atAtom, rfl, rfl⟩
  exact (data.incidence.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence
    wf.atomsHaveTwoBottomPorts atom _ _ incident).symm.trans
      (data.incidence.moleculeComponentOfEdge_eq_componentOfLine_of_owner
        wf.linePathWellFormed line _ owner)

/-- Positive rank in a line's actual component forces an actual atom on
that very line, including the isolated empty-line boundary case. -/
theorem q129_line_graph_positive_meets_line (data : MoleculeData) (wf : data.WellFormed)
    (line : data.incidence.Line)
    (positive : 0 < ((data.incidence.lineCollisionGraph wf.atomsHaveTwoBottomPorts).componentSubgraph
      ((data.incidence.lineCollisionGraph wf.atomsHaveTwoBottomPorts).componentOf line)).circuitRank) :
    data.incidence.LineIntersectsAtomSet Finset.univ line := by
  let G := data.incidence.lineCollisionGraph wf.atomsHaveTwoBottomPorts
  have bound := (G.componentSubgraph (G.componentOf line)).circuitRank_le_card_edge
  have edgePositive : 0 < Fintype.card (G.ComponentEdge (G.componentOf line)) := by
    exact_mod_cast positive.trans_le bound
  obtain ⟨edge⟩ := Fintype.card_pos_iff.mp edgePositive
  obtain ⟨⟨first, second⟩, endpoints⟩ := Sym2.mk_surjective (G.endpoints edge.val)
  have firstMem : first ∈ G.endpoints edge.val := by
    rw [← endpoints]
    exact Sym2.mem_mk_left _ _
  have nonempty : (data.incidence.atomsOnLine line).Nonempty := by
    by_contra missing
    have empty : data.incidence.atomsOnLine line = ∅ := Finset.not_nonempty_iff_eq_empty.mp missing
    have same : line = first := data.incidence.eq_of_componentOf_eq_of_atomsOnLine_eq_empty
      wf.atomsHaveTwoBottomPorts empty (edge.property first firstMem).symm
    have onFirst := (data.incidence.mem_lineEndpoints_iff_atomOnLine wf.linePathWellFormed
      wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts edge.val first).mp firstMem
    have member := (data.incidence.mem_atomsOnLine line edge.val).mpr (same.symm ▸ onFirst)
    rw [empty] at member
    exact Finset.notMem_empty _ member
  obtain ⟨atom, member⟩ := nonempty
  exact ⟨atom, Finset.mem_univ _, (data.incidence.mem_atomsOnLine line atom).mp member⟩

/-- On the whole actual molecule, Definition 3.19 cycles are exactly
positive rank of the SAME line's collision-graph component. -/
theorem q129_whole_line_cycle_iff (data : MoleculeData) (wf : data.WellFormed)
    (line : data.incidence.Line) :
    data.incidence.LineConnectedToCycleWithin wf.bondOrientation Finset.univ line ↔
      0 < ((data.incidence.lineCollisionGraph wf.atomsHaveTwoBottomPorts).componentSubgraph
        ((data.incidence.lineCollisionGraph wf.atomsHaveTwoBottomPorts).componentOf line)).circuitRank := by
  have rank := wf.moleculeComponentRecollisionNumber_componentOfLine_eq_lineGraphRank line
  constructor
  · rintro ⟨anchor, onLine, cycle⟩
    change 0 < data.incidence.recollisionNumber wf.bondOrientation
      (data.incidence.connectedComponentAtomsAt Finset.univ anchor) at cycle
    rw [q129_whole_component_atoms_at_line data wf anchor.val line onLine] at cycle
    exact rank ▸ cycle
  · intro positive
    obtain ⟨atom, _, onLine⟩ := q129_line_graph_positive_meets_line data wf line positive
    refine ⟨⟨atom, Finset.mem_univ _⟩, onLine, ?_⟩
    change 0 < data.incidence.recollisionNumber wf.bondOrientation
      (data.incidence.connectedComponentAtomsAt Finset.univ ⟨atom, Finset.mem_univ _⟩)
    rw [q129_whole_component_atoms_at_line data wf atom line onLine]
    change 0 < data.incidence.moleculeComponentRecollisionNumber wf.bondOrientation
      (data.incidence.moleculeComponentOfLine wf.lineEndWellFormed line)
    rw [rank]
    exact positive

end Boltzmann.HardSphere
