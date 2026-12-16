module

public import Boltzmann.Estimates.Prop129ClosedPrefixLineGraph
public import Boltzmann.Estimates.Prop129PrefixBondGraph
public import Boltzmann.Estimates.Prop129BondComponentCycles

/-!
# Original closed-prefix cycles are actual line-component cycles

Use the same actual all-line restriction for BOTH graphs: its bond graph
is the original induced regional bond graph, and its line graph is the
original regional collision graph. Transport component ranks and the
incident atom through these exact maps. Thus the conclusion uses the
original Definition 3.19 predicate on the unchanged original atom region.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Combinatorics

/-- The actual descendant-closed restriction preserves the original
regional cycle predicate, including its SAME incident line and atom. -/
theorem q129_descendant_prefix_cycle_iff (data : MoleculeData) (wf : data.WellFormed)
    (A : AtomSubmolecule data)
    (closed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ A →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ A)
    (line : data.incidence.Line) :
    (data.allLineAtomPrefixOriginalBoundsMolecule wf A closed).incidence.LineConnectedToCycleWithin
        (data.allLineAtomPrefixOriginalBoundsMolecule_wellFormed wf A closed).bondOrientation Finset.univ line ↔
      data.incidence.LineConnectedToCycleWithin wf.bondOrientation A line := by
  let restricted := data.allLineAtomPrefixOriginalBoundsMolecule wf A closed
  let restrictedWF := data.allLineAtomPrefixOriginalBoundsMolecule_wellFormed wf A closed
  let comparison : FiniteUndirectedMultigraphIso
      (restricted.incidence.inducedBondMultigraph restrictedWF.bondOrientation Finset.univ)
      (data.incidence.inducedBondMultigraph wf.bondOrientation A) :=
    (q129WholeBondGraphIso restricted.incidence restrictedWF.bondOrientation).trans
      (q129PrefixBondGraphIso data wf A).symm
  have vertex (anchor : restricted.incidence.AtomIn Finset.univ) :
      comparison.vertexEquiv anchor = (data.allLineAtomPrefixAtomEquivIdentity A).symm anchor.val := rfl
  rw [q129_line_cycle_iff_bond_component_rank, q129_line_cycle_iff_bond_component_rank]
  constructor
  · rintro ⟨anchor, onLine, positive⟩
    have incidence := data.allLineAtomPrefixRawIncidence_atomOnLine_naming_iff A
      ((data.allLineAtomPrefixAtomEquivIdentity A).symm anchor.val) line
    rw [Equiv.apply_symm_apply] at incidence
    refine ⟨(data.allLineAtomPrefixAtomEquivIdentity A).symm anchor.val, incidence.mp onLine, ?_⟩
    have rank := comparison.componentSubgraph_circuitRank_eq
      ((restricted.incidence.inducedBondMultigraph restrictedWF.bondOrientation Finset.univ).componentOf anchor)
    rw [comparison.componentEquiv_componentOf, vertex] at rank
    exact rank ▸ positive
  · rintro ⟨anchor, onLine, positive⟩
    let named : restricted.incidence.AtomIn Finset.univ :=
      ⟨data.allLineAtomPrefixAtomEquivIdentity A anchor, Finset.mem_univ _⟩
    refine ⟨named, (data.allLineAtomPrefixRawIncidence_atomOnLine_naming_iff A anchor line).mpr onLine, ?_⟩
    have rank := comparison.componentSubgraph_circuitRank_eq
      ((restricted.incidence.inducedBondMultigraph restrictedWF.bondOrientation Finset.univ).componentOf named)
    have decoded : comparison.vertexEquiv named = anchor := by
      change (data.allLineAtomPrefixAtomEquivIdentity A).symm
        (data.allLineAtomPrefixAtomEquivIdentity A anchor) = anchor
      exact (data.allLineAtomPrefixAtomEquivIdentity A).symm_apply_apply anchor
    rw [comparison.componentEquiv_componentOf, decoded] at rank
    exact rank.symm ▸ positive

/-- On any actual descendant-closed original region, the original line
cycle predicate equals positive rank of that SAME regional line component. -/
theorem q129_descendant_region_line_cycle_iff (data : MoleculeData) (wf : data.WellFormed)
    (A : AtomSubmolecule data)
    (closed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ A →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ A)
    (line : data.incidence.Line) :
    data.incidence.LineConnectedToCycleWithin wf.bondOrientation A line ↔
      0 < (((data.incidence.lineCollisionGraph wf.atomsHaveTwoBottomPorts).edgeSubgraph A).componentSubgraph
        (((data.incidence.lineCollisionGraph wf.atomsHaveTwoBottomPorts).edgeSubgraph A).componentOf line)).circuitRank := by
  have whole := q129_whole_line_cycle_iff
    (data.allLineAtomPrefixOriginalBoundsMolecule wf A closed)
    (data.allLineAtomPrefixOriginalBoundsMolecule_wellFormed wf A closed) line
  have combined := (q129_descendant_prefix_cycle_iff data wf A closed line).symm.trans whole
  rw [q129_descendant_prefix_line_rank data wf A closed line] at combined
  exact combined

/-- The original physical closed prefix, including the actual top layer,
has precisely the cycle condition needed by Proposition 10.4(9). -/
theorem q129_closed_prefix_line_cycle_iff (data : MoleculeData) (wf : data.WellFormed)
    (upper : AtomLayer data.layers.bounds) (line : data.incidence.Line) :
    data.incidence.LineConnectedToCycleWithin wf.bondOrientation
        (data.layers.regularClosedPrefixAtoms upper) line ↔
      0 < (((data.incidence.lineCollisionGraph wf.atomsHaveTwoBottomPorts).edgeSubgraph
        (data.layers.regularClosedPrefixAtoms upper)).componentSubgraph
          (((data.incidence.lineCollisionGraph wf.atomsHaveTwoBottomPorts).edgeSubgraph
            (data.layers.regularClosedPrefixAtoms upper)).componentOf line)).circuitRank :=
  q129_descendant_region_line_cycle_iff data wf _
    (q129_closed_prefix_descendant_closed data wf upper) line

end Boltzmann.HardSphere
