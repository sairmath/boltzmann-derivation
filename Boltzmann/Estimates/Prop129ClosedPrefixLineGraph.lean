module

public import Boltzmann.Estimates.Prop129ActualLineGraphConnections
public import Boltzmann.Molecule.AllLineAtomPrefixOriginalBoundsMolecule
public import Boltzmann.Molecule.Section10.RegularClosedPrefixPaths
public import Boltzmann.Combinatorics.MultigraphIsoComponentSubgraphs

/-!
# The literal line graph of an actual closed-prefix restriction

Physical closed prefixes are descendant closed by the original parent
layer order. The existing actual all-line prefix therefore has its full
well-formedness certificate, including every original empty line. Its
collision graph is exactly the original region's edge subgraph, through
the literal atom naming and the identity on original particle lines.
This restriction is a proof carrier only; no physical molecule, history,
layer interval or source budget is replaced in the final region reader.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Combinatorics

/-- Every actual original physical closed prefix is descendant closed;
same-layer parent chains are included by the non-strict layer condition. -/
theorem q129_closed_prefix_descendant_closed (data : MoleculeData) (wf : data.WellFormed)
    (upper : AtomLayer data.layers.bounds) {ancestor descendant : data.incidence.Atom}
    (inside : ancestor ∈ data.layers.regularClosedPrefixAtoms upper)
    (below : data.incidence.IsDescendant descendant ancestor) :
    descendant ∈ data.layers.regularClosedPrefixAtoms upper := by
  rcases (data.incidence.isDescendant_iff_eq_or_precedes descendant ancestor).mp below with same | strict
  · exact same.symm ▸ inside
  · exact (data.layers.mem_regularClosedPrefixAtoms upper descendant).mpr
      ((wf.layerWellFormed.atomLayer_le_of_precedes strict).trans
        ((data.layers.mem_regularClosedPrefixAtoms upper ancestor).mp inside))

/-- The existing genuine all-line restriction has exactly the original
region's collision graph, retaining every original line vertex. -/
noncomputable def q129DescendantPrefixLineGraphIso (data : MoleculeData) (wf : data.WellFormed)
    (A : AtomSubmolecule data)
    (closed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ A →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ A) :
    FiniteUndirectedMultigraphIso
      ((data.allLineAtomPrefixOriginalBoundsMolecule wf A closed).incidence.lineCollisionGraph
        (data.allLineAtomPrefixOriginalBoundsMolecule_wellFormed wf A closed).atomsHaveTwoBottomPorts)
      ((data.incidence.lineCollisionGraph wf.atomsHaveTwoBottomPorts).edgeSubgraph A) where
  vertexEquiv := Equiv.refl _
  edgeEquiv := (data.allLineAtomPrefixAtomEquivIdentity A).symm
  endpoints_map := by
    intro atom
    change (data.allLineAtomPrefixRawIncidence A).Atom at atom
    let restricted := data.allLineAtomPrefixOriginalBoundsMolecule wf A closed
    let prefixWF := data.allLineAtomPrefixOriginalBoundsMolecule_wellFormed wf A closed
    change data.incidence.lineEndpoints wf.atomsHaveTwoBottomPorts
      ((data.allLineAtomPrefixAtomEquivIdentity A).symm atom).val =
        Sym2.map id (restricted.incidence.lineEndpoints prefixWF.atomsHaveTwoBottomPorts atom)
    rw [Sym2.map_id]
    change data.incidence.lineEndpoints wf.atomsHaveTwoBottomPorts
      ((data.allLineAtomPrefixAtomEquivIdentity A).symm atom).val =
        restricted.incidence.lineEndpoints prefixWF.atomsHaveTwoBottomPorts atom
    apply Sym2.ext
    intro line
    have incidence := data.allLineAtomPrefixRawIncidence_atomOnLine_naming_iff A
      ((data.allLineAtomPrefixAtomEquivIdentity A).symm atom) line
    have reader : restricted.incidence.AtomOnLine atom line ↔
        data.incidence.AtomOnLine ((data.allLineAtomPrefixAtomEquivIdentity A).symm atom).val line := by
      change (data.allLineAtomPrefixRawIncidence A).AtomOnLine atom line ↔
        data.incidence.AtomOnLine ((data.allLineAtomPrefixAtomEquivIdentity A).symm atom).val line
      simpa only [Equiv.apply_symm_apply] using incidence
    exact (data.incidence.mem_lineEndpoints_iff_atomOnLine wf.linePathWellFormed
      wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts _ line).trans
      (reader.symm.trans (restricted.incidence.mem_lineEndpoints_iff_atomOnLine prefixWF.linePathWellFormed
        prefixWF.atomsHaveTwoTopPorts prefixWF.atomsHaveTwoBottomPorts atom line).symm)

/-- Restrict the same literal graph isomorphism to the component of a
specified original line, so rank is transported component by component. -/
theorem q129_descendant_prefix_line_rank (data : MoleculeData) (wf : data.WellFormed)
    (A : AtomSubmolecule data)
    (closed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ A →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ A)
    (line : data.incidence.Line) :
    let restricted := data.allLineAtomPrefixOriginalBoundsMolecule wf A closed
    let prefixWF := data.allLineAtomPrefixOriginalBoundsMolecule_wellFormed wf A closed
    ((restricted.incidence.lineCollisionGraph prefixWF.atomsHaveTwoBottomPorts).componentSubgraph
      ((restricted.incidence.lineCollisionGraph prefixWF.atomsHaveTwoBottomPorts).componentOf line)).circuitRank =
      (((data.incidence.lineCollisionGraph wf.atomsHaveTwoBottomPorts).edgeSubgraph A).componentSubgraph
        (((data.incidence.lineCollisionGraph wf.atomsHaveTwoBottomPorts).edgeSubgraph A).componentOf line)).circuitRank := by
  have rank := (q129DescendantPrefixLineGraphIso data wf A closed).componentSubgraph_circuitRank_eq
    (((data.allLineAtomPrefixOriginalBoundsMolecule wf A closed).incidence.lineCollisionGraph
      (data.allLineAtomPrefixOriginalBoundsMolecule_wellFormed wf A closed).atomsHaveTwoBottomPorts).componentOf line)
  rw [FiniteUndirectedMultigraphIso.componentEquiv_componentOf] at rank
  exact rank

end Boltzmann.HardSphere
