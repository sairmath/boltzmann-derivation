module

public import Boltzmann.Molecule.Cutting.ToyLayerEntryCycleOutside
public import Boltzmann.Molecule.Cutting.ToyLayerBottomCycleGraph
public import Boltzmann.Molecule.Connections

/-!
# Actual component cycles and the original line-cycle predicate

The component subgraph uses its original vertex and bond subtypes. Its
positive circuit rank transfers to the original connected-component atom
carrier by the existing forest-reflection maps. This supplies the original
Definition 3.19 predicate without defining a second cycle notion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LayerData

noncomputable section

variable {M : RawIncidence}

/-- A line meeting an actual positive-rank component satisfies the original
line-connected-to-cycle predicate on the same atom carrier. -/
theorem toy_lineConnectedToCycleWithin_of_component_pos (data : LayerData M)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom)
    {component : (M.inducedBondMultigraph orientation A).Component} {line : M.Line}
    (hmeets : data.LineMeetsToyComponent orientation A component line)
    (hpos : 0 < ((M.inducedBondMultigraph orientation A).componentSubgraph component).circuitRank) :
    M.LineConnectedToCycleWithin orientation A line := by
  classical
  obtain ⟨anchor, hanchor, hline⟩ := hmeets
  refine ⟨anchor, hline, ?_⟩
  let D := M.connectedComponentAtomsAt A anchor
  change 0 < M.recollisionNumber orientation D
  by_contra hnot
  have hzero : M.recollisionNumber orientation D = 0 :=
    le_antisymm (le_of_not_gt hnot) (M.recollisionNumber_nonneg orientation D)
  have hforest : (M.inducedBondMultigraph orientation D).IsForest := by
    apply (M.inducedBondMultigraph orientation D).circuitRank_eq_zero_iff_isForest.mp
    rw [M.inducedBondMultigraph_circuitRank_eq_recollisionNumber, hzero]
  have hcomponentForest := M.toy_component_forest_of_atoms_in_forest orientation A D
    hforest component (by
      intro atom hatom
      apply (M.mem_connectedComponentAtomsAt A anchor atom.1).mpr
      exact ⟨atom.2, (M.inducedBondMultigraph_sameComponent_iff orientation A _ _).mp
        (((M.inducedBondMultigraph orientation A).componentOf_eq_iff _ _).mp
          (hanchor.trans hatom.symm))⟩)
  have hcomponentZero :=
    ((M.inducedBondMultigraph orientation A).componentSubgraph component).circuitRank_eq_zero_iff_isForest.mpr
      hcomponentForest
  omega

/-- An original edge whose endpoints remain connected after deleting that
same identity gives the original line-cycle predicate for every line
through its first endpoint. The conclusion concerns this component only. -/
theorem toy_lineConnectedToCycleWithin_of_erase_connected (data : LayerData M)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (edge : M.BondIn orientation A) (first second : M.AtomIn A)
    (hconnects : (M.inducedBondMultigraph orientation A).Connects edge first second)
    (hpath : ((M.inducedBondMultigraph orientation A).edgeSubgraph
      (Finset.univ.erase edge)).SameComponent first second)
    (line : M.Line) (hmeets : M.AtomOnLine first.1 line) :
    M.LineConnectedToCycleWithin orientation A line := by
  classical
  exact data.toy_lineConnectedToCycleWithin_of_component_pos orientation A
    ⟨first, rfl, hmeets⟩
    ((M.inducedBondMultigraph orientation A).toy_component_circuitRank_pos_of_erase_connected
      edge first second hconnects hpath)

end
end Boltzmann.Molecule.LayerData
