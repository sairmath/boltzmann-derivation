module

public import Boltzmann.Combinatorics.MultigraphIsoComponentSubgraphs
public import Boltzmann.Molecule.ComponentRestrictionBondGraph
public import Boltzmann.Molecule.ComponentRestrictionLineGraph
public import Boltzmann.Molecule.CMoleculeCollisionLineGraph
public import Boltzmann.Molecule.ComponentRestrictionCanonicalRealization

/-!
# Complete-component recollision as actual line-component circuit rank

Locked source: arXiv:2408.07818v3, Definitions 3.1, 3.12--3.13,
Remark 3.14 and Definition 4.3, printed pages 25--29 and 35.

The equality is proved separately for EACH complete component. Its actual
canonical restriction exists by the existing construction. The restricted
bond graph is the original induced graph defining that component's rho;
the restricted line graph is the original line-component subgraph. Only
between these two actual restricted graphs is the global rank equality
applied. No inference from a summed equality or new restriction-existence
premise occurs.

For C-molecules the literal C-atom/value graph isomorphism then identifies
the collision-only component rank. Isolated atomless lines retain zero
recollision and their actual one-vertex/zero-edge line component. The
recollision number remains the original integer-valued definition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.Combinatorics

noncomputable section

namespace ComponentRestrictionRealization

/-- An actual singleton restriction supplies BOTH representation bridges
needed to identify one original component's rho with its line-graph rank. -/
theorem moleculeComponentRecollisionNumber_eq_lineCollisionComponent_circuitRank
    {source target : MoleculeData} {component : source.incidence.MoleculeComponent}
    (single : ComponentRestrictionRealization source target {component}) :
    source.incidence.moleculeComponentRecollisionNumber
        single.sourceWellFormed.bondOrientation component =
      ((source.incidence.lineCollisionGraph single.sourceWellFormed.atomsHaveTwoBottomPorts).componentSubgraph (source.incidence.lineCollisionComponentOfMoleculeComponent
          single.sourceWellFormed.atomsHaveTwoBottomPorts component)).circuitRank := by
  calc
    _ = (target.incidence.atomBondMultigraph
        single.targetWellFormed.bondOrientation).circuitRank :=
      single.atomBondMultigraph_circuitRank_eq_moleculeComponentRecollisionNumber.symm
    _ = (target.incidence.lineCollisionGraph
        single.targetWellFormed.atomsHaveTwoBottomPorts).circuitRank :=
      target.incidence.circuitRank_atomBond_eq_lineCollision_of_linePath
        single.targetWellFormed.linePathWellFormed
        single.targetWellFormed.atomsHaveTwoTopPorts
        single.targetWellFormed.atomsHaveTwoBottomPorts
    _ = _ := single.lineCollisionGraph_circuitRank_eq_component

end ComponentRestrictionRealization

/-- The canonical complete-component restriction DISCHARGES its existence:
every actual well-formed source satisfies this componentwise rho identity. -/
theorem MoleculeData.WellFormed.moleculeComponentRecollisionNumber_eq_lineCollisionComponent_circuitRank
    {source : MoleculeData} (wellFormed : source.WellFormed)
    (component : source.incidence.MoleculeComponent) :
    source.incidence.moleculeComponentRecollisionNumber wellFormed.bondOrientation component =
      ((source.incidence.lineCollisionGraph wellFormed.atomsHaveTwoBottomPorts).componentSubgraph (source.incidence.lineCollisionComponentOfMoleculeComponent
          wellFormed.atomsHaveTwoBottomPorts component)).circuitRank := by
  classical
  let restriction := ComponentRestrictionConstruction.canonicalComponentRestrictionRealization
    wellFormed {component}
  exact restriction.moleculeComponentRecollisionNumber_eq_lineCollisionComponent_circuitRank

/-- The component containing a specified ORIGINAL particle line has the
rank of the graph component containing that SAME line. -/
theorem MoleculeData.WellFormed.moleculeComponentRecollisionNumber_componentOfLine_eq_lineGraphRank
    {source : MoleculeData} (wellFormed : source.WellFormed)
    (line : source.incidence.Line) :
    source.incidence.moleculeComponentRecollisionNumber wellFormed.bondOrientation
        (source.incidence.moleculeComponentOfLine wellFormed.lineEndWellFormed line) =
      ((source.incidence.lineCollisionGraph wellFormed.atomsHaveTwoBottomPorts).componentSubgraph
        ((source.incidence.lineCollisionGraph wellFormed.atomsHaveTwoBottomPorts).componentOf line)).circuitRank := by
  have owner := (source.incidence.componentOf_eq_lineCollisionComponent_iff
    wellFormed.linePathWellFormed wellFormed.atomsHaveTwoTopPorts
    wellFormed.atomsHaveTwoBottomPorts
    (source.incidence.moleculeComponentOfLine wellFormed.lineEndWellFormed line) line).mpr rfl
  rw [owner]
  exact wellFormed.moleculeComponentRecollisionNumber_eq_lineCollisionComponent_circuitRank _

/-- For a C-molecule the SAME physical line's collision-only graph
component rank equals the original Definition-3.13 component rho.
The C-only graph equivalence is restricted to this particular component. -/
theorem MoleculeData.WellFormed.moleculeComponentRecollisionNumber_componentOfLine_eq_cCollisionGraphRank
    {source : MoleculeData} (wellFormed : source.WellFormed)
    (onlyCollision : source.IsCMolecule) (line : source.incidence.Line) :
    source.incidence.moleculeComponentRecollisionNumber wellFormed.bondOrientation
        (source.incidence.moleculeComponentOfLine wellFormed.lineEndWellFormed line) =
      ((source.incidence.cCollisionLineGraph wellFormed.atomsHaveTwoBottomPorts).componentSubgraph
        ((source.incidence.cCollisionLineGraph wellFormed.atomsHaveTwoBottomPorts).componentOf line)).circuitRank := by
  rw [wellFormed.moleculeComponentRecollisionNumber_componentOfLine_eq_lineGraphRank]
  let comparison := onlyCollision.cCollisionLineGraphIsoLineCollisionGraph
    wellFormed.atomsHaveTwoBottomPorts
  have rank := comparison.componentSubgraph_circuitRank_eq
    ((source.incidence.cCollisionLineGraph wellFormed.atomsHaveTwoBottomPorts).componentOf line)
  have fixed : comparison.componentEquiv
      ((source.incidence.cCollisionLineGraph wellFormed.atomsHaveTwoBottomPorts).componentOf line) =
      (source.incidence.lineCollisionGraph wellFormed.atomsHaveTwoBottomPorts).componentOf line := rfl
  rw [fixed] at rank
  exact rank.symm

end

end Boltzmann.Molecule
