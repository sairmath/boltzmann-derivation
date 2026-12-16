module

public import Boltzmann.HardSphere.Section5CanonicalDeletedBounds
public import Boltzmann.HardSphere.ExactPenroseEquation510ClusterReconstructionData
public import Boltzmann.Molecule.ComponentRestrictionLineGraph
public import Boltzmann.Combinatorics.FiniteMultigraphComponentRankBound

/-!
# Original exact cluster bounds on the genuine reconstructed C clusters

The canonical reconstruction is isomorphic to one literal component
subgraph of the original all-O terminal graph. Transport that component's
particle count and circuit rank, then bound every local component by the
whole reconstructed graph. Only the original exact cluster bounds are used.
No physical event, BODY witness or trajectory agreement is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological

open Classical Boltzmann.Molecule Boltzmann.Combinatorics

noncomputable section

/-- Every genuine reconstructed C cluster inherits the original particle
and integer recollision caps through its actual component-restriction maps. -/
theorem originalExactCluster_componentCaps {ell : ℕ}
    (M : Definition57OneLayerMolecule ell)
    (deleted : AllODeletedCMolecule M.molecule.data)
    (parameters : Definition57Parameters)
    (bounds : Definition57ExactEveryClusterWithinBounds parameters M.molecule)
    (cluster : Definition57ExactCluster M.molecule) :
    ((definition57ExactClusterReconstructionData M deleted cluster).incidence.lineCollisionGraph
      (definition57ExactClusterReconstructionData_wellFormed M deleted cluster).atomsHaveTwoBottomPorts).Section4ComponentCaps
      parameters.Lambda parameters.Gamma := by
  let localData := definition57ExactClusterReconstructionData M deleted cluster
  let restriction := definition57ExactClusterReconstructionData_realization M deleted cluster
  let graph := localData.incidence.lineCollisionGraph restriction.targetWellFormed.atomsHaveTwoBottomPorts
  let terminalGraph := deleted.target.incidence.lineCollisionGraph
    restriction.sourceWellFormed.atomsHaveTwoBottomPorts
  let selected : terminalGraph.Component :=
    deleted.target.incidence.lineCollisionComponentOfMoleculeComponent
      restriction.sourceWellFormed.atomsHaveTwoBottomPorts
      (definition57ExactClusterTargetComponent M deleted cluster)
  let iso : FiniteUndirectedMultigraphIso graph (terminalGraph.componentSubgraph selected) :=
    restriction.lineCollisionGraphIsoComponent
  have terminalCaps : terminalGraph.Section4ComponentCaps parameters.Lambda parameters.Gamma :=
    canonicalDeleted_componentCaps_of_exactBounds M deleted parameters bounds
  change graph.Section4ComponentCaps parameters.Lambda parameters.Gamma
  intro vertex
  let decoded : terminalGraph.ComponentVertex selected := iso.vertexEquiv vertex
  have inherited := terminalCaps decoded.1
  rw [decoded.2] at inherited
  have totalSize : Fintype.card localData.incidence.Line ≤ parameters.Lambda := by
    calc
      Fintype.card localData.incidence.Line =
          Fintype.card (terminalGraph.ComponentVertex selected) := Fintype.card_congr iso.vertexEquiv
      _ ≤ parameters.Lambda := inherited.1
  have totalRank : graph.circuitRank ≤ (parameters.Gamma : ℤ) := by
    calc
      graph.circuitRank = (terminalGraph.componentSubgraph selected).circuitRank := iso.circuitRank_eq
      _ ≤ (parameters.Gamma : ℤ) := inherited.2
  refine ⟨?_, ?_⟩
  · exact (Fintype.card_subtype_le
      (fun other : localData.incidence.Line => graph.componentOf other = graph.componentOf vertex)).trans totalSize
  · exact (graph.circuitRank_componentSubgraph_le (graph.componentOf vertex)).trans totalRank

end

end Boltzmann.HardSphere.Section5ActualAE.Topological
