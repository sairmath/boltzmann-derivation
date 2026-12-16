module

public import Boltzmann.Estimates.Section6InitialGainImageIntegralGrouping
public import Boltzmann.Molecule.ODeletionExactLayerSeparation
public import Boltzmann.Combinatorics.FiniteMultigraphComponentRestriction

/-!
# The exact atom lower bound of the actual exceptional source

The exceptional top component contains exactly Lambda clusters. Its actual
auxiliary O-graph connects these clusters, so Lambda is at most the number
of original atoms plus one. The original non-strict error threshold is
retained; no extra atom or strengthened error condition is supplied.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6ActualErrorAtomLowerBound
open Classical Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5InitialGainErrorSourceTarget Section5InitialGainErrorWholeSum
open Section6InitialGainImageIntegralGrouping
noncomputable section

private theorem componentClusters_le_atoms_add_one (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) (component : M.data.ExactLayerComponent layer) :
    M.data.exactLayerComponentClusterNumber layer component ≤ M.data.incidence.atomCount + 1 := by
  let graph := M.data.exactLayerAuxiliaryClusterMultigraph M.wellFormed layer
  let anchor : M.data.ExactLayerLine layer := Quotient.out component
  let graphComponent := graph.componentOf (M.data.exactLayerClusterOfLine layer anchor)
  have anchorRead : M.data.exactLayerComponentOfLine layer anchor = component :=
    Quotient.out_eq component
  have belongs (cluster : ↥(M.data.exactLayerClustersInComponent layer component)) :
      graph.componentOf cluster.1 = graphComponent := by
    let line : M.data.ExactLayerLine layer := Quotient.out cluster.1
    have clusterRead : M.data.exactLayerClusterOfLine layer line = cluster.1 :=
      Quotient.out_eq cluster.1
    have owner : M.data.exactLayerClusterToComponent layer cluster.1 = component :=
      (M.data.mem_exactLayerClustersInComponent layer component cluster.1).mp cluster.2
    have lineOwner : M.data.exactLayerComponentOfLine layer line = component :=
      (M.data.exactLayerClusterToComponent_clusterOfLine layer line).symm.trans
        ((congrArg (M.data.exactLayerClusterToComponent layer) clusterRead).trans owner)
    have connected := M.data.exactSameLayerComponent_auxiliary_sameComponent
      M.wellFormed layer line anchor
      ((M.data.exactLayerComponentOfLine_eq_iff layer line anchor).mp
        (lineOwner.trans anchorRead.symm))
    exact (congrArg graph.componentOf clusterRead).symm.trans
      ((graph.componentOf_eq_iff _ _).mpr connected)
  let into : ↥(M.data.exactLayerClustersInComponent layer component) →
      graph.ComponentVertex graphComponent := fun cluster => ⟨cluster.1, belongs cluster⟩
  have into_injective : Function.Injective into := by
    intro first second equal
    exact Subtype.ext (congrArg
      (fun vertex : graph.ComponentVertex graphComponent => vertex.1) equal)
  have clusters := Fintype.card_le_of_injective into into_injective
  rw [Fintype.card_coe] at clusters
  have connectedCount := (graph.componentSubgraph graphComponent).card_vertex_le_card_edge_add_card_component
  rw [graph.card_component_componentSubgraph] at connectedCount
  let atom : graph.ComponentEdge graphComponent → M.data.incidence.Atom :=
    fun edge => edge.1.1.1
  have atom_injective : Function.Injective atom := by
    intro first second equal
    exact Subtype.ext (Subtype.ext (Subtype.ext equal))
  have atoms := Fintype.card_le_of_injective atom atom_injective
  rw [Identity.card] at atoms
  exact clusters.trans (connectedCount.trans (Nat.add_le_add_right atoms 1))

/-- The original bounded error qualification gives Lambda minus one
as an atom lower bound, equivalently Lambda at most atomCount plus one. -/
theorem boundedError_clusterCap_le_atomCount_add_one
    (parameters : MoleculeData.Definition320Parameters) (decorated : InitialGainMolecule)
    (member : decorated.ExactIsFErrorRepresentativeBounded parameters) :
    parameters.clusterCap parameters.ell ≤ decorated.molecule.data.incidence.atomCount + 1 := by
  have top : MoleculeData.ExactDefinition320TopErrorClauseA parameters decorated.molecule.data :=
    member.1.2.2.2.2.1
  obtain ⟨component, saturated, _unique⟩ := top.2
  have bound := componentClusters_le_atoms_add_one decorated.molecule
    decorated.molecule.data.layers.bounds.top component
  rw [saturated] at bound
  exact bound

/-- Apply the exact lower bound to the SAME exceptional representative
whose integral and physical profile occur in the actual Chapter 6 sum. -/
theorem errorImageProfile_clusterCap_le_atoms_add_one
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {s d : ℕ}
    (two : 2 ≤ ell.1) (hd : 2 ≤ d) (compatible : parameters.DimensionCompatible d)
    (terminalCap : s ≤ parameters.A ell.1)
    (target : ↥(identitySourceTargetImage two hd compatible terminalCap)) :
    parameters.Lambda ell.1 ≤ (errorImageProfile two hd compatible terminalCap target).1 + 1 :=
  boundedError_clusterCap_le_atomCount_add_one (parameters.fParameters ell)
    (errorSourceImageRepresentative two hd compatible terminalCap target).1
    (errorSourceImageRepresentative_spec two hd compatible terminalCap target).2.1

end
end Boltzmann.Estimates.Section6ActualErrorAtomLowerBound
