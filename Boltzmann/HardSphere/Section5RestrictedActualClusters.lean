module

public import Boltzmann.HardSphere.AllODeletionRestrictedClusterEdgeAncestry
public import Boltzmann.HardSphere.Section5TopologicalMoleculePresentation
public import Boltzmann.HardSphere.Section5TopologicalClusterGeometricHistory
public import Boltzmann.HardSphere.ExactPenroseEquation510CanonicalCarrierBoundary

/-!
# Actual reconstructed clusters under complete-component restriction

Reuse the existing full restricted-deletion comparison and its exact raw
edge and physical label readers. This identifies the independently deleted
restricted clusters with their original ambient reconstructions, hence their
actual BODY events and subset trajectories. No total dynamics realization
or event compatibility is supplied.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule Boltzmann.Molecule.ComponentRestrictionConstruction
open scoped NNReal BigOperators
noncomputable section

variable {N ell : ℕ} (M : Definition57OneLayerMolecule ell)
  (selected : Finset M.molecule.data.incidence.MoleculeComponent)

/-- The existing literal canonical restriction in its original layer. -/
def restrictedActualOneLayer : Definition57OneLayerMolecule ell where
  molecule := canonicalComponentRestrictionLabeledMolecule M.molecule selected
  layer_positive := M.layer_positive
  lowestLayer_eq := M.lowestLayer_eq
  highestLayer_eq := M.highestLayer_eq

/-- The exact original cluster read through the existing restriction. -/
def restrictedActualCluster
    (cluster : Definition57ExactCluster (restrictedActualOneLayer M selected).molecule) :
    Definition57ExactCluster M.molecule :=
  ((canonicalComponentRestrictionRealization M.molecule.wellFormed selected).deletedClusterEquivSelectedSource cluster).1

variable (globalDeletion : AllODeletedCMolecule M.molecule.data)
  (localDeletion : AllODeletedCMolecule (restrictedActualOneLayer M selected).molecule.data)
  (cluster : Definition57ExactCluster (restrictedActualOneLayer M selected).molecule)

/-- The published full comparison between independently deleted local and
original clusters, on their literal canonical reconstruction carriers. -/
def restrictedActualClusterDataIso :
    MoleculeDataIso
      (definition57ExactClusterReconstructionData (restrictedActualOneLayer M selected) localDeletion cluster)
      (definition57ExactClusterReconstructionData M globalDeletion (restrictedActualCluster M selected cluster)) :=
  (AllODeletion.restrictedClusterPhysicalIso M.molecule globalDeletion.deletion selected
    localDeletion.deletion cluster).dataIso

variable (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)

include bounds in
/-- Bounds use the inherited original labels without renumbering particles. -/
theorem restrictedActual_labelBounds
    (line : (restrictedActualOneLayer M selected).molecule.data.incidence.Line) :
    (restrictedActualOneLayer M selected).molecule.labels line ∈ Finset.Icc 1 N :=
  bounds ((canonicalComponentRestrictionRealization M.molecule.wellFormed selected).lineEquiv.symm line).1

/-- The SAME full cluster comparison preserves every one-based physical
label, including non-root labels and isolated particle lines. -/
theorem restrictedActualClusterDataIso_particleLabel
    (line : (definition57ExactClusterReconstructionData (restrictedActualOneLayer M selected)
      localDeletion cluster).incidence.Line) :
    (definition57ExactClusterReconstructionMolecule M globalDeletion (restrictedActualCluster M selected cluster)
        bounds M.molecule.labels.injective).particleLabel
        ((restrictedActualClusterDataIso M selected globalDeletion localDeletion cluster).incidenceIso.lineEquiv line) =
      (definition57ExactClusterReconstructionMolecule (restrictedActualOneLayer M selected) localDeletion cluster
        (restrictedActual_labelBounds M selected bounds)
        (restrictedActualOneLayer M selected).molecule.labels.injective).particleLabel line := by
  apply Subtype.ext
  exact (AllODeletion.restrictedClusterPhysicalIso M.molecule globalDeletion.deletion selected
    localDeletion.deletion cluster).label_map line

/-- Every reconstructed local cluster has the SAME actual physical BODY
event as its original ambient reconstruction, pointwise for all inputs. -/
theorem restrictedActualClusterEvent_iff
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0) (initial : Definition51FullConfiguration d N) :
    actualTopologicalMoleculeEvent hd positive Lambda Gamma tau
        (definition57ExactClusterReconstructionMolecule (restrictedActualOneLayer M selected) localDeletion cluster
          (restrictedActual_labelBounds M selected bounds)
          (restrictedActualOneLayer M selected).molecule.labels.injective) initial ↔
      actualTopologicalMoleculeEvent hd positive Lambda Gamma tau
        (definition57ExactClusterReconstructionMolecule M globalDeletion (restrictedActualCluster M selected cluster)
          bounds M.molecule.labels.injective) initial :=
  actualTopologicalMoleculeEvent_physicalIso_iff hd positive Lambda Gamma tau
    (restrictedActualClusterDataIso M selected globalDeletion localDeletion cluster)
    (restrictedActualClusterDataIso_particleLabel M selected globalDeletion localDeletion cluster bounds) initial

/-- The existing raw-edge comparison reads an actual local ancestor as
its original ambient ancestor, with both complete deletions unchanged. -/
theorem restrictedActualClusterDataIso_edge_source
    (sourceEdge : (restrictedActualOneLayer M selected).molecule.data.incidence.Edge)
    (edge : (definition57ExactClusterReconstructionData (restrictedActualOneLayer M selected)
      localDeletion cluster).incidence.Edge)
    (ancestry : (definition57ExactClusterTargetEdgeEquiv (restrictedActualOneLayer M selected)
        localDeletion cluster edge).1 = definition57AllODeletionEdgeMap localDeletion.deletion sourceEdge) :
    (definition57ExactClusterTargetEdgeEquiv M globalDeletion (restrictedActualCluster M selected cluster)
        ((restrictedActualClusterDataIso M selected globalDeletion localDeletion cluster).incidenceIso.edgeEquiv edge)).1 =
      definition57AllODeletionEdgeMap globalDeletion.deletion
        ((canonicalComponentRestrictionRealization M.molecule.wellFormed selected).edgeEquiv.symm sourceEdge).1 :=
  AllODeletion.restrictedClusterPhysicalIso_edge_source_of_ancestry M.molecule globalDeletion.deletion
    selected localDeletion.deletion cluster sourceEdge edge ancestry

/-- The actual subset paths agree in their original physical line charts,
including inputs outside BODY support and all closed-window endpoints. -/
theorem restrictedActualClusterTrajectory_conjugate
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (initial : Definition51FullConfiguration d N) :
    TrajectoryConjugate
      (moleculePartialTrajectory hd positive Lambda Gamma
        (definition57ExactClusterReconstructionMolecule (restrictedActualOneLayer M selected) localDeletion cluster
          (restrictedActual_labelBounds M selected bounds)
          (restrictedActualOneLayer M selected).molecule.labels.injective) initial)
      (moleculePartialTrajectory hd positive Lambda Gamma
        (definition57ExactClusterReconstructionMolecule M globalDeletion (restrictedActualCluster M selected cluster)
          bounds M.molecule.labels.injective) initial)
      (restrictedActualClusterDataIso M selected globalDeletion localDeletion cluster).incidenceIso.lineIndexEquiv :=
  moleculePartialTrajectory_isoConjugate hd positive Lambda Gamma
    (first := definition57ExactClusterReconstructionMolecule (restrictedActualOneLayer M selected)
      localDeletion cluster (restrictedActual_labelBounds M selected bounds)
      (restrictedActualOneLayer M selected).molecule.labels.injective)
    (second := definition57ExactClusterReconstructionMolecule M globalDeletion
      (restrictedActualCluster M selected cluster) bounds M.molecule.labels.injective)
    (restrictedActualClusterDataIso M selected globalDeletion localDeletion cluster)
    (restrictedActualClusterDataIso_particleLabel M selected globalDeletion localDeletion cluster bounds) initial

/-- The complete actual local cluster factor is precisely the product over
all retained ORIGINAL clusters. Empty and atom-free clusters are included by
the existing exact restriction equivalence. -/
theorem restrictedActualClusterSupport_eq
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0) (initial : Definition51FullConfiguration d N) :
    clusterSupportIndicator (restrictedActualOneLayer M selected)
        (definition57ExactCanonicalCarrierBoundary_of_labels (restrictedActualOneLayer M selected)
          localDeletion (restrictedActual_labelBounds M selected bounds)
          (restrictedActualOneLayer M selected).molecule.labels.injective)
        hd positive Lambda Gamma tau initial =
      ∏ original : ComponentRestrictionDeletedCluster M.molecule.data selected,
        if actualTopologicalMoleculeEvent hd positive Lambda Gamma tau
          (definition57ExactClusterReconstructionMolecule M globalDeletion original.1 bounds
            M.molecule.labels.injective) initial then (1 : ℝ) else 0 := by
  unfold clusterSupportIndicator
  apply Fintype.prod_equiv
    (canonicalComponentRestrictionRealization M.molecule.wellFormed selected).deletedClusterEquivSelectedSource
  intro localCluster
  exact congrArg (fun event : Prop => if event then (1 : ℝ) else 0)
    (propext (restrictedActualClusterEvent_iff M selected globalDeletion localDeletion localCluster bounds
      hd positive Lambda Gamma tau initial))

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
