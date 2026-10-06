module

public import Boltzmann.HardSphere.Section5RestrictedActualEdges
public import Boltzmann.HardSphere.Section5TracePaperPairSupport

/-!
# Actual interactions on arbitrary canonical owned edges

The original complete edge reader and physical restricted-cluster comparison
apply to all potential pairs, including AL-prime pairs absent from the O set.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule Boltzmann.Molecule.ComponentRestrictionConstruction
open scoped NNReal
noncomputable section

variable {N ell : ℕ} (M : Definition57OneLayerMolecule ell)
  (boundary : Definition57ExactEquation510CarrierBoundary N ell M)

/-- Reconstruct the literal raw edge belonging to an arbitrary owned segment. -/
def canonicalOwnedRawEdge (endpoint : Definition57ExactClusterEdge M) :
    (boundary.clusters.molecule endpoint.1).data.incidence.Edge :=
  (boundary.clusters.realizes endpoint.1).targetEdgeEquiv.symm
    ((boundary.clusters.realizes endpoint.1).sourceDeletedEdgeTargetEquiv endpoint.2)

/-- The reconstructed edge reads back to exactly its complete owned segment. -/
theorem canonicalOwnedRawEdge_source (endpoint : Definition57ExactClusterEdge M) :
    (boundary.clusters.realizes endpoint.1).deletedEdgeEquiv
      ((boundary.clusters.molecule endpoint.1).data.incidence.maximalOvSegmentOf
        (canonicalOwnedRawEdge M boundary endpoint)) = endpoint.2 := by
  let reconstruction := boundary.clusters.realizes endpoint.1
  apply reconstruction.sourceDeletedEdgeTargetEquiv.injective
  exact (reconstruction.targetEdgeEquiv_source _).symm.trans
    (reconstruction.targetEdgeEquiv.apply_symm_apply _)

/-- Keep the molecule and its dependent raw edge together. -/
def canonicalOwnedEdgeBundle (endpoint : Definition57ExactClusterEdge M) : MoleculeEdge N ell :=
  ⟨boundary.clusters.molecule endpoint.1, canonicalOwnedRawEdge M boundary endpoint⟩

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (Lambda Gamma : ℕ) (tau : ℝ≥0) (initial : Definition51FullConfiguration d N)

/-- Actual interaction with its neutral off-component-support extension. -/
def edgeBundleInteraction (first second : MoleculeEdge N ell) : Prop :=
  ∃ disjoint : Disjoint first.1.particleSet second.1.particleSet,
    ∃ context : EdgeContext hd positive Lambda Gamma tau ⟨first.1, second.1, disjoint⟩ initial,
      EdgeInteraction context first.2 second.2

/-- Complete physical edge bundles have the same actual interaction event. -/
theorem edgeBundleInteraction_iso
    {first second first' second' : Definition53OneLayerCMolecule N ell}
    (leftIso : MoleculeDataIso first.data first'.data)
    (leftLabels : ∀ line, first'.particleLabel (leftIso.incidenceIso.lineEquiv line) = first.particleLabel line)
    (rightIso : MoleculeDataIso second.data second'.data)
    (rightLabels : ∀ line, second'.particleLabel (rightIso.incidenceIso.lineEquiv line) = second.particleLabel line)
    (left : first.data.incidence.Edge) (right : second.data.incidence.Edge) :
    edgeBundleInteraction hd positive Lambda Gamma tau initial ⟨first, left⟩ ⟨second, right⟩ ↔
      edgeBundleInteraction hd positive Lambda Gamma tau initial
        ⟨first', leftIso.incidenceIso.edgeEquiv left⟩ ⟨second', rightIso.incidenceIso.edgeEquiv right⟩ := by
  have leftSet := section5ParticleSet_eq_of_labelMap leftIso leftLabels
  have rightSet := section5ParticleSet_eq_of_labelMap rightIso rightLabels
  constructor
  · rintro ⟨disjoint, active⟩
    have disjoint' : Disjoint first'.particleSet second'.particleSet := by rwa [leftSet, rightSet]
    exact ⟨disjoint', (exists_edgeInteraction_iso_iff
      (source := ⟨first, second, disjoint⟩) (target := ⟨first', second', disjoint'⟩)
      leftIso leftLabels rightIso rightLabels left right).mp active⟩
  · rintro ⟨disjoint, active⟩
    have disjoint' : Disjoint first.particleSet second.particleSet := by rwa [← leftSet, ← rightSet]
    exact ⟨disjoint', (exists_edgeInteraction_iso_iff
      (source := ⟨first, second, disjoint'⟩) (target := ⟨first', second', disjoint⟩)
      leftIso leftLabels rightIso rightLabels left right).mpr active⟩

variable (selected : Finset M.molecule.data.incidence.MoleculeComponent)
  (globalDeletion : AllODeletedCMolecule M.molecule.data)
  (localDeletion : AllODeletedCMolecule (restrictedActualOneLayer M selected).molecule.data)
  (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)

/-- Restriction preserves actual interaction for EVERY potential owned
pair; no assertion that the pair is a selected O pair is used. -/
theorem restrictedActualOwnedPairInteraction_iff
    (first second : Definition57ExactClusterEdge (restrictedActualOneLayer M selected)) :
    let localBoundary := restrictedActualLocalBoundary M selected localDeletion bounds
    let originalBoundary := restrictedActualGlobalBoundary M globalDeletion bounds
    let embedding := definition57ExactClusterEdgeEmbeddingSelectedSource
      (source := M) (target := restrictedActualOneLayer M selected)
      (canonicalComponentRestrictionRealization M.molecule.wellFormed selected)
    edgeBundleInteraction hd positive Lambda Gamma tau initial
        (canonicalOwnedEdgeBundle (restrictedActualOneLayer M selected) localBoundary first)
        (canonicalOwnedEdgeBundle (restrictedActualOneLayer M selected) localBoundary second) ↔
      edgeBundleInteraction hd positive Lambda Gamma tau initial
        (canonicalOwnedEdgeBundle M originalBoundary (embedding first))
        (canonicalOwnedEdgeBundle M originalBoundary (embedding second)) := by
  dsimp only
  let localBoundary := restrictedActualLocalBoundary M selected localDeletion bounds
  let originalBoundary := restrictedActualGlobalBoundary M globalDeletion bounds
  let embedding := definition57ExactClusterEdgeEmbeddingSelectedSource
    (source := M) (target := restrictedActualOneLayer M selected)
    (canonicalComponentRestrictionRealization M.molecule.wellFormed selected)
  have edgeRead (endpoint : Definition57ExactClusterEdge (restrictedActualOneLayer M selected)) :
      canonicalOwnedRawEdge M originalBoundary (embedding endpoint) =
        (restrictedActualClusterDataIso M selected globalDeletion localDeletion endpoint.1).incidenceIso.edgeEquiv
          (canonicalOwnedRawEdge (restrictedActualOneLayer M selected) localBoundary endpoint) := by
    apply restrictedActualClusterDataIso_rawEdge_eq M selected globalDeletion localDeletion bounds endpoint.1
    erw [canonicalOwnedRawEdge_source (restrictedActualOneLayer M selected) localBoundary endpoint]
    exact canonicalOwnedRawEdge_source M originalBoundary (embedding endpoint)
  unfold canonicalOwnedEdgeBundle
  rw [edgeRead first, edgeRead second]
  exact edgeBundleInteraction_iso hd positive Lambda Gamma tau initial
    (first := localBoundary.clusters.molecule first.1) (second := localBoundary.clusters.molecule second.1)
    (first' := originalBoundary.clusters.molecule (embedding first).1)
    (second' := originalBoundary.clusters.molecule (embedding second).1)
    (restrictedActualClusterDataIso M selected globalDeletion localDeletion first.1)
    (restrictedActualClusterDataIso_particleLabel M selected globalDeletion localDeletion first.1 bounds)
    (restrictedActualClusterDataIso M selected globalDeletion localDeletion second.1)
    (restrictedActualClusterDataIso_particleLabel M selected globalDeletion localDeletion second.1 bounds)
    _ _

/-- A creation trace reads the entire canonical edge bundle as the
original base component and original raw edge. -/
theorem canonicalOwnedEdgeBundle_creationTrace
    (base : Definition55FullOneLayerCMolecule N ell)
    {G : Finset (Definition510PossibleOverlap base)} {schedule : Definition510OverlapSchedule base G}
    (trace : Definition510CreationTrace base G schedule M.molecule)
    (endpoint : Definition57ExactClusterEdge M) :
    canonicalOwnedEdgeBundle M (definition510CreationTrace_carrierBoundary M trace) endpoint =
      ⟨componentMolecule base (creationTrace_clusterEdgeBase base M trace endpoint),
        componentEdge base (creationTrace_clusterEdgeBase base M trace endpoint)⟩ := by
  have read := reconstruction_edgeBundle_deleted base M trace endpoint.1
    (canonicalOwnedRawEdge M (definition510CreationTrace_carrierBoundary M trace) endpoint)
  rw [canonicalOwnedRawEdge_source] at read
  exact read

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
