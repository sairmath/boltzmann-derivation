module

public import Boltzmann.HardSphere.ExactPenroseEquation510CanonicalDockingWitnessAtNaturality

/-!
# Canonical bounded oriented docking for equation (5.10)

The fixed-`N` bounded carrier family selects one all-O deletion only for each
molecule whose labels lie in the paper's ambient range.  Endpoint-local
normal-form witnesses provide reconstruction naturality without extending
those choices to the obsolete all-molecule domain.

This module builds aligned and swapped joined-pair docking from that endpoint
naturality, splits the exact presentation dichotomy to obtain oriented docking,
and packages bounded cluster and oriented-pair docking families.  The final
theorem derives bounded permuted ambient coherence from partial-dynamics
covariance and the local governing-value boundary.  It assumes neither global
rule equivariance nor any event-equivalence or coherence conclusion.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

/-- Transport one canonically presented raw edge after rewriting its target
cluster-owned endpoint along the selected presentation branch. -/
private theorem canonicalPresentedRawEdge_eq_at
    {N ell : ℕ}
    {source target : Definition57OneLayerMolecule ell}
    {sourceDeletion : AllODeletedCMolecule source.molecule.data}
    {targetDeletion : AllODeletedCMolecule target.molecule.data}
    (sourceLabelBounds : ∀ line : source.molecule.data.incidence.Line,
      source.molecule.labels line ∈ Finset.Icc 1 N)
    (targetLabelBounds : ∀ line : target.molecule.data.incidence.Line,
      target.molecule.labels line ∈ Finset.Icc 1 N)
    (sourceLabelInjective : Function.Injective source.molecule.labels)
    (targetLabelInjective : Function.Injective target.molecule.labels)
    {relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule}
    (witness : Definition57ExactCanonicalDockingWitnessAt
      sourceDeletion targetDeletion relabeling)
    (sourceEndpoint : Definition57ExactClusterEdge source)
    (targetEndpoint : Definition57ExactClusterEdge target)
    (endpoint_eq : targetEndpoint =
      definition57ExactClusterEdgeEquiv relabeling.dataIso.incidenceIso
        sourceEndpoint)
    (hcluster :
      definition57ExactEquation510UniformClusterEquiv relabeling
          sourceEndpoint.1 = targetEndpoint.1)
    (sourceEdge : (definition57ExactClusterReconstructionData source
      sourceDeletion sourceEndpoint.1).incidence.Edge)
    (targetEdge : (definition57ExactClusterReconstructionData target
      targetDeletion targetEndpoint.1).incidence.Edge)
    (hsource :
      definition57ExactClusterReconstructionDeletedEdgeEquiv source
          sourceDeletion sourceEndpoint.1
          ((definition57ExactClusterReconstructionData source
            sourceDeletion
            sourceEndpoint.1).incidence.maximalOvSegmentOf sourceEdge) =
        sourceEndpoint.2)
    (htarget :
      definition57ExactClusterReconstructionDeletedEdgeEquiv target
          targetDeletion targetEndpoint.1
          ((definition57ExactClusterReconstructionData target
            targetDeletion
            targetEndpoint.1).incidence.maximalOvSegmentOf targetEdge) =
        targetEndpoint.2) :
    targetEdge =
      (((witness.clusterMoleculeDockingAt sourceLabelBounds targetLabelBounds
        sourceLabelInjective targetLabelInjective
        sourceEndpoint.1).isoToTarget targetEndpoint.1
          hcluster).incidenceIso.edgeEquiv sourceEdge) := by
  rcases sourceEndpoint with ⟨sourceCluster, sourceDeletedEdge⟩
  change targetEndpoint =
    ⟨relabeling.dataIso.incidenceIso.deletedClusterEquiv sourceCluster,
      definition57ExactClusterDeletedEdgeEquiv
        relabeling.dataIso.incidenceIso sourceCluster sourceDeletedEdge⟩
    at endpoint_eq
  subst targetEndpoint
  have hcluster_eq : hcluster = rfl := Subsingleton.elim _ _
  rw [hcluster_eq]
  have hraw := witness.reconstructionRawEdge_eq sourceCluster
    sourceDeletedEdge sourceEdge targetEdge hsource htarget
  convert hraw using 1 <;> rfl

set_option maxHeartbeats 1000000 in
/-- Construct endpoint-local canonical joined-pair docking in the aligned
branch of the transported presentation dichotomy. -/
noncomputable def definition57ExactCanonicalAlignedJoinedPairDockingAt
    {N ell : ℕ}
    {source target : Definition57OneLayerMolecule ell}
    {sourceDeletion : AllODeletedCMolecule source.molecule.data}
    {targetDeletion : AllODeletedCMolecule target.molecule.data}
    (sourceLabelBounds : ∀ line : source.molecule.data.incidence.Line,
      source.molecule.labels line ∈ Finset.Icc 1 N)
    (targetLabelBounds : ∀ line : target.molecule.data.incidence.Line,
      target.molecule.labels line ∈ Finset.Icc 1 N)
    (sourceLabelInjective : Function.Injective source.molecule.labels)
    (targetLabelInjective : Function.Injective target.molecule.labels)
    {relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule}
    (witness : Definition57ExactCanonicalDockingWitnessAt
      sourceDeletion targetDeletion relabeling)
    (pair : Definition57ExactJoinedClusterEdgePair source)
    (first_endpoint_eq :
      ((definition57ExactCanonicalCarrierBoundary_of_labels target
        targetDeletion targetLabelBounds targetLabelInjective).joinedPair
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso pair)).first =
        definition57ExactClusterEdgeEquiv relabeling.dataIso.incidenceIso
          ((definition57ExactCanonicalCarrierBoundary_of_labels source
            sourceDeletion sourceLabelBounds sourceLabelInjective).joinedPair
              pair).first)
    (second_endpoint_eq :
      ((definition57ExactCanonicalCarrierBoundary_of_labels target
        targetDeletion targetLabelBounds targetLabelInjective).joinedPair
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso pair)).second =
        definition57ExactClusterEdgeEquiv relabeling.dataIso.incidenceIso
          ((definition57ExactCanonicalCarrierBoundary_of_labels source
            sourceDeletion sourceLabelBounds sourceLabelInjective).joinedPair
              pair).second) :
    Definition57ExactEquation510JoinedPairDockingAt
      (definition57ExactCanonicalCarrierBoundary_of_labels source
        sourceDeletion sourceLabelBounds sourceLabelInjective)
      (definition57ExactCanonicalCarrierBoundary_of_labels target
        targetDeletion targetLabelBounds targetLabelInjective)
      relabeling pair := by
  let sourceBoundary :=
    definition57ExactCanonicalCarrierBoundary_of_labels source
      sourceDeletion sourceLabelBounds sourceLabelInjective
  let targetBoundary :=
    definition57ExactCanonicalCarrierBoundary_of_labels target
      targetDeletion targetLabelBounds targetLabelInjective
  let sourcePresentation := sourceBoundary.joinedPair pair
  let targetPresentation := targetBoundary.joinedPair
    (definition57ExactJoinedClusterEdgePairEquiv
      relabeling.dataIso.incidenceIso pair)
  have hfirst : definition57ExactEquation510UniformClusterEquiv relabeling
      sourcePresentation.first.1 = targetPresentation.first.1 := by
    simpa [sourceBoundary, targetBoundary, sourcePresentation,
      targetPresentation, definition57ExactEquation510UniformClusterEquiv]
      using congrArg Sigma.fst first_endpoint_eq.symm
  have hsecond : definition57ExactEquation510UniformClusterEquiv relabeling
      sourcePresentation.second.1 = targetPresentation.second.1 := by
    simpa [sourceBoundary, targetBoundary, sourcePresentation,
      targetPresentation, definition57ExactEquation510UniformClusterEquiv]
      using congrArg Sigma.fst second_endpoint_eq.symm
  let firstDocking := witness.clusterMoleculeDockingAt sourceLabelBounds
    targetLabelBounds sourceLabelInjective targetLabelInjective
    sourcePresentation.first.1
  let secondDocking := witness.clusterMoleculeDockingAt sourceLabelBounds
    targetLabelBounds sourceLabelInjective targetLabelInjective
    sourcePresentation.second.1
  refine
    { firstIso := firstDocking.isoToTarget targetPresentation.first.1 hfirst
      first_particleSet_eq := ?_
      first_label_eq := ?_
      firstEdge_eq := ?_
      secondIso := secondDocking.isoToTarget targetPresentation.second.1
        hsecond
      second_particleSet_eq := ?_
      second_label_eq := ?_
      secondEdge_eq := ?_ }
  · exact firstDocking.isoToTarget_particleSet_eq
      targetPresentation.first.1 hfirst
  · exact firstDocking.isoToTarget_label_eq targetPresentation.first.1 hfirst
  · apply canonicalPresentedRawEdge_eq_at sourceLabelBounds targetLabelBounds
      sourceLabelInjective targetLabelInjective witness
      sourcePresentation.first targetPresentation.first first_endpoint_eq
      hfirst sourcePresentation.firstEdge targetPresentation.firstEdge
    · exact sourcePresentation.firstEdge_eq
    · exact targetPresentation.firstEdge_eq
  · exact secondDocking.isoToTarget_particleSet_eq
      targetPresentation.second.1 hsecond
  · exact secondDocking.isoToTarget_label_eq targetPresentation.second.1 hsecond
  · apply canonicalPresentedRawEdge_eq_at sourceLabelBounds targetLabelBounds
      sourceLabelInjective targetLabelInjective witness
      sourcePresentation.second targetPresentation.second second_endpoint_eq
      hsecond sourcePresentation.secondEdge targetPresentation.secondEdge
    · exact sourcePresentation.secondEdge_eq
    · exact targetPresentation.secondEdge_eq

set_option maxHeartbeats 1000000 in
/-- Construct endpoint-local canonical joined-pair docking in the swapped
branch, with source first mapped to target second and conversely. -/
noncomputable def definition57ExactCanonicalSwappedJoinedPairDockingAt
    {N ell : ℕ}
    {source target : Definition57OneLayerMolecule ell}
    {sourceDeletion : AllODeletedCMolecule source.molecule.data}
    {targetDeletion : AllODeletedCMolecule target.molecule.data}
    (sourceLabelBounds : ∀ line : source.molecule.data.incidence.Line,
      source.molecule.labels line ∈ Finset.Icc 1 N)
    (targetLabelBounds : ∀ line : target.molecule.data.incidence.Line,
      target.molecule.labels line ∈ Finset.Icc 1 N)
    (sourceLabelInjective : Function.Injective source.molecule.labels)
    (targetLabelInjective : Function.Injective target.molecule.labels)
    {relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule}
    (witness : Definition57ExactCanonicalDockingWitnessAt
      sourceDeletion targetDeletion relabeling)
    (pair : Definition57ExactJoinedClusterEdgePair source)
    (first_endpoint_eq :
      ((definition57ExactCanonicalCarrierBoundary_of_labels target
        targetDeletion targetLabelBounds targetLabelInjective).joinedPair
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso pair)).first =
        definition57ExactClusterEdgeEquiv relabeling.dataIso.incidenceIso
          ((definition57ExactCanonicalCarrierBoundary_of_labels source
            sourceDeletion sourceLabelBounds sourceLabelInjective).joinedPair
              pair).second)
    (second_endpoint_eq :
      ((definition57ExactCanonicalCarrierBoundary_of_labels target
        targetDeletion targetLabelBounds targetLabelInjective).joinedPair
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso pair)).second =
        definition57ExactClusterEdgeEquiv relabeling.dataIso.incidenceIso
          ((definition57ExactCanonicalCarrierBoundary_of_labels source
            sourceDeletion sourceLabelBounds sourceLabelInjective).joinedPair
              pair).first) :
    Definition57ExactEquation510SwappedJoinedPairDockingAt
      (definition57ExactCanonicalCarrierBoundary_of_labels source
        sourceDeletion sourceLabelBounds sourceLabelInjective)
      (definition57ExactCanonicalCarrierBoundary_of_labels target
        targetDeletion targetLabelBounds targetLabelInjective)
      relabeling pair := by
  let sourceBoundary :=
    definition57ExactCanonicalCarrierBoundary_of_labels source
      sourceDeletion sourceLabelBounds sourceLabelInjective
  let targetBoundary :=
    definition57ExactCanonicalCarrierBoundary_of_labels target
      targetDeletion targetLabelBounds targetLabelInjective
  let sourcePresentation := sourceBoundary.joinedPair pair
  let targetPresentation := targetBoundary.joinedPair
    (definition57ExactJoinedClusterEdgePairEquiv
      relabeling.dataIso.incidenceIso pair)
  have hsourceFirst :
      definition57ExactEquation510UniformClusterEquiv relabeling
        sourcePresentation.first.1 = targetPresentation.second.1 := by
    simpa [sourceBoundary, targetBoundary, sourcePresentation,
      targetPresentation, definition57ExactEquation510UniformClusterEquiv]
      using congrArg Sigma.fst second_endpoint_eq.symm
  have hsourceSecond :
      definition57ExactEquation510UniformClusterEquiv relabeling
        sourcePresentation.second.1 = targetPresentation.first.1 := by
    simpa [sourceBoundary, targetBoundary, sourcePresentation,
      targetPresentation, definition57ExactEquation510UniformClusterEquiv]
      using congrArg Sigma.fst first_endpoint_eq.symm
  let sourceFirstDocking := witness.clusterMoleculeDockingAt sourceLabelBounds
    targetLabelBounds sourceLabelInjective targetLabelInjective
    sourcePresentation.first.1
  let sourceSecondDocking := witness.clusterMoleculeDockingAt sourceLabelBounds
    targetLabelBounds sourceLabelInjective targetLabelInjective
    sourcePresentation.second.1
  refine
    { sourceFirstIso := sourceFirstDocking.isoToTarget
        targetPresentation.second.1 hsourceFirst
      sourceFirst_particleSet_eq := ?_
      sourceFirst_label_eq := ?_
      sourceFirstEdge_eq := ?_
      sourceSecondIso := sourceSecondDocking.isoToTarget
        targetPresentation.first.1 hsourceSecond
      sourceSecond_particleSet_eq := ?_
      sourceSecond_label_eq := ?_
      sourceSecondEdge_eq := ?_ }
  · exact sourceFirstDocking.isoToTarget_particleSet_eq
      targetPresentation.second.1 hsourceFirst
  · exact sourceFirstDocking.isoToTarget_label_eq
      targetPresentation.second.1 hsourceFirst
  · apply canonicalPresentedRawEdge_eq_at sourceLabelBounds targetLabelBounds
      sourceLabelInjective targetLabelInjective witness
      sourcePresentation.first targetPresentation.second second_endpoint_eq
      hsourceFirst sourcePresentation.firstEdge targetPresentation.secondEdge
    · exact sourcePresentation.firstEdge_eq
    · exact targetPresentation.secondEdge_eq
  · exact sourceSecondDocking.isoToTarget_particleSet_eq
      targetPresentation.first.1 hsourceSecond
  · exact sourceSecondDocking.isoToTarget_label_eq
      targetPresentation.first.1 hsourceSecond
  · apply canonicalPresentedRawEdge_eq_at sourceLabelBounds targetLabelBounds
      sourceLabelInjective targetLabelInjective witness
      sourcePresentation.second targetPresentation.first first_endpoint_eq
      hsourceSecond sourcePresentation.secondEdge targetPresentation.firstEdge
    · exact sourcePresentation.secondEdge_eq
    · exact targetPresentation.firstEdge_eq

set_option maxHeartbeats 1000000 in
/-- Split the exact aligned-or-swapped presentation dichotomy to construct
canonical oriented docking at two explicit endpoint boundaries. -/
noncomputable def definition57ExactCanonicalOrientedJoinedPairDockingAt
    {N ell : ℕ}
    {source target : Definition57OneLayerMolecule ell}
    {sourceDeletion : AllODeletedCMolecule source.molecule.data}
    {targetDeletion : AllODeletedCMolecule target.molecule.data}
    (sourceLabelBounds : ∀ line : source.molecule.data.incidence.Line,
      source.molecule.labels line ∈ Finset.Icc 1 N)
    (targetLabelBounds : ∀ line : target.molecule.data.incidence.Line,
      target.molecule.labels line ∈ Finset.Icc 1 N)
    (sourceLabelInjective : Function.Injective source.molecule.labels)
    (targetLabelInjective : Function.Injective target.molecule.labels)
    {relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule}
    (witness : Definition57ExactCanonicalDockingWitnessAt
      sourceDeletion targetDeletion relabeling)
    (pair : Definition57ExactJoinedClusterEdgePair source) :
    Definition57ExactEquation510OrientedJoinedPairDockingAt
      (definition57ExactCanonicalCarrierBoundary_of_labels source
        sourceDeletion sourceLabelBounds sourceLabelInjective)
      (definition57ExactCanonicalCarrierBoundary_of_labels target
        targetDeletion targetLabelBounds targetLabelInjective)
      relabeling pair :=
  Classical.choice (by
    rcases definition57ExactJoinedPairPresentation_aligned_or_swapped_at
        (definition57ExactCanonicalCarrierBoundary_of_labels source
          sourceDeletion sourceLabelBounds sourceLabelInjective)
        (definition57ExactCanonicalCarrierBoundary_of_labels target
          targetDeletion targetLabelBounds targetLabelInjective)
        relabeling pair with aligned | swapped
    · exact ⟨.aligned
        (definition57ExactCanonicalAlignedJoinedPairDockingAt
          sourceLabelBounds targetLabelBounds sourceLabelInjective
          targetLabelInjective witness pair aligned.1 aligned.2)⟩
    · exact ⟨.swapped
        (definition57ExactCanonicalSwappedJoinedPairDockingAt
          sourceLabelBounds targetLabelBounds sourceLabelInjective
          targetLabelInjective witness pair swapped.1 swapped.2)⟩)

/-- The pointwise label bound stored by a fixed-`N` bounded one-layer
molecule. -/
theorem definition57BoundedOneLayerMolecule_labelBounds
    {N ell : ℕ} (M : Definition57BoundedOneLayerMolecule N ell) :
    ∀ line : M.1.molecule.data.incidence.Line,
      M.1.molecule.labels line ∈ Finset.Icc 1 N :=
  (definition57LabelsInAmbientRange_iff_pointwise M.1).1 M.2

set_option maxHeartbeats 1000000 in
/-- Canonical endpoint-local cluster docking for every bounded relabeling and
source cluster, from a bounded deletion family and endpoint witnesses. -/
noncomputable def definition57ExactCanonicalBoundedClusterMoleculeDockingFamily
    {N ell : ℕ}
    (globalDeletion : ∀ M : Definition57BoundedOneLayerMolecule N ell,
      AllODeletedCMolecule M.1.molecule.data)
    (witness : ∀
      (source target : Definition57BoundedOneLayerMolecule N ell)
      (relabeling : Definition57BoundedOrderPreservingNonrootRelabeling
        source target),
      Definition57ExactCanonicalDockingWitnessAt
        (globalDeletion source) (globalDeletion target) relabeling) :
    ∀ {source target : Definition57BoundedOneLayerMolecule N ell}
      (relabeling : Definition57BoundedOrderPreservingNonrootRelabeling
        source target)
      (cluster : Definition57ExactCluster source.1.molecule),
      Definition57ExactEquation510ClusterMoleculeDockingAt
        (definition57ExactCanonicalBoundedUniformCarrierBoundaryFamily
          globalDeletion source)
        (definition57ExactCanonicalBoundedUniformCarrierBoundaryFamily
          globalDeletion target)
        relabeling cluster :=
  fun {source} {target} relabeling cluster =>
    (witness source target relabeling).clusterMoleculeDockingAt
      (definition57BoundedOneLayerMolecule_labelBounds source)
      (definition57BoundedOneLayerMolecule_labelBounds target)
      source.1.molecule.labels.injective target.1.molecule.labels.injective
      cluster

set_option maxHeartbeats 1000000 in
/-- Canonical endpoint-local oriented joined-pair docking for every bounded
relabeling and source pair. -/
noncomputable def
    definition57ExactCanonicalBoundedOrientedJoinedPairDockingFamily
    {N ell : ℕ}
    (globalDeletion : ∀ M : Definition57BoundedOneLayerMolecule N ell,
      AllODeletedCMolecule M.1.molecule.data)
    (witness : ∀
      (source target : Definition57BoundedOneLayerMolecule N ell)
      (relabeling : Definition57BoundedOrderPreservingNonrootRelabeling
        source target),
      Definition57ExactCanonicalDockingWitnessAt
        (globalDeletion source) (globalDeletion target) relabeling) :
    ∀ {source target : Definition57BoundedOneLayerMolecule N ell}
      (relabeling : Definition57BoundedOrderPreservingNonrootRelabeling
        source target)
      (pair : Definition57ExactJoinedClusterEdgePair source.1),
      Definition57ExactEquation510OrientedJoinedPairDockingAt
        (definition57ExactCanonicalBoundedUniformCarrierBoundaryFamily
          globalDeletion source)
        (definition57ExactCanonicalBoundedUniformCarrierBoundaryFamily
          globalDeletion target)
        relabeling pair :=
  fun {source} {target} relabeling pair =>
    definition57ExactCanonicalOrientedJoinedPairDockingAt
      (definition57BoundedOneLayerMolecule_labelBounds source)
      (definition57BoundedOneLayerMolecule_labelBounds target)
      source.1.molecule.labels.injective target.1.molecule.labels.injective
      (witness source target relabeling) pair

set_option maxHeartbeats 1000000 in
/-- Bounded permuted ambient coherence of the canonical carrier family.
Partial-dynamics covariance and the endpoint-local governing-value boundary
are the only dynamical premises. -/
theorem definition57ExactCanonicalBoundedPermutedAmbientCoherenceBoundary
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    (globalDeletion : ∀ M : Definition57BoundedOneLayerMolecule N ell,
      AllODeletedCMolecule M.1.molecule.data)
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (localGoverning : Definition57ExactEquation510LocalGoverningEquivariance
      (ell := ell) truncated hcovariant)
    (witness : ∀
      (source target : Definition57BoundedOneLayerMolecule N ell)
      (relabeling : Definition57BoundedOrderPreservingNonrootRelabeling
        source target),
      Definition57ExactCanonicalDockingWitnessAt
        (globalDeletion source) (globalDeletion target) relabeling) :
    Definition57ExactEquation510BoundedPermutedAmbientCoherenceBoundary
      truncated
      (definition57ExactCanonicalBoundedUniformCarrierBoundaryFamily
        globalDeletion) :=
  Definition57ExactEquation510BoundedPermutedAmbientCoherenceBoundary.of_orientedDockingAt
    hcovariant localGoverning
    (definition57ExactCanonicalBoundedClusterMoleculeDockingFamily
      globalDeletion witness)
    (definition57ExactCanonicalBoundedOrientedJoinedPairDockingFamily
      globalDeletion witness)

end

end Boltzmann.HardSphere
