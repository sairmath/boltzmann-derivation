module

public import Boltzmann.HardSphere.ExactPenroseEquation510CanonicalPairEdgeDocking
public import Boltzmann.HardSphere.ExactPenroseEquation510JoinedPairPresentationDichotomy
public import Boltzmann.HardSphere.ExactPenroseEquation510PairSwapDocking

/-!
# Canonical swapped joined-pair docking

In the swapped branch of the transported joined-pair presentation dichotomy,
the source first cluster edge corresponds to the target second endpoint and
the source second cluster edge corresponds to the target first endpoint.
Canonical cluster docking supplies both crossed molecule isomorphisms and
their particle-set and label laws, while canonical raw-edge transport supplies
the crossed presented-edge laws from the realization certificates already
stored in the carrier presentations.

The two endpoint equalities consumed here are pointwise facts of the swapped
case of the dichotomy.  They are not assumed globally for all canonical
presentations and are not an additional premise of the paper.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {N ell : ℕ}

/-- Transport one canonically presented raw edge after rewriting its target
cluster-owned endpoint along a branch equality. -/
private theorem canonicalSwappedPresentedRawEdge_eq
    {globalDeletion : ∀ M : Definition57OneLayerMolecule ell,
      AllODeletedCMolecule M.molecule.data}
    (labelBounds : ∀ (M : Definition57OneLayerMolecule ell)
      (line : M.molecule.data.incidence.Line),
      M.molecule.labels line ∈ Finset.Icc 1 N)
    (labelInjective : ∀ M : Definition57OneLayerMolecule ell,
      Function.Injective M.molecule.labels)
    {source target : Definition57OneLayerMolecule ell}
    {relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule}
    (witness : Definition57ExactCanonicalDockingWitness globalDeletion
      relabeling)
    (sourceEndpoint : Definition57ExactClusterEdge source)
    (targetEndpoint : Definition57ExactClusterEdge target)
    (endpoint_eq : targetEndpoint =
      definition57ExactClusterEdgeEquiv relabeling.dataIso.incidenceIso
        sourceEndpoint)
    (hcluster :
      definition57ExactEquation510UniformClusterEquiv relabeling
          sourceEndpoint.1 = targetEndpoint.1)
    (sourceEdge : (definition57ExactClusterReconstructionData source
      (globalDeletion source) sourceEndpoint.1).incidence.Edge)
    (targetEdge : (definition57ExactClusterReconstructionData target
      (globalDeletion target) targetEndpoint.1).incidence.Edge)
    (hsource :
      definition57ExactClusterReconstructionDeletedEdgeEquiv source
          (globalDeletion source) sourceEndpoint.1
          ((definition57ExactClusterReconstructionData source
            (globalDeletion source)
            sourceEndpoint.1).incidence.maximalOvSegmentOf sourceEdge) =
        sourceEndpoint.2)
    (htarget :
      definition57ExactClusterReconstructionDeletedEdgeEquiv target
          (globalDeletion target) targetEndpoint.1
          ((definition57ExactClusterReconstructionData target
            (globalDeletion target)
            targetEndpoint.1).incidence.maximalOvSegmentOf targetEdge) =
        targetEndpoint.2) :
    targetEdge =
      (((witness.clusterMoleculeDocking labelBounds labelInjective
        sourceEndpoint.1).isoToTarget targetEndpoint.1
          hcluster).incidenceIso.edgeEquiv sourceEdge) := by
  rcases sourceEndpoint with ⟨sourceCluster, sourceDeletedEdge⟩
  change targetEndpoint =
    ⟨relabeling.dataIso.incidenceIso.deletedClusterEquiv sourceCluster,
      definition57ExactClusterDeletedEdgeEquiv
        relabeling.dataIso.incidenceIso sourceCluster sourceDeletedEdge⟩ at endpoint_eq
  subst targetEndpoint
  have hcluster_eq : hcluster = rfl := Subsingleton.elim _ _
  rw [hcluster_eq]
  have hraw := witness.reconstructionRawEdge_eq sourceCluster
    sourceDeletedEdge sourceEdge targetEdge hsource htarget
  convert hraw using 1 <;> rfl

set_option maxHeartbeats 1000000 in
/-- Construct canonical joined-pair docking in the swapped branch of the
presentation dichotomy.  The two crossed raw-edge laws are derived from
canonical reconstruction naturality without any additional coherence input. -/
noncomputable def definition57ExactCanonicalSwappedJoinedPairDocking
    {globalDeletion : ∀ M : Definition57OneLayerMolecule ell,
      AllODeletedCMolecule M.molecule.data}
    (labelBounds : ∀ (M : Definition57OneLayerMolecule ell)
      (line : M.molecule.data.incidence.Line),
      M.molecule.labels line ∈ Finset.Icc 1 N)
    (labelInjective : ∀ M : Definition57OneLayerMolecule ell,
      Function.Injective M.molecule.labels)
    {source target : Definition57OneLayerMolecule ell}
    {relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule}
    (witness : Definition57ExactCanonicalDockingWitness globalDeletion
      relabeling)
    (pair : Definition57ExactJoinedClusterEdgePair source)
    (first_endpoint_eq :
      ((definition57ExactCanonicalUniformCarrierBoundaryFamily_of_labels
        globalDeletion labelBounds labelInjective target).joinedPair
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso pair)).first =
        definition57ExactClusterEdgeEquiv relabeling.dataIso.incidenceIso
          ((definition57ExactCanonicalUniformCarrierBoundaryFamily_of_labels
            globalDeletion labelBounds labelInjective source).joinedPair
              pair).second)
    (second_endpoint_eq :
      ((definition57ExactCanonicalUniformCarrierBoundaryFamily_of_labels
        globalDeletion labelBounds labelInjective target).joinedPair
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso pair)).second =
        definition57ExactClusterEdgeEquiv relabeling.dataIso.incidenceIso
          ((definition57ExactCanonicalUniformCarrierBoundaryFamily_of_labels
            globalDeletion labelBounds labelInjective source).joinedPair
              pair).first) :
    Definition57ExactEquation510SwappedJoinedPairDocking
      (definition57ExactCanonicalUniformCarrierBoundaryFamily_of_labels
        globalDeletion labelBounds labelInjective)
      relabeling pair := by
  let family := definition57ExactCanonicalUniformCarrierBoundaryFamily_of_labels
    globalDeletion labelBounds labelInjective
  let sourcePresentation := (family source).joinedPair pair
  let targetPresentation := (family target).joinedPair
    (definition57ExactJoinedClusterEdgePairEquiv
      relabeling.dataIso.incidenceIso pair)
  have hsourceFirst :
      definition57ExactEquation510UniformClusterEquiv relabeling
        sourcePresentation.first.1 = targetPresentation.second.1 := by
    simpa [family, sourcePresentation, targetPresentation,
      definition57ExactEquation510UniformClusterEquiv] using
      congrArg Sigma.fst second_endpoint_eq.symm
  have hsourceSecond :
      definition57ExactEquation510UniformClusterEquiv relabeling
        sourcePresentation.second.1 = targetPresentation.first.1 := by
    simpa [family, sourcePresentation, targetPresentation,
      definition57ExactEquation510UniformClusterEquiv] using
      congrArg Sigma.fst first_endpoint_eq.symm
  let sourceFirstDocking := witness.clusterMoleculeDocking labelBounds
    labelInjective sourcePresentation.first.1
  let sourceSecondDocking := witness.clusterMoleculeDocking labelBounds
    labelInjective sourcePresentation.second.1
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
  · apply canonicalSwappedPresentedRawEdge_eq labelBounds labelInjective witness
      sourcePresentation.first targetPresentation.second second_endpoint_eq
      hsourceFirst sourcePresentation.firstEdge targetPresentation.secondEdge
    · exact sourcePresentation.firstEdge_eq
    · exact targetPresentation.secondEdge_eq
  · exact sourceSecondDocking.isoToTarget_particleSet_eq
      targetPresentation.first.1 hsourceSecond
  · exact sourceSecondDocking.isoToTarget_label_eq
      targetPresentation.first.1 hsourceSecond
  · apply canonicalSwappedPresentedRawEdge_eq labelBounds labelInjective witness
      sourcePresentation.second targetPresentation.first first_endpoint_eq
      hsourceSecond sourcePresentation.secondEdge targetPresentation.firstEdge
    · exact sourcePresentation.secondEdge_eq
    · exact targetPresentation.firstEdge_eq

end

end Boltzmann.HardSphere
