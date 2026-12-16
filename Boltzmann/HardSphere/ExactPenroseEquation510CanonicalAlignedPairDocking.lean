module

public import Boltzmann.HardSphere.ExactPenroseEquation510CanonicalPairEdgeDocking
public import Boltzmann.HardSphere.ExactPenroseEquation510JoinedPairPresentationDichotomy
public import Boltzmann.HardSphere.ExactPenroseEquation510PairDocking

/-!
# Canonical aligned joined-pair docking

In the aligned branch of the transported joined-pair presentation dichotomy,
canonical cluster docking supplies the two molecule isomorphisms and their
particle-set and label laws.  Canonical raw-edge transport then supplies both
presented-edge laws from the realization certificates already stored in the
canonical carrier presentations.

The two endpoint equalities consumed here are pointwise facts of the aligned
case of the dichotomy.  They are not assumed globally for all canonical
presentations and are not an additional premise of the paper.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {N ell : ℕ}

private theorem canonicalPresentedRawEdge_eq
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
/-- Construct canonical joined-pair docking in the aligned branch of the
presentation dichotomy.  The raw-edge laws are derived from canonical
reconstruction naturality and require no additional coherence input. -/
noncomputable def definition57ExactCanonicalAlignedJoinedPairDocking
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
              pair).first)
    (second_endpoint_eq :
      ((definition57ExactCanonicalUniformCarrierBoundaryFamily_of_labels
        globalDeletion labelBounds labelInjective target).joinedPair
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso pair)).second =
        definition57ExactClusterEdgeEquiv relabeling.dataIso.incidenceIso
          ((definition57ExactCanonicalUniformCarrierBoundaryFamily_of_labels
            globalDeletion labelBounds labelInjective source).joinedPair
              pair).second) :
    Definition57ExactEquation510JoinedPairDocking
      (definition57ExactCanonicalUniformCarrierBoundaryFamily_of_labels
        globalDeletion labelBounds labelInjective)
      relabeling pair := by
  let family := definition57ExactCanonicalUniformCarrierBoundaryFamily_of_labels
    globalDeletion labelBounds labelInjective
  let sourcePresentation := (family source).joinedPair pair
  let targetPresentation := (family target).joinedPair
    (definition57ExactJoinedClusterEdgePairEquiv
      relabeling.dataIso.incidenceIso pair)
  have hfirst : definition57ExactEquation510UniformClusterEquiv relabeling
      sourcePresentation.first.1 = targetPresentation.first.1 := by
    simpa [family, sourcePresentation, targetPresentation,
      definition57ExactEquation510UniformClusterEquiv] using
      congrArg Sigma.fst first_endpoint_eq.symm
  have hsecond : definition57ExactEquation510UniformClusterEquiv relabeling
      sourcePresentation.second.1 = targetPresentation.second.1 := by
    simpa [family, sourcePresentation, targetPresentation,
      definition57ExactEquation510UniformClusterEquiv] using
      congrArg Sigma.fst second_endpoint_eq.symm
  let firstDocking := witness.clusterMoleculeDocking labelBounds
    labelInjective sourcePresentation.first.1
  let secondDocking := witness.clusterMoleculeDocking labelBounds
    labelInjective sourcePresentation.second.1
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
  · apply canonicalPresentedRawEdge_eq labelBounds labelInjective witness
      sourcePresentation.first targetPresentation.first first_endpoint_eq
      hfirst sourcePresentation.firstEdge targetPresentation.firstEdge
    · exact sourcePresentation.firstEdge_eq
    · exact targetPresentation.firstEdge_eq
  · exact secondDocking.isoToTarget_particleSet_eq
      targetPresentation.second.1 hsecond
  · exact secondDocking.isoToTarget_label_eq targetPresentation.second.1 hsecond
  · apply canonicalPresentedRawEdge_eq labelBounds labelInjective witness
      sourcePresentation.second targetPresentation.second second_endpoint_eq
      hsecond sourcePresentation.secondEdge targetPresentation.secondEdge
    · exact sourcePresentation.secondEdge_eq
    · exact targetPresentation.secondEdge_eq

end

end Boltzmann.HardSphere
