module

public import Boltzmann.HardSphere.ExactPenroseEquation510ClusterReconstructionAssembly

/-!
# The conditional canonical cluster reconstruction family

The per-cluster clause hypotheses of the conditional reconstruction bundle
into one named boundary, and under it every exact cluster of the molecule
is reconstructed simultaneously over the shared all-O-deleted target: the
canonical reconstruction family inhabits the interface consumed by the
equation-(5.10) carrier boundary's cluster field, and reconstructibility
of every exact cluster follows.

Everything except the bundled named hypotheses is proved.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {N ell : ℕ} (M : Definition57OneLayerMolecule ell)
  (globalDeletion : AllODeletedCMolecule M.molecule.data)

/-- The bundled per-cluster clause hypotheses of the canonical
reconstruction: the three incidence-transport clauses and the two
source-target coherence laws, quantified over every exact cluster.  Each
is an honest open obligation with its discharge path recorded in the
development notes. -/
structure Definition57ExactClusterReconstructionClauseHypotheses
    (htransport : Definition57AllODeletionBottomEndTransport
      globalDeletion.deletion M.molecule.wellFormed
      globalDeletion.wellFormed) : Prop where
  atomOnLine_iff : ∀ (cluster : Definition57ExactCluster M.molecule)
    (atom : (definition57ExactClusterReconstructionData
      M globalDeletion cluster).incidence.CAtom)
    (line : (definition57ExactClusterReconstructionData
      M globalDeletion cluster).incidence.Line),
    (definition57ExactClusterReconstructionData
        M globalDeletion cluster).incidence.AtomOnLine atom.1 line ↔
      M.molecule.data.incidence.AtomOnLine
        ((definition57ExactClusterReconstructionCAtomEquiv
          M globalDeletion cluster) atom).1.1
        ((definition57ExactClusterReconstructionLineEquiv
          M globalDeletion cluster htransport) line).1
  deletedEdgeOnLine_iff : ∀ (cluster : Definition57ExactCluster M.molecule)
    (edge : (definition57ExactClusterReconstructionData
      M globalDeletion cluster).incidence.CSkeletonEdge)
    (line : (definition57ExactClusterReconstructionData
      M globalDeletion cluster).incidence.Line),
    Definition57DeletedEdgeOnLine
        (definition57ExactClusterReconstructionData
          M globalDeletion cluster) edge line ↔
      Definition57DeletedEdgeOnLine M.molecule.data
        ((definition57ExactClusterReconstructionDeletedEdgeEquiv
          M globalDeletion cluster) edge).1
        ((definition57ExactClusterReconstructionLineEquiv
          M globalDeletion cluster htransport) line).1
  cAtomIncident_iff : ∀ (cluster : Definition57ExactCluster M.molecule)
    (atom : (definition57ExactClusterReconstructionData
      M globalDeletion cluster).incidence.CAtom)
    (edge : (definition57ExactClusterReconstructionData
      M globalDeletion cluster).incidence.CSkeletonEdge),
    Definition57CAtomIncidentToDeletedEdge
        (definition57ExactClusterReconstructionData
          M globalDeletion cluster)
        (definition57ExactClusterReconstructionData_wellFormed
          M globalDeletion cluster) atom edge ↔
      Definition57CAtomIncidentToDeletedEdge M.molecule.data
        M.molecule.wellFormed
        ((definition57ExactClusterReconstructionCAtomEquiv
          M globalDeletion cluster) atom).1
        ((definition57ExactClusterReconstructionDeletedEdgeEquiv
          M globalDeletion cluster) edge).1
  targetEdgeEquiv_source : ∀ (cluster : Definition57ExactCluster M.molecule)
    (edge : (definition57ExactClusterReconstructionData
      M globalDeletion cluster).incidence.Edge),
    definition57ExactClusterTargetEdgeEquiv M globalDeletion cluster
        edge =
      definition57ExactClusterSourceDeletedEdgeTargetEquiv
        M globalDeletion cluster
        (definition57ExactClusterReconstructionDeletedEdgeEquiv
          M globalDeletion cluster
          ((definition57ExactClusterReconstructionData
            M globalDeletion cluster).incidence.maximalOvSegmentOf edge))
  targetLineEquiv_source : ∀ (cluster : Definition57ExactCluster M.molecule)
    (line : (definition57ExactClusterReconstructionData
      M globalDeletion cluster).incidence.Line),
    ((definition57ExactClusterTargetLineEquiv M globalDeletion cluster)
        line).1 =
      globalDeletion.deletion.lineEquiv
        ((definition57ExactClusterReconstructionLineEquiv
          M globalDeletion cluster htransport) line).1

/-- The conditional canonical reconstruction family: every exact cluster
is reconstructed simultaneously over the shared all-O-deleted target. -/
def definition57ExactClusterCanonicalReconstructionFamily
    (labelBounds : ∀ line : M.molecule.data.incidence.Line,
      M.molecule.labels line ∈ Finset.Icc 1 N)
    (labelInjective : Function.Injective M.molecule.labels)
    (htransport : Definition57AllODeletionBottomEndTransport
      globalDeletion.deletion M.molecule.wellFormed
      globalDeletion.wellFormed)
    (clauses : Definition57ExactClusterReconstructionClauseHypotheses
      M globalDeletion htransport) :
    Definition57ExactClusterReconstructionFamily N ell M where
  globalDeletion := globalDeletion
  molecule cluster := definition57ExactClusterReconstructionMolecule
    M globalDeletion cluster labelBounds labelInjective
  realizes cluster := definition57ExactClusterCanonicalReconstruction
    M globalDeletion cluster labelBounds labelInjective htransport
    (clauses.atomOnLine_iff cluster)
    (clauses.deletedEdgeOnLine_iff cluster)
    (clauses.cAtomIncident_iff cluster)
    (clauses.targetEdgeEquiv_source cluster)
    (clauses.targetLineEquiv_source cluster)
  realizes_globalDeletion _ := rfl

/-- Under the named hypotheses, every exact cluster of the molecule is
reconstructible. -/
theorem definition57ExactClusterIsReconstructible_canonical
    (labelBounds : ∀ line : M.molecule.data.incidence.Line,
      M.molecule.labels line ∈ Finset.Icc 1 N)
    (labelInjective : Function.Injective M.molecule.labels)
    (htransport : Definition57AllODeletionBottomEndTransport
      globalDeletion.deletion M.molecule.wellFormed
      globalDeletion.wellFormed)
    (clauses : Definition57ExactClusterReconstructionClauseHypotheses
      M globalDeletion htransport)
    (cluster : Definition57ExactCluster M.molecule) :
    Definition57ExactClusterIsReconstructible N M cluster :=
  ⟨definition57ExactClusterReconstructionMolecule
    M globalDeletion cluster labelBounds labelInjective,
    ⟨definition57ExactClusterCanonicalReconstruction
      M globalDeletion cluster labelBounds labelInjective htransport
      (clauses.atomOnLine_iff cluster)
      (clauses.deletedEdgeOnLine_iff cluster)
      (clauses.cAtomIncident_iff cluster)
      (clauses.targetEdgeEquiv_source cluster)
      (clauses.targetLineEquiv_source cluster)⟩⟩

end

end Boltzmann.HardSphere
