import Boltzmann.HardSphere.ExactPenroseEquation510ClusterReconstructionFamily

/-!
# Discharge of the coherence and edge-on-line clauses

Three of the five bundled reconstruction clauses are proved outright.  The
two source-target coherence laws hold by equivalence algebra: both sides
of each law factor through the same subtype equivalence over the complete
deletion, so the composites cancel.  The edge-on-line clause holds by
composing the singleton reductions at the two C-molecule ends with the
line-ownership naming of the component restriction and the proved chain
transport of the edge-on-line relation.

Everything here is proved; the remaining named clauses are the two
incidence transports (atom-on-line and C-atom-to-edge).
-/

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Boltzmann.Molecule.ComponentRestrictionConstruction

noncomputable section

variable {ell : ℕ} (M : Definition57OneLayerMolecule ell)
  (globalDeletion : AllODeletedCMolecule M.molecule.data)
  (cluster : Definition57ExactCluster M.molecule)

/-- The target-line coherence law of the reconstruction interface holds
for the canonical reconstruction: both selections factor through the same
subtype equivalence over the complete deletion's line map. -/
theorem definition57ExactCluster_targetLineEquiv_source
    (htransport : Definition57AllODeletionBottomEndTransport
      globalDeletion.deletion M.molecule.wellFormed
      globalDeletion.wellFormed)
    (line : (definition57ExactClusterReconstructionData
      M globalDeletion cluster).incidence.Line) :
    ((definition57ExactClusterTargetLineEquiv M globalDeletion cluster)
        line).1 =
      globalDeletion.deletion.lineEquiv
        ((definition57ExactClusterReconstructionLineEquiv
          M globalDeletion cluster htransport) line).1 :=
  (congrArg Subtype.val
    (Equiv.apply_symm_apply
      (definition57ExactClusterSourceLineBridge
        M globalDeletion cluster htransport)
      (definition57ExactClusterTargetLineEquiv
        M globalDeletion cluster line))).symm

/-- The target-edge coherence law of the reconstruction interface holds
for the canonical reconstruction: the source-to-target composite inverts
the two shared subtype equivalences, and the segment of a raw edge on the
C-molecule carrier collapses to the edge itself. -/
theorem definition57ExactCluster_targetEdgeEquiv_source
    (edge : (definition57ExactClusterReconstructionData
      M globalDeletion cluster).incidence.Edge) :
    definition57ExactClusterTargetEdgeEquiv M globalDeletion cluster
        edge =
      definition57ExactClusterSourceDeletedEdgeTargetEquiv
        M globalDeletion cluster
        (definition57ExactClusterReconstructionDeletedEdgeEquiv
          M globalDeletion cluster
          ((definition57ExactClusterReconstructionData
            M globalDeletion cluster).incidence.maximalOvSegmentOf edge)) := by
  unfold definition57ExactClusterSourceDeletedEdgeTargetEquiv
    definition57ExactClusterReconstructionDeletedEdgeEquiv
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply,
    Equiv.symm_apply_apply]
  exact congrArg (definition57ExactClusterTargetEdgeEquiv
      M globalDeletion cluster)
    (Equiv.apply_symm_apply
      ((definition57ExactClusterReconstructionData_isCMolecule
        M globalDeletion cluster).cSkeletonEdgeEquivEdge) edge).symm

/-- The edge-on-line clause of the reconstruction interface holds for the
canonical reconstruction: both ends are C-molecules, so the relation
reduces to line ownership of the unique representatives, which correspond
through the restriction naming and the chain transport. -/
theorem definition57ExactCluster_deletedEdgeOnLine_iff
    (htransport : Definition57AllODeletionBottomEndTransport
      globalDeletion.deletion M.molecule.wellFormed
      globalDeletion.wellFormed)
    (edge : (definition57ExactClusterReconstructionData
      M globalDeletion cluster).incidence.CSkeletonEdge)
    (line : (definition57ExactClusterReconstructionData
      M globalDeletion cluster).incidence.Line) :
    Definition57DeletedEdgeOnLine
        (definition57ExactClusterReconstructionData
          M globalDeletion cluster) edge line ↔
      Definition57DeletedEdgeOnLine M.molecule.data
        ((definition57ExactClusterReconstructionDeletedEdgeEquiv
          M globalDeletion cluster) edge).1
        ((definition57ExactClusterReconstructionLineEquiv
          M globalDeletion cluster htransport) line).1 := by
  have hsegment :
      AllODeletion.cSkeletonEdgeEquiv globalDeletion.deletion
          ((definition57ExactClusterReconstructionDeletedEdgeEquiv
            M globalDeletion cluster) edge).1 =
        globalDeletion.target.incidence.maximalOvSegmentOf
          (definition57ExactClusterTargetEdgeEquiv M globalDeletion cluster
            ((definition57ExactClusterReconstructionData_isCMolecule
              M globalDeletion
              cluster).cSkeletonEdgeRepresentative edge)).1 :=
    congrArg Subtype.val
      (Equiv.apply_symm_apply
        (Equiv.subtypeEquiv
          (AllODeletion.cSkeletonEdgeEquiv globalDeletion.deletion)
          (fun segment =>
            (definition57AllODeletion_belongs_map_iff
              M globalDeletion cluster segment).symm))
        (definition57ExactClusterTargetEdgeSegmentEquiv M globalDeletion
          cluster
          (definition57ExactClusterTargetEdgeEquiv M globalDeletion cluster
            ((definition57ExactClusterReconstructionData_isCMolecule
              M globalDeletion
              cluster).cSkeletonEdgeRepresentative edge))))
  have hline :
      AllODeletion.lineEquiv globalDeletion.deletion
          ((definition57ExactClusterReconstructionLineEquiv
            M globalDeletion cluster htransport) line).1 =
        ((definition57ExactClusterTargetLineEquiv M globalDeletion cluster)
          line).1 :=
    (definition57ExactCluster_targetLineEquiv_source
      M globalDeletion cluster htransport line).symm
  rw [← definition57AllODeletion_deletedEdgeOnLine_map_iff M globalDeletion,
    hsegment, hline,
    definition57DeletedEdgeOnLine_of_mem_of_isCMolecule
      globalDeletion.isCMolecule
      (globalDeletion.target.incidence.maximalOvSegmentOf
        (definition57ExactClusterTargetEdgeEquiv M globalDeletion cluster
          ((definition57ExactClusterReconstructionData_isCMolecule
            M globalDeletion
            cluster).cSkeletonEdgeRepresentative edge)).1)
      (globalDeletion.target.incidence.mem_maximalOvSegmentOf
        (definition57ExactClusterTargetEdgeEquiv M globalDeletion cluster
          ((definition57ExactClusterReconstructionData_isCMolecule
            M globalDeletion
            cluster).cSkeletonEdgeRepresentative edge)).1),
    definition57DeletedEdgeOnLine_iff_of_isCMolecule
      (definition57ExactClusterReconstructionData_isCMolecule
        M globalDeletion cluster)]
  constructor
  · intro howner
    have haligned :
        componentRestrictionLineNaming globalDeletion.target
            globalDeletion.wellFormed
            {definition57ExactClusterTargetComponent M globalDeletion
              cluster}
            (((componentRestrictionEdgeNaming globalDeletion.target
              {definition57ExactClusterTargetComponent M globalDeletion
                cluster}).symm
              ((definition57ExactClusterReconstructionData_isCMolecule
                M globalDeletion
                cluster).cSkeletonEdgeRepresentative edge)).line
              globalDeletion.wellFormed) =
          componentRestrictionLineNaming globalDeletion.target
            globalDeletion.wellFormed
            {definition57ExactClusterTargetComponent M globalDeletion
              cluster}
            ((componentRestrictionLineNaming globalDeletion.target
              globalDeletion.wellFormed
              {definition57ExactClusterTargetComponent M globalDeletion
                cluster}).symm line) :=
      howner.trans
        (Equiv.apply_symm_apply
          (componentRestrictionLineNaming globalDeletion.target
            globalDeletion.wellFormed
            {definition57ExactClusterTargetComponent M globalDeletion
              cluster}) line).symm
    exact congrArg Subtype.val
      ((componentRestrictionLineNaming globalDeletion.target
        globalDeletion.wellFormed
        {definition57ExactClusterTargetComponent M globalDeletion
          cluster}).injective haligned)
  · intro howner
    have hlifted :
        (((componentRestrictionEdgeNaming globalDeletion.target
            {definition57ExactClusterTargetComponent M globalDeletion
              cluster}).symm
            ((definition57ExactClusterReconstructionData_isCMolecule
              M globalDeletion
              cluster).cSkeletonEdgeRepresentative edge)).line
            globalDeletion.wellFormed) =
          (componentRestrictionLineNaming globalDeletion.target
            globalDeletion.wellFormed
            {definition57ExactClusterTargetComponent M globalDeletion
              cluster}).symm line :=
      Subtype.ext howner
    exact (congrArg
      (componentRestrictionLineNaming globalDeletion.target
        globalDeletion.wellFormed
        {definition57ExactClusterTargetComponent M globalDeletion
          cluster}) hlifted).trans
      (Equiv.apply_symm_apply
        (componentRestrictionLineNaming globalDeletion.target
          globalDeletion.wellFormed
          {definition57ExactClusterTargetComponent M globalDeletion
            cluster}) line)

/-- Assemble the bundled clause hypotheses from the two remaining named
incidence clauses: the edge-on-line clause and both coherence laws are
supplied by the discharge theorems. -/
theorem definition57ExactClusterReconstructionClauseHypotheses_of_incidence
    (htransport : Definition57AllODeletionBottomEndTransport
      globalDeletion.deletion M.molecule.wellFormed
      globalDeletion.wellFormed)
    (atomOnLine_iff : ∀ (cluster : Definition57ExactCluster M.molecule)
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
            M globalDeletion cluster htransport) line).1)
    (cAtomIncident_iff : ∀ (cluster : Definition57ExactCluster M.molecule)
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
            M globalDeletion cluster) edge).1) :
    Definition57ExactClusterReconstructionClauseHypotheses
      M globalDeletion htransport where
  atomOnLine_iff := atomOnLine_iff
  deletedEdgeOnLine_iff cluster :=
    definition57ExactCluster_deletedEdgeOnLine_iff
      M globalDeletion cluster htransport
  cAtomIncident_iff := cAtomIncident_iff
  targetEdgeEquiv_source cluster :=
    definition57ExactCluster_targetEdgeEquiv_source
      M globalDeletion cluster
  targetLineEquiv_source cluster :=
    definition57ExactCluster_targetLineEquiv_source
      M globalDeletion cluster htransport

end

end Boltzmann.HardSphere
