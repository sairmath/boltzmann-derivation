module

public import Boltzmann.HardSphere.ExactPenroseEquation510CanonicalCarrierBoundary

/-!
# Side-resolved C incidence of the actual canonical reconstruction

The original all-O deletion and the actual terminal component restriction
both preserve sides. Their explicit C-atom and segment coordinate maps
compose to the already constructed canonical reconstruction maps. This
retains the side in the previous unoriented incidence calculation; no
additional reconstruction field or side-coherence assumption is supplied.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.ComponentRestrictionConstruction

noncomputable section

variable {ell : ℕ} (M : Definition57OneLayerMolecule ell)
  (globalDeletion : AllODeletedCMolecule M.molecule.data)
  (cluster : Definition57ExactCluster M.molecule)

/-- The actual canonical reconstruction preserves every C-incidence
with its original side, through genuine deletion and component maps. -/
theorem definition57ExactCanonicalCluster_cAtom_incidentAtOnSide_iff
    (atom : (definition57ExactClusterReconstructionData M globalDeletion cluster).incidence.CAtom)
    (edge : (definition57ExactClusterReconstructionData M globalDeletion cluster).incidence.CSkeletonEdge)
    (side : Side) :
    edge.IncidentAtOnSide atom.1 side ↔
      ((definition57ExactClusterReconstructionDeletedEdgeEquiv M globalDeletion cluster) edge).1.IncidentAtOnSide
        ((definition57ExactClusterReconstructionCAtomEquiv M globalDeletion cluster) atom).1.1 side := by
  have hsegAligned :
      AllODeletion.cSkeletonEdgeEquiv globalDeletion.deletion
          ((definition57ExactClusterReconstructionDeletedEdgeEquiv
            M globalDeletion cluster) edge).1 =
        ((canonicalComponentRestrictionRealization globalDeletion.wellFormed
          {definition57ExactClusterTargetComponent M globalDeletion
            cluster}).cSkeletonEdgeEquivSelectedSource edge).1 :=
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
  have hatomAligned :
      (AllODeletion.cAtomEquiv globalDeletion.deletion
          ((definition57ExactClusterReconstructionCAtomEquiv
            M globalDeletion cluster) atom).1).1 =
        ((canonicalComponentRestrictionRealization globalDeletion.wellFormed
          {definition57ExactClusterTargetComponent M globalDeletion
            cluster}).cAtomEquivSelectedSource atom).1.1 :=
    congrArg Subtype.val
      (congrArg Subtype.val
        (Equiv.apply_symm_apply
          (Equiv.subtypeEquiv
            (AllODeletion.cAtomEquiv globalDeletion.deletion)
            (fun current =>
              (definition57AllODeletion_mem_exactClusterCAtoms_map_iff
                globalDeletion.deletion M.molecule.labels
                (definition57CanonicalJunkLineLabeling
                  globalDeletion.target.incidence)
                cluster current).symm))
          (definition57ExactClusterTargetAtomExactCAtomEquiv M globalDeletion
            cluster
            (definition57ExactClusterTargetAtomEquiv M globalDeletion cluster
              ((definition57ExactClusterReconstructionData_isCMolecule
                M globalDeletion cluster).cAtomEquivAtom atom)))))
  change (definition57ExactClusterReconstructionData M globalDeletion cluster).incidence.CSkeletonEdgeIncidentAtOnSide
    edge atom.1 side ↔ M.molecule.data.incidence.CSkeletonEdgeIncidentAtOnSide _ _ side
  rw [← AllODeletion.cSkeletonEdgeIncidentAtOnSide_map_iff globalDeletion.deletion,
    hsegAligned, hatomAligned]
  exact ((canonicalComponentRestrictionRealization globalDeletion.wellFormed
    {definition57ExactClusterTargetComponent M globalDeletion cluster}).cSkeletonEdgeIncidentAtOnSide_iff
      edge atom side).symm

end

end Boltzmann.HardSphere
