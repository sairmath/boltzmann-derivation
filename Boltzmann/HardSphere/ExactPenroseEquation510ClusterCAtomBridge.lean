module

public import Boltzmann.HardSphere.ExactPenroseEquation510ClusterCAtomChain

/-!
# The source-quotient C-atom equivalence of the canonical reconstruction

The reconstructed carrier and the O-deleted target are C-molecules, so
their C-atoms are their atoms; the target-side atom equivalence and the
membership conversion between target-cluster atoms and exact-cluster
C-atoms then compose with the chain membership transport into the
interface's C-atom equivalence: the reconstructed carrier's C-atoms are
exactly the molecule's exact-cluster C-atoms.

Everything here is proved; no boundary is consumed.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {ell : ℕ} (M : Definition57OneLayerMolecule ell)
  (globalDeletion : AllODeletedCMolecule M.molecule.data)
  (cluster : Definition57ExactCluster M.molecule)

/-- Target-cluster atoms are the exact-cluster C-atoms of the O-deleted
target. -/
def definition57ExactClusterTargetAtomExactCAtomEquiv :
    Definition57DeletedTargetClusterAtom globalDeletion.target
        (definition57AllODeletionCluster globalDeletion.deletion cluster) ≃
      {catom : globalDeletion.target.incidence.CAtom //
        catom ∈ definition57ExactClusterCAtoms
          ⟨globalDeletion.target, globalDeletion.deletion.target_wellFormed,
            definition57CanonicalJunkLineLabeling
              globalDeletion.target.incidence⟩
          (definition57AllODeletionClusterEquiv globalDeletion.deletion
            cluster)} :=
  (Equiv.subtypeEquiv
    (globalDeletion.isCMolecule.cAtomEquivAtom).symm (by
      intro atom
      rw [definition57_mem_exactClusterCAtoms_iff]
      constructor
      · rintro ⟨port, hatom, howner⟩
        refine ⟨globalDeletion.target.incidence.portEdge port,
          globalDeletion.target.incidence.portSide port, howner, ?_⟩
        refine ⟨port, ?_, rfl⟩
        rw [RawIncidence.portsAtAtomOnSide, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hatom, rfl⟩
      · rintro ⟨edge, side, howner, hincident⟩
        rcases hincident with ⟨port, hport, hportEdge⟩
        rw [RawIncidence.portsAtAtomOnSide, Finset.mem_filter] at hport
        refine ⟨port, hport.2.1, ?_⟩
        rw [hportEdge]
        exact howner))

/-- The interface's C-atom equivalence: the reconstructed carrier's C-atoms
are the molecule's exact-cluster C-atoms. -/
def definition57ExactClusterReconstructionCAtomEquiv :
    (definition57ExactClusterReconstructionData
        M globalDeletion cluster).incidence.CAtom ≃
      Definition57ExactClusterCAtom M.molecule cluster :=
  ((definition57ExactClusterReconstructionData_isCMolecule
      M globalDeletion cluster).cAtomEquivAtom).trans
    ((definition57ExactClusterTargetAtomEquiv M globalDeletion
      cluster).trans
      ((definition57ExactClusterTargetAtomExactCAtomEquiv M globalDeletion
        cluster).trans
        (Equiv.subtypeEquiv
          (AllODeletion.cAtomEquiv globalDeletion.deletion)
          (fun atom =>
            (definition57AllODeletion_mem_exactClusterCAtoms_map_iff
              globalDeletion.deletion M.molecule.labels
              (definition57CanonicalJunkLineLabeling
                globalDeletion.target.incidence)
              cluster atom).symm)).symm))

end

end Boltzmann.HardSphere
