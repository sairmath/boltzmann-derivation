module

public import Boltzmann.HardSphere.ExactPenroseEquation510DeletionChainNaturality

/-!
# The source-quotient line equivalence of the canonical reconstruction

Both cluster-of-line selections — on the molecule and on the O-deleted
target — read the certified bottom end of the line.  Aligning them
requires that bottom ends transport along the complete deletion through
the chain edge map; that transport is stated here as an explicit named
boundary, since the one-step end analysis of the merge surgery is not yet
carried out.  Under the transport law, cluster-of-line commutes with the
deletion, the source-quotient line carrier of the reconstruction interface
is equivalent to the reconstructed carrier's lines, and the label clause
of the interface holds definitionally.

Everything except the named transport law is proved.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Boltzmann.Molecule.ComponentRestrictionConstruction

noncomputable section

/-- The bottom-end transport law along a complete deletion: the certified
bottom end of a transported line is the chain image of the certified bottom
end of the line.  This law is proved for every complete deletion by
`definition57AllODeletionBottomEndTransport_proved`; it remains a named
interface so that consumers state exactly which transport they use. -/
def Definition57AllODeletionBottomEndTransport
    {source target : MoleculeData} (deletion : AllODeletion source target)
    (hsource : source.WellFormed) (htarget : target.WellFormed) : Prop :=
  ∀ line : source.incidence.Line,
    (htarget.lineEndWellFormed.bottomEndOf (deletion.lineEquiv line)).1 =
      definition57AllODeletionEdgeMap deletion
        (hsource.lineEndWellFormed.bottomEndOf line).1

variable {ell : ℕ} (M : Definition57OneLayerMolecule ell)
  (globalDeletion : AllODeletedCMolecule M.molecule.data)
  (cluster : Definition57ExactCluster M.molecule)

/-- Under the transport law, cluster-of-line commutes with the complete
deletion. -/
theorem definition57ExactClusterOfLine_deletion_map
    (htransport : Definition57AllODeletionBottomEndTransport
      globalDeletion.deletion M.molecule.wellFormed globalDeletion.wellFormed)
    (line : M.molecule.data.incidence.Line) :
    definition57DeletedTargetClusterOfLine globalDeletion.target
        globalDeletion.wellFormed
        (globalDeletion.deletion.lineEquiv line) =
      definition57AllODeletionClusterEquiv globalDeletion.deletion
        (definition57ExactClusterOfLine M.molecule line) := by
  unfold definition57DeletedTargetClusterOfLine
    definition57ExactClusterOfLine
  rw [htransport line]
  exact definition57AllODeletion_deletedClusterOfEdge_map
    globalDeletion.deletion
    (M.molecule.wellFormed.lineEndWellFormed.bottomEndOf line).1

/-- Under the transport law, the source-quotient cluster lines are
equivalent to the target-cluster lines through the deletion. -/
def definition57ExactClusterSourceLineBridge
    (htransport : Definition57AllODeletionBottomEndTransport
      globalDeletion.deletion M.molecule.wellFormed
      globalDeletion.wellFormed) :
    Definition57ExactClusterLine M cluster ≃
      Definition57DeletedTargetClusterLine globalDeletion.target
        globalDeletion.wellFormed
        (definition57AllODeletionCluster globalDeletion.deletion cluster) :=
  Equiv.subtypeEquiv globalDeletion.deletion.lineEquiv (by
    intro line
    constructor
    · intro howner
      show definition57DeletedTargetClusterOfLine globalDeletion.target
        globalDeletion.wellFormed
        (globalDeletion.deletion.lineEquiv line) = _
      rw [definition57ExactClusterOfLine_deletion_map
        M globalDeletion htransport line, howner]
      rfl
    · intro howner
      apply (definition57AllODeletionClusterEquiv
        globalDeletion.deletion).injective
      rw [← definition57ExactClusterOfLine_deletion_map
        M globalDeletion htransport line]
      exact howner)

/-- Under the transport law, the reconstructed carrier's lines are the
source-quotient cluster lines: the interface's line equivalence. -/
def definition57ExactClusterReconstructionLineEquiv
    (htransport : Definition57AllODeletionBottomEndTransport
      globalDeletion.deletion M.molecule.wellFormed
      globalDeletion.wellFormed) :
    (definition57ExactClusterReconstructionData
        M globalDeletion cluster).incidence.Line ≃
      Definition57ExactClusterLine M cluster :=
  (definition57ExactClusterTargetLineEquiv M globalDeletion cluster).trans
    (definition57ExactClusterSourceLineBridge
      M globalDeletion cluster htransport).symm

/-- The interface's label clause holds for the canonical reconstruction:
the molecule label of the selected source line is the particle label of
the reconstructed line. -/
theorem definition57ExactClusterReconstruction_label_eq {N : ℕ}
    (labelBounds : ∀ line : M.molecule.data.incidence.Line,
      M.molecule.labels line ∈ Finset.Icc 1 N)
    (labelInjective : Function.Injective M.molecule.labels)
    (htransport : Definition57AllODeletionBottomEndTransport
      globalDeletion.deletion M.molecule.wellFormed
      globalDeletion.wellFormed)
    (line : (definition57ExactClusterReconstructionData
      M globalDeletion cluster).incidence.Line) :
    ((definition57ExactClusterReconstructionMolecule
        M globalDeletion cluster labelBounds
        labelInjective).particleLabel line).1 =
      M.molecule.labels
        ((definition57ExactClusterReconstructionLineEquiv
          M globalDeletion cluster htransport) line).1 := by
  rfl

end

end Boltzmann.HardSphere
