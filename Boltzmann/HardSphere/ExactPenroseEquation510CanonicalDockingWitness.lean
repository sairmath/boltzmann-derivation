import Boltzmann.Molecule.AllODeletionNormalForm
import Boltzmann.HardSphere.ExactPenroseEquation510CanonicalCarrierBoundary
import Boltzmann.HardSphere.ExactPenroseEquation510UniformFactorNaturality

/-!
# The canonical docking witness

Discharging the cluster and joined-pair docking families at the
canonical carrier boundary family reduces to the compatibility of the
per-molecule all-O-deletion choices with each relabeling.  This module
names that premise: a line-coherent all-O normal-form witness for the
two selected deletions — an instance of the recorded confluence
criterion `AllODeletionIsoNormalFormCriterion` — together with the
coherence of its component action with the relabeling's cluster
assignment.

The component-coherence clause is expected to be derivable from the
witness's line coherence: components are determined by lines
(`RawIncidenceIso.moleculeComponentEquiv_eq_of_lineEquiv_eq`,
`moleculeComponentEquiv_componentOfLine`), and the cluster assignment of
the deletion chain is line-determined as well.  That derivation runs
through the representative characterization of the chain's cluster
transport and is not carried out here; the clause is recorded
explicitly, so the premise stays honest and visibly dischargeable.
-/

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {N ell : ℕ}

/-- The all-O-deleted target as a labeled molecule, carrying the source
molecule's labels along the deletion chain.  Only the carrier and
well-formedness enter the data-level restriction transport; the labels
make the packaging a labeled molecule so the pulled-relabeling adapters
apply. -/
def definition57ExactGlobalDeletionLabeledTarget
    (M : Definition57OneLayerMolecule ell)
    (globalDeletion : AllODeletedCMolecule M.molecule.data) :
    LabeledMolecule where
  data := globalDeletion.target
  wellFormed := globalDeletion.wellFormed
  labels := ⟨globalDeletion.deletion.lineEquiv.symm.toEmbedding.trans
    M.molecule.labels.toEmbedding⟩

/-- The canonical-family docking premise for one relabeling: a
line-coherent normal-form witness for the two selected global deletions,
together with the coherence of its component action with the
relabeling's cluster assignment. -/
structure Definition57ExactCanonicalDockingWitness
    (globalDeletion : ∀ M : Definition57OneLayerMolecule ell,
      AllODeletedCMolecule M.molecule.data)
    {source target : Definition57OneLayerMolecule ell}
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule) where
  normalForm : AllODeletionIsoNormalFormWitness relabeling.dataIso
    (globalDeletion source).deletion (globalDeletion target).deletion
  component_coherence :
    ∀ cluster : Definition57ExactCluster source.molecule,
      (globalDeletion
          target).isCMolecule.deletedClusterEquivMoleculeComponent
          (definition57AllODeletionClusterEquiv
            (globalDeletion target).deletion
            (definition57ExactEquation510UniformClusterEquiv relabeling
              cluster)) =
        normalForm.targetIso.incidenceIso.moleculeComponentEquiv
          ((globalDeletion
            source).isCMolecule.deletedClusterEquivMoleculeComponent
            (definition57AllODeletionClusterEquiv
              (globalDeletion source).deletion cluster))

end

end Boltzmann.HardSphere
