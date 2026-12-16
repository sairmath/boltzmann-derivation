module

public import Boltzmann.HardSphere.ExactPenroseEquation510
public import Boltzmann.Molecule.ComponentRestrictionCanonicalRealization

/-!
# Canonical carrier data for equation-(5.10) cluster reconstructions

First stage of the per-molecule equation-(5.10) carrier boundary
inhabitants.  For a one-layer molecule with a chosen all-O-deletion normal
form, every exact deleted cluster selects a connected component of the
O-deleted target, and the canonical restriction of the target to that
component supplies the underlying carrier of the cluster's reconstructed
standalone molecule: well-formed, a C-molecule, and equipped with the
canonical component-restriction realization.

The remaining reconstruction stages — the ambient-label assembly into a
`Definition53OneLayerCMolecule` and the line, C-atom, and deleted-edge
equivalence clauses of `Definition57ExactClusterReconstruction` — build on
this carrier data and are not treated here.  Everything in this file is
proved.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Boltzmann.Molecule.ComponentRestrictionConstruction

noncomputable section

variable {ell : ℕ} (M : Definition57OneLayerMolecule ell)
  (globalDeletion : AllODeletedCMolecule M.molecule.data)
  (cluster : Definition57ExactCluster M.molecule)

/-- The connected component of the O-deleted target selected by an exact
deleted cluster.  On the C-molecule target, deleted clusters and complete
components coincide. -/
def definition57ExactClusterTargetComponent :
    globalDeletion.target.incidence.MoleculeComponent :=
  globalDeletion.isCMolecule.deletedClusterEquivMoleculeComponent
    (definition57AllODeletionCluster globalDeletion.deletion cluster)

/-- The canonical carrier of the reconstructed cluster: the canonical
restriction of the O-deleted target to the selected component. -/
def definition57ExactClusterReconstructionData : MoleculeData :=
  componentRestrictionData globalDeletion.target globalDeletion.wellFormed
    {definition57ExactClusterTargetComponent M globalDeletion cluster}

/-- The reconstructed cluster carrier is well formed. -/
theorem definition57ExactClusterReconstructionData_wellFormed :
    (definition57ExactClusterReconstructionData
      M globalDeletion cluster).WellFormed :=
  canonicalRestrictionWellFormed globalDeletion.wellFormed
    {definition57ExactClusterTargetComponent M globalDeletion cluster}

/-- The reconstructed cluster carrier is a C-molecule: atom kinds transport
along the canonical naming from the O-free target. -/
theorem definition57ExactClusterReconstructionData_isCMolecule :
    (definition57ExactClusterReconstructionData
      M globalDeletion cluster).IsCMolecule := by
  intro atom
  rcases (componentRestrictionAtomNaming globalDeletion.target
    {definition57ExactClusterTargetComponent M globalDeletion
      cluster}).surjective atom with ⟨preimage, rfl⟩
  exact (atomKind_naming globalDeletion.wellFormed
    {definition57ExactClusterTargetComponent M globalDeletion cluster}
    preimage).trans (globalDeletion.isCMolecule preimage.1)

/-- The canonical component-restriction realization of the reconstructed
cluster carrier over the O-deleted target. -/
def definition57ExactClusterReconstructionData_realization :
    ComponentRestrictionRealization globalDeletion.target
      (definition57ExactClusterReconstructionData M globalDeletion cluster)
      {definition57ExactClusterTargetComponent M globalDeletion cluster} :=
  canonicalComponentRestrictionRealization globalDeletion.wellFormed
    {definition57ExactClusterTargetComponent M globalDeletion cluster}

end

end Boltzmann.HardSphere
