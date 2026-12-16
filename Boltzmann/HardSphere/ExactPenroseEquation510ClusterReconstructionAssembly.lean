module

public import Boltzmann.HardSphere.ExactPenroseEquation510CMoleculeEdgeOnLine

/-!
# Conditional assembly of the canonical cluster reconstruction

All proved components of the canonical cluster reconstruction assemble
into an inhabitant of the equation-(5.10) reconstruction interface.  The
explicit inputs are: the two ambient-label hypotheses, the bottom-end
transport law, the three incidence-transport clauses, and the two
source-target coherence laws — each an honest named hypothesis whose
discharge is staged work; everything else (the three source-quotient
equivalences, the seven target-side equivalences, the fourteen target
commuting laws, the label clause, and the representative clause) is
supplied by proved theorems.

Reconstructibility of every exact cluster follows conditionally, which is
the first complete conditional inhabitant of the per-molecule
equation-(5.10) carrier boundary layer.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Boltzmann.Molecule.ComponentRestrictionConstruction

noncomputable section

variable {N ell : ℕ} (M : Definition57OneLayerMolecule ell)
  (globalDeletion : AllODeletedCMolecule M.molecule.data)
  (cluster : Definition57ExactCluster M.molecule)

/-- Port-to-atom incidence commutes with the target-side equivalences. -/
theorem definition57ExactClusterTargetPortAtom_map
    (port : (definition57ExactClusterReconstructionData
      M globalDeletion cluster).incidence.Port) :
    globalDeletion.target.incidence.portAtom
        (definition57ExactClusterTargetPortEquiv
          M globalDeletion cluster port).1 =
      (definition57ExactClusterTargetAtomEquiv M globalDeletion cluster
        ((definition57ExactClusterReconstructionData
          M globalDeletion cluster).incidence.portAtom port)).1 := by
  have h := portAtom_naming globalDeletion.wellFormed
    {definition57ExactClusterTargetComponent M globalDeletion cluster}
    ((componentRestrictionPortNaming globalDeletion.target
      {definition57ExactClusterTargetComponent M globalDeletion
        cluster}).symm port)
  rw [Equiv.apply_symm_apply] at h
  have hatom :
      (componentRestrictionAtomNaming globalDeletion.target
        {definition57ExactClusterTargetComponent M globalDeletion
          cluster}).symm
        ((definition57ExactClusterReconstructionData
          M globalDeletion cluster).incidence.portAtom port) =
      ((componentRestrictionPortNaming globalDeletion.target
        {definition57ExactClusterTargetComponent M globalDeletion
          cluster}).symm port).atom := by
    apply (componentRestrictionAtomNaming globalDeletion.target
      {definition57ExactClusterTargetComponent M globalDeletion
        cluster}).injective
    rw [Equiv.apply_symm_apply]
    exact h
  exact (congrArg Subtype.val hatom).symm

/-- Conditional assembly of the canonical cluster reconstruction.  The
eight explicit hypotheses are honest named inputs; every other interface
field is a proved theorem of the preceding stages. -/
def definition57ExactClusterCanonicalReconstruction
    (labelBounds : ∀ line : M.molecule.data.incidence.Line,
      M.molecule.labels line ∈ Finset.Icc 1 N)
    (labelInjective : Function.Injective M.molecule.labels)
    (htransport : Definition57AllODeletionBottomEndTransport
      globalDeletion.deletion M.molecule.wellFormed
      globalDeletion.wellFormed)
    (hAtomOnLine : ∀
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
    (hDeletedEdgeOnLine : ∀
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
            M globalDeletion cluster htransport) line).1)
    (hCAtomIncident : ∀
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
            M globalDeletion cluster) edge).1)
    (hTargetEdgeSource : ∀
      (edge : (definition57ExactClusterReconstructionData
        M globalDeletion cluster).incidence.Edge),
      definition57ExactClusterTargetEdgeEquiv M globalDeletion cluster
          edge =
        definition57ExactClusterSourceDeletedEdgeTargetEquiv
          M globalDeletion cluster
          (definition57ExactClusterReconstructionDeletedEdgeEquiv
            M globalDeletion cluster
            ((definition57ExactClusterReconstructionData
              M globalDeletion cluster).incidence.maximalOvSegmentOf edge)))
    (hTargetLineSource : ∀
      (line : (definition57ExactClusterReconstructionData
        M globalDeletion cluster).incidence.Line),
      ((definition57ExactClusterTargetLineEquiv M globalDeletion cluster)
          line).1 =
        globalDeletion.deletion.lineEquiv
          ((definition57ExactClusterReconstructionLineEquiv
            M globalDeletion cluster htransport) line).1) :
    Definition57ExactClusterReconstruction M cluster
      (definition57ExactClusterReconstructionMolecule
        M globalDeletion cluster labelBounds labelInjective) where
  globalDeletion := globalDeletion
  lineEquiv := definition57ExactClusterReconstructionLineEquiv
    M globalDeletion cluster htransport
  cAtomEquiv := definition57ExactClusterReconstructionCAtomEquiv
    M globalDeletion cluster
  deletedEdgeEquiv := definition57ExactClusterReconstructionDeletedEdgeEquiv
    M globalDeletion cluster
  label_eq := definition57ExactClusterReconstruction_label_eq
    M globalDeletion cluster labelBounds labelInjective htransport
  atomOnLine_iff := hAtomOnLine
  deletedEdgeOnLine_iff := hDeletedEdgeOnLine
  cAtomIncident_iff := hCAtomIncident
  sourceDeletedEdgeTargetEquiv :=
    definition57ExactClusterSourceDeletedEdgeTargetEquiv
      M globalDeletion cluster
  sourceDeletedEdgeTargetEquiv_map :=
    definition57ExactClusterSourceDeletedEdgeTargetEquiv_map
      M globalDeletion cluster
  targetAtomEquiv := definition57ExactClusterTargetAtomEquiv
    M globalDeletion cluster
  targetEdgeEquiv := definition57ExactClusterTargetEdgeEquiv
    M globalDeletion cluster
  targetPortEquiv := definition57ExactClusterTargetPortEquiv
    M globalDeletion cluster
  targetLineEquiv := definition57ExactClusterTargetLineEquiv
    M globalDeletion cluster
  targetBottomEndEquiv := definition57ExactClusterTargetBottomEndEquiv
    M globalDeletion cluster
  targetTopEndEquiv := definition57ExactClusterTargetTopEndEquiv
    M globalDeletion cluster
  targetLinkEquiv := definition57ExactClusterTargetLinkEquiv
    M globalDeletion cluster
  targetEdgeEquiv_source := hTargetEdgeSource
  targetLineEquiv_source := hTargetLineSource
  targetAtomKind_map := definition57ExactClusterTargetAtomKind_map
    M globalDeletion cluster
  targetEdgeForm_map := definition57ExactClusterTargetEdgeForm_map
    M globalDeletion cluster
  targetPortEdge_map := definition57ExactClusterTargetPortEdge_map
    M globalDeletion cluster
  targetPortAtom_map := definition57ExactClusterTargetPortAtom_map
    M globalDeletion cluster
  targetPortSide_map := definition57ExactClusterTargetPortSide_map
    M globalDeletion cluster
  targetLineOfEdge_map := definition57ExactClusterTargetLineOfEdge_map
    M globalDeletion cluster
  targetBounds_eq := definition57ExactClusterTargetBounds_eq
    M globalDeletion cluster
  targetAtomLayer_map := definition57ExactClusterTargetAtomLayer_map
    M globalDeletion cluster
  targetStartLayer_map := definition57ExactClusterTargetStartLayer_map
    M globalDeletion cluster
  targetFinishLayer_map := definition57ExactClusterTargetFinishLayer_map
    M globalDeletion cluster
  targetBottomEnd_edge_map := definition57ExactClusterTargetBottomEnd_edge_map
    M globalDeletion cluster
  targetTopEnd_edge_map := definition57ExactClusterTargetTopEnd_edge_map
    M globalDeletion cluster
  targetLinkEnds_map := definition57ExactClusterTargetLinkEnds_map
    M globalDeletion cluster
  targetPrecedes_iff := definition57ExactClusterTargetPrecedes_iff
    M globalDeletion cluster
  targetIsRootLine_iff := definition57ExactClusterTargetIsRootLine_iff
    M globalDeletion cluster

end

end Boltzmann.HardSphere
