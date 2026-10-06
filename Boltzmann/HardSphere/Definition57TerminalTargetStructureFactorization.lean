module

public import Boltzmann.HardSphere.Definition57TerminalSummandPrimitiveStructure
public import Boltzmann.HardSphere.Definition57TerminalPrimitiveStructureAmbientAdapter

/-!
# Factored primitive structure at the recursive terminal target

This production module transports the literal terminal-summand package to the
actual recursively selected target through the proved ambient target
isomorphism.  The transport is deliberately stored as two exact stages, not
as an unproved direct composite.  The remaining target-cluster image and
source-deletion map laws are isolated as explicit propositions.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Boltzmann.Molecule.RawIncidence
open Definition57TerminalReconstruction

noncomputable section

/-! ## Primitive structure at the actual recursive terminal target -/

/-- A certificate factoring primitive-structure transport through an
intermediate molecule.  The first stage is allowed to be a genuine summand
embedding, whereas the second stage is a complete ambient isomorphism.  Both
stages carry every primitive law, but this record deliberately does not claim
that their pointwise composites have already been assembled into one direct
primitive-structure equivalence. -/
structure Definition57DeletedClusterPrimitiveStructureFactorization
    (source middle target : MoleculeData)
    (iso : MoleculeDataIso middle target)
    (sourceWellFormed : source.WellFormed)
    (middleWellFormed : middle.WellFormed)
    (targetWellFormed : target.WellFormed)
    (sourceCluster : source.incidence.DeletedCluster)
    (middleCluster : middle.incidence.DeletedCluster) where
  summandStage : Definition57DeletedClusterPrimitiveStructureEquiv
    source middle sourceWellFormed middleWellFormed
      sourceCluster middleCluster
  ambientStage : DeletedClusterCarrierIso middle target iso
    middleWellFormed targetWellFormed middleCluster
      (iso.incidenceIso.deletedClusterEquiv middleCluster)

/-- The left terminal summand cluster has an exact two-stage primitive
transport certificate to the actual recursive target: the literal left
injection into the canonical terminal union, then the proved ambient target
isomorphism.  No direct composite structure law is asserted here. -/
def definition57LeftTerminalClusterToRecursiveTargetPrimitiveStructureFactorization
    {leftSource leftTarget rightSource rightTarget : MoleculeData}
    (leftDeletion : AllODeletion leftSource leftTarget)
    (rightDeletion : AllODeletion rightSource rightTarget)
    (boundsEq : leftSource.layers.bounds = rightSource.layers.bounds)
    (cluster : leftTarget.incidence.DeletedCluster) :
    Definition57DeletedClusterPrimitiveStructureFactorization leftTarget
      (MoleculeData.disjointUnionData leftTarget rightTarget
        (AllODeletion.terminalDisjointBoundsEq leftDeletion rightDeletion
          boundsEq))
      (AllODeletion.disjointUnionToCMolecule leftDeletion rightDeletion boundsEq).target
      (AllODeletion.disjointUnionToCMoleculeTargetIso leftDeletion
        rightDeletion boundsEq)
      leftDeletion.target_wellFormed
      (definition57TerminalDisjointUnionWellFormed leftTarget rightTarget
        (AllODeletion.terminalDisjointBoundsEq leftDeletion rightDeletion boundsEq)
        leftDeletion.target_wellFormed rightDeletion.target_wellFormed)
      (AllODeletion.disjointUnionToCMolecule leftDeletion rightDeletion
        boundsEq).deletion.target_wellFormed
      cluster
      (RawIncidence.disjointUnionDeletedClusterInl
        leftTarget.incidence rightTarget.incidence cluster) where
  summandStage := definition57TerminalDisjointUnionClusterPrimitiveStructureEquiv_inl
    leftTarget rightTarget
      (AllODeletion.terminalDisjointBoundsEq leftDeletion rightDeletion boundsEq)
      leftDeletion.target_wellFormed rightDeletion.target_wellFormed cluster
  ambientStage := definition57DisjointUnionTerminalClusterCarrierIso
    leftDeletion rightDeletion boundsEq
      (RawIncidence.disjointUnionDeletedClusterInl
        leftTarget.incidence rightTarget.incidence cluster)

/-- Right-terminal counterpart, with the same exact two-stage target
factorization and the same explicit nonclaim about direct composition. -/
def definition57RightTerminalClusterToRecursiveTargetPrimitiveStructureFactorization
    {leftSource leftTarget rightSource rightTarget : MoleculeData}
    (leftDeletion : AllODeletion leftSource leftTarget)
    (rightDeletion : AllODeletion rightSource rightTarget)
    (boundsEq : leftSource.layers.bounds = rightSource.layers.bounds)
    (cluster : rightTarget.incidence.DeletedCluster) :
    Definition57DeletedClusterPrimitiveStructureFactorization rightTarget
      (MoleculeData.disjointUnionData leftTarget rightTarget
        (AllODeletion.terminalDisjointBoundsEq leftDeletion rightDeletion
          boundsEq))
      (AllODeletion.disjointUnionToCMolecule leftDeletion rightDeletion boundsEq).target
      (AllODeletion.disjointUnionToCMoleculeTargetIso leftDeletion
        rightDeletion boundsEq)
      rightDeletion.target_wellFormed
      (definition57TerminalDisjointUnionWellFormed leftTarget rightTarget
        (AllODeletion.terminalDisjointBoundsEq leftDeletion rightDeletion boundsEq)
        leftDeletion.target_wellFormed rightDeletion.target_wellFormed)
      (AllODeletion.disjointUnionToCMolecule leftDeletion rightDeletion
        boundsEq).deletion.target_wellFormed
      cluster
      (RawIncidence.disjointUnionDeletedClusterInr
        leftTarget.incidence rightTarget.incidence cluster) where
  summandStage := definition57TerminalDisjointUnionClusterPrimitiveStructureEquiv_inr
    leftTarget rightTarget
      (AllODeletion.terminalDisjointBoundsEq leftDeletion rightDeletion boundsEq)
      leftDeletion.target_wellFormed rightDeletion.target_wellFormed cluster
  ambientStage := definition57DisjointUnionTerminalClusterCarrierIso
    leftDeletion rightDeletion boundsEq
      (RawIncidence.disjointUnionDeletedClusterInr
        leftTarget.incidence rightTarget.incidence cluster)

/-! ## Exact source-to-terminal coherence frontier -/

/-- The remaining left source-to-terminal obligations, isolated without
asserting them.  The terminal cluster is fixed definitionally as the left
deletion image.  The fields say that its actual recursive target cluster is
the complete combined-deletion image of the injected source cluster, and that
the two explicit raw edge and line maps agree on every carrier of the selected
source cluster. -/
structure Definition57LeftTerminalSummandSourceDeletionCoherence
    {leftSource leftTarget rightSource rightTarget : MoleculeData}
    (leftDeletion : AllODeletion leftSource leftTarget)
    (rightDeletion : AllODeletion rightSource rightTarget)
    (boundsEq : leftSource.layers.bounds = rightSource.layers.bounds)
    (sourceCluster : leftSource.incidence.DeletedCluster) : Prop where
  recursiveTargetCluster_eq :
    (AllODeletion.disjointUnionToCMoleculeTargetIso leftDeletion
      rightDeletion boundsEq).incidenceIso.deletedClusterEquiv
        (RawIncidence.disjointUnionDeletedClusterInl
          leftTarget.incidence rightTarget.incidence
            (definition57AllODeletionCluster leftDeletion sourceCluster)) =
      definition57AllODeletionCluster
        (AllODeletion.disjointUnionToCMolecule leftDeletion rightDeletion
          boundsEq).deletion
        (RawIncidence.disjointUnionDeletedClusterInl
          leftSource.incidence rightSource.incidence sourceCluster)
  edgeMap_eq : ∀ edge :
      Definition57DeletedTargetClusterEdge leftSource sourceCluster,
    (AllODeletion.disjointUnionToCMoleculeTargetIso leftDeletion
      rightDeletion boundsEq).incidenceIso.edgeEquiv
        (RawIncidence.inlEdge leftTarget.incidence rightTarget.incidence
          (definition57AllODeletionEdgeMap leftDeletion edge.1)) =
      definition57AllODeletionEdgeMap
        (AllODeletion.disjointUnionToCMolecule leftDeletion rightDeletion
          boundsEq).deletion
        (RawIncidence.inlEdge leftSource.incidence rightSource.incidence edge.1)
  lineMap_eq : ∀ line : Definition57DeletedTargetClusterLine leftSource
      leftDeletion.source_wellFormed sourceCluster,
    (AllODeletion.disjointUnionToCMoleculeTargetIso leftDeletion
      rightDeletion boundsEq).incidenceIso.lineEquiv
        (RawIncidence.inlLine leftTarget.incidence rightTarget.incidence
          (leftDeletion.lineEquiv line.1)) =
      (AllODeletion.disjointUnionToCMolecule leftDeletion rightDeletion
        boundsEq).deletion.lineEquiv
        (RawIncidence.inlLine leftSource.incidence rightSource.incidence line.1)

/-- Right source-to-terminal counterpart of the exact unproved coherence
frontier, again with the terminal cluster fixed to the deletion image. -/
structure Definition57RightTerminalSummandSourceDeletionCoherence
    {leftSource leftTarget rightSource rightTarget : MoleculeData}
    (leftDeletion : AllODeletion leftSource leftTarget)
    (rightDeletion : AllODeletion rightSource rightTarget)
    (boundsEq : leftSource.layers.bounds = rightSource.layers.bounds)
    (sourceCluster : rightSource.incidence.DeletedCluster) : Prop where
  recursiveTargetCluster_eq :
    (AllODeletion.disjointUnionToCMoleculeTargetIso leftDeletion
      rightDeletion boundsEq).incidenceIso.deletedClusterEquiv
        (RawIncidence.disjointUnionDeletedClusterInr
          leftTarget.incidence rightTarget.incidence
            (definition57AllODeletionCluster rightDeletion sourceCluster)) =
      definition57AllODeletionCluster
        (AllODeletion.disjointUnionToCMolecule leftDeletion rightDeletion
          boundsEq).deletion
        (RawIncidence.disjointUnionDeletedClusterInr
          leftSource.incidence rightSource.incidence sourceCluster)
  edgeMap_eq : ∀ edge :
      Definition57DeletedTargetClusterEdge rightSource sourceCluster,
    (AllODeletion.disjointUnionToCMoleculeTargetIso leftDeletion
      rightDeletion boundsEq).incidenceIso.edgeEquiv
        (RawIncidence.inrEdge leftTarget.incidence rightTarget.incidence
          (definition57AllODeletionEdgeMap rightDeletion edge.1)) =
      definition57AllODeletionEdgeMap
        (AllODeletion.disjointUnionToCMolecule leftDeletion rightDeletion
          boundsEq).deletion
        (RawIncidence.inrEdge leftSource.incidence rightSource.incidence edge.1)
  lineMap_eq : ∀ line : Definition57DeletedTargetClusterLine rightSource
      rightDeletion.source_wellFormed sourceCluster,
    (AllODeletion.disjointUnionToCMoleculeTargetIso leftDeletion
      rightDeletion boundsEq).incidenceIso.lineEquiv
        (RawIncidence.inrLine leftTarget.incidence rightTarget.incidence
          (rightDeletion.lineEquiv line.1)) =
      (AllODeletion.disjointUnionToCMolecule leftDeletion rightDeletion
        boundsEq).deletion.lineEquiv
        (RawIncidence.inrLine leftSource.incidence rightSource.incidence line.1)

end

end Boltzmann.HardSphere
