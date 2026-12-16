module

public import Boltzmann.HardSphere.RootedPenroseCreationClusterCounts
public import Boltzmann.HardSphere.ODeletionExactClusterRecollision
public import Boltzmann.HardSphere.CMoleculeExactClusterRecollision

/-!
# Recollision counts along a Penrose creation trace

The all-O-deleted C-skeleton is invariant under every certified O-creation.
This file iterates the carrier-exact one-step multigraph comparison and then
identifies the initial cluster with its complete component in the base
C-molecule.  It proves the recollision-number half of the Lemma-5.5
component bounds for every exact target cluster.
-/

@[expose] public section

namespace Boltzmann.Molecule

open Boltzmann.HardSphere

noncomputable section

namespace OCreation

/-- Exact cluster recollision number is invariant under one certified
O-creation. -/
theorem exactClusterRecollisionNumber_eq
    {source target : LabeledMolecule}
    (creation : OCreation source.data target.data)
    (cluster : Definition57ExactCluster source) :
    definition57ExactClusterRecollisionNumber source cluster =
      definition57ExactClusterRecollisionNumber target
        (creation.deletedClusterEquiv cluster) := by
  have h := ODeletion.exactClusterRecollisionNumber_eq creation
    (creation.deletedClusterEquiv cluster)
  simpa [OCreation.deletedClusterEquiv] using h.symm

end OCreation

namespace LabeledOCreation

/-- Label preservation does not change the exact one-step recollision
transport. -/
theorem exactClusterRecollisionNumber_eq
    {source target : LabeledMolecule}
    (created : LabeledOCreation source target)
    (cluster : Definition57ExactCluster source) :
    definition57ExactClusterRecollisionNumber source cluster =
      definition57ExactClusterRecollisionNumber target
        (created.deletedClusterEquiv cluster) :=
  created.creation.exactClusterRecollisionNumber_eq cluster

end LabeledOCreation

end

end Boltzmann.Molecule

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

namespace LabeledOCreationChain

/-- Exact cluster recollision number is invariant along an arbitrary finite
chain of certified label-preserving O-creations. -/
theorem exactClusterRecollisionNumber_eq
    {start target : LabeledMolecule}
    (chain : LabeledOCreationChain start target)
    (cluster : Definition57ExactCluster start) :
    definition57ExactClusterRecollisionNumber start cluster =
      definition57ExactClusterRecollisionNumber target
        (chain.deletedClusterEquiv cluster) := by
  induction chain with
  | nil => rfl
  | @snoc current final prior created ih =>
      exact ih.trans
        (created.exactClusterRecollisionNumber_eq
          (prior.deletedClusterEquiv cluster))

end LabeledOCreationChain

namespace Definition510CreationTrace

variable {N ell : ℕ} {base : Definition55FullOneLayerCMolecule N ell}
  {G : Finset (Definition510PossibleOverlap base)}
  {schedule : Definition510OverlapSchedule base G}
  {target : LabeledMolecule}

/-- Exact target-cluster recollision number equals the Definition-3.13
recollision number of its corresponding complete component in the base
C-molecule. -/
theorem targetExactClusterRecollisionNumber_eq_baseComponentRecollisionNumber
    (trace : Definition510CreationTrace base G schedule target)
    (cluster : Definition57ExactCluster target) :
    definition57ExactClusterRecollisionNumber target cluster =
      base.1.data.incidence.moleculeComponentRecollisionNumber
        base.1.wellFormed.bondOrientation
        (trace.baseClusterEquivTargetDeletedCluster.symm cluster) := by
  let baseCluster := trace.chain.deletedClusterEquiv.symm cluster
  have hchain := trace.chain.exactClusterRecollisionNumber_eq baseCluster
  have hbase :=
    definition57ExactClusterRecollisionNumber_eq_component_of_isCMolecule
      (definition510BaseLabeledMolecule base) base.1.isCMolecule baseCluster
  have htransport : trace.chain.deletedClusterEquiv baseCluster = cluster := by
    exact trace.chain.deletedClusterEquiv.apply_symm_apply cluster
  rw [htransport] at hchain
  change definition57ExactClusterRecollisionNumber
      (definition510BaseLabeledMolecule base) baseCluster =
    base.1.data.incidence.moleculeComponentRecollisionNumber
      base.1.wellFormed.bondOrientation
      (trace.baseClusterEquivTargetDeletedCluster.symm cluster) at hbase
  exact hchain.symm.trans hbase

/-- The recollision cap on every exact base component transfers to every
exact target cluster of the creation trace. -/
theorem targetExactClusterRecollisionNumber_le_of_baseComponentsBounded
    (trace : Definition510CreationTrace base G schedule target)
    {Lambda Gamma : ℕ}
    (hbounded : Definition55AllComponentsBounded
      (Lambda := Lambda) (Gamma := Gamma) base)
    (cluster : Definition57ExactCluster target) :
    definition57ExactClusterRecollisionNumber target cluster ≤
      (Gamma : ℤ) := by
  rw [trace
    |>.targetExactClusterRecollisionNumber_eq_baseComponentRecollisionNumber]
  exact (hbounded
    (trace.baseClusterEquivTargetDeletedCluster.symm cluster)).2

end Definition510CreationTrace

end

end Boltzmann.HardSphere
