import Boltzmann.HardSphere.Section5PhysicalSplitRetainedBoundary
import Boltzmann.HardSphere.Equation510ArbitraryReconstructionCanonicalIso
import Boltzmann.HardSphere.ExactPenroseEquation510CanonicalDockingWitnessAtNaturality
import Boltzmann.Molecule.ODeletionGlobalConfluence
import Boltzmann.HardSphere.Section5PhysicalComponentPresentation

/-!
# Actual retained AL-prime factors do not depend on reconstruction choices

For one actual physical split, the original oriented AL-prime source edges
determine the retained deleted endpoints and their cluster owners. Complete
all-O confluence compares the independently stored reconstruction targets.
The resulting full data isomorphisms preserve physical labels and the actual
raw interaction edges. Same-label dynamics and reduction-witness independence
then compare the original conditional factors, including their neutral values
off cluster support, and hence their literal equation-(5.29) product.

Both original event-conditional context builders remain inputs. This does not
construct composed admissibility, compare different splits or prove (5.15).
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Combinatorics

noncomputable section

private def retainedFactor_identityRelabeling {ell : ℕ}
    (M : Definition57OneLayerMolecule ell) :
    Definition57OrderPreservingNonrootRelabeling M.molecule M.molecule where
  dataIso := MoleculeDataIso.refl M.molecule.data
  rootLabel_map := fun _ _ => rfl
  order_within_component := fun _ _ _ order => order

private theorem retainedFactor_identityCluster {ell : ℕ}
    (M : Definition57OneLayerMolecule ell)
    (cluster : Definition57ExactCluster M.molecule) :
    definition57ExactEquation510UniformClusterEquiv
      (retainedFactor_identityRelabeling M) cluster = cluster := by
  refine Quotient.inductionOn cluster ?_
  intro edge
  rfl

private theorem retainedFactor_identitySkeleton {ell : ℕ}
    (M : Definition57OneLayerMolecule ell)
    (edge : M.molecule.data.incidence.CSkeletonEdge) :
    (retainedFactor_identityRelabeling M).dataIso.incidenceIso.cSkeletonEdgeEquiv
      edge = edge := by
  apply Subtype.ext
  change Finset.map (Equiv.refl _).toEmbedding edge.1 = edge.1
  simp

private theorem retainedFactor_reconstruction_iso
    {N ell : ℕ} {M : Definition57OneLayerMolecule ell}
    {firstCluster secondCluster : Definition57ExactCluster M.molecule}
    {first second : Definition53OneLayerCMolecule N ell}
    (firstReconstruction : Definition57ExactClusterReconstruction M firstCluster first)
    (secondReconstruction : Definition57ExactClusterReconstruction M secondCluster second)
    (firstEdge : first.data.incidence.Edge)
    (secondEdge : second.data.incidence.Edge)
    (same : (firstReconstruction.deletedEdgeEquiv
        (first.data.incidence.maximalOvSegmentOf firstEdge)).1 =
      (secondReconstruction.deletedEdgeEquiv
        (second.data.incidence.maximalOvSegmentOf secondEdge)).1) :
    ∃ iso : MoleculeDataIso first.data second.data,
      (∀ line, second.particleLabel (iso.incidenceIso.lineEquiv line) =
        first.particleLabel line) ∧
      iso.incidenceIso.edgeEquiv firstEdge = secondEdge := by
  classical
  have owners : firstCluster = secondCluster :=
    definition57ExactDeletedEdgeBelongsToCluster_unique M _
      (firstReconstruction.deletedEdgeEquiv
        (first.data.incidence.maximalOvSegmentOf firstEdge)).2
      (same.symm ▸ (secondReconstruction.deletedEdgeEquiv
        (second.data.incidence.maximalOvSegmentOf secondEdge)).2)
  have ownerMap : definition57ExactEquation510UniformClusterEquiv
      (retainedFactor_identityRelabeling M) firstCluster = secondCluster :=
    (retainedFactor_identityCluster M firstCluster).trans owners
  clear owners
  cases ownerMap
  let identity := retainedFactor_identityRelabeling M
  let witness : Definition57ExactCanonicalDockingWitnessAt
      firstReconstruction.globalDeletion secondReconstruction.globalDeletion identity := {
    normalForm := Classical.choice
      (allODeletionIsoNormalFormCriterion_proved identity.dataIso
        firstReconstruction.globalDeletion.deletion
        secondReconstruction.globalDeletion.deletion)
  }
  let middle := witness.reconstructionDataIso firstCluster
  let iso := (firstReconstruction.canonicalDataIso.trans middle).trans
    secondReconstruction.canonicalDataIso.symm
  refine ⟨iso, ?_, ?_⟩
  · intro line
    apply Subtype.ext
    let sourceLine := firstReconstruction.canonicalDataIso.incidenceIso.lineEquiv line
    let targetLine := middle.incidenceIso.lineEquiv sourceLine
    have sourceLabel := firstReconstruction.canonicalDataIso_physicalLabel line
    have targetLabel := secondReconstruction.canonicalDataIso_physicalLabel
      (secondReconstruction.canonicalDataIso.incidenceIso.lineEquiv.symm targetLine)
    simp only [Equiv.apply_symm_apply] at targetLabel
    change (first.particleLabel line).1 = M.molecule.labels
      (definition57ExactClusterSourceLine M firstReconstruction.globalDeletion
        firstCluster sourceLine) at sourceLabel
    change (second.particleLabel
      (secondReconstruction.canonicalDataIso.incidenceIso.lineEquiv.symm targetLine)).1 =
      M.molecule.labels (definition57ExactClusterSourceLine M
        secondReconstruction.globalDeletion
        (definition57ExactEquation510UniformClusterEquiv identity firstCluster)
        targetLine) at targetLabel
    have lineReader := witness.reconstructionDataIso_sourceLine firstCluster sourceLine
    change definition57ExactClusterSourceLine M secondReconstruction.globalDeletion
        (definition57ExactEquation510UniformClusterEquiv identity firstCluster)
        targetLine =
      definition57ExactClusterSourceLine M firstReconstruction.globalDeletion
        firstCluster sourceLine at lineReader
    exact targetLabel.trans ((congrArg M.molecule.labels lineReader).trans sourceLabel.symm)
  · have targetReader :
        secondReconstruction.deletedEdgeEquiv
          (second.data.incidence.maximalOvSegmentOf secondEdge) =
        definition57ExactClusterDeletedEdgeEquiv identity.dataIso.incidenceIso
          firstCluster (firstReconstruction.deletedEdgeEquiv
            (first.data.incidence.maximalOvSegmentOf firstEdge)) := by
      apply Subtype.ext
      change (secondReconstruction.deletedEdgeEquiv
          (second.data.incidence.maximalOvSegmentOf secondEdge)).1 =
        identity.dataIso.incidenceIso.cSkeletonEdgeEquiv
          (firstReconstruction.deletedEdgeEquiv
            (first.data.incidence.maximalOvSegmentOf firstEdge)).1
      rw [retainedFactor_identitySkeleton]
      exact same.symm
    have raw := witness.reconstructionRawEdge_eq firstCluster
      (firstReconstruction.deletedEdgeEquiv
        (first.data.incidence.maximalOvSegmentOf firstEdge))
      (firstReconstruction.canonicalDataIso.incidenceIso.edgeEquiv firstEdge)
      (secondReconstruction.canonicalDataIso.incidenceIso.edgeEquiv secondEdge)
      (firstReconstruction.canonicalDataIso_sourceDeletedEdge firstEdge)
      ((secondReconstruction.canonicalDataIso_sourceDeletedEdge secondEdge).trans targetReader)
    apply secondReconstruction.canonicalDataIso.incidenceIso.edgeEquiv.injective
    change secondReconstruction.canonicalDataIso.incidenceIso.edgeEquiv
        (secondReconstruction.canonicalDataIso.incidenceIso.edgeEquiv.symm
          (middle.incidenceIso.edgeEquiv
            (firstReconstruction.canonicalDataIso.incidenceIso.edgeEquiv firstEdge))) = _
    rw [Equiv.apply_symm_apply]
    exact raw.symm

namespace Definition510Equation525526PhysicalSplitBoundary

variable {N ell s d : ℕ} {parameters : Definition57Parameters}
  {s_le_N : s ≤ N} {epsilon : ℝ} {tau : PositiveLayerWidth}
  (split : Definition510Equation525526PhysicalSplitBoundary
    N ell s parameters s_le_N)
  (regular : Definition57PhysicalExactIsFRepresentative parameters ell s
    split.realization.retainedWithExternalRoots)
  (small : (definition510RootedTruncatedPenroseData
    (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N).AllRootComponentsSmall
      parameters.Lambda split.source.2.1.1)
  (boundary₁ boundary₂ : Definition57ExactEquation510CarrierBoundary N ell
    (definition510Equation526PhysicalRegularSplitRetainedOneLayerMolecule
      split regular))
  (rule : Definition51ModifiedEvolutionRule d N epsilon)
  (truncated : Definition53TruncatedPartialDynamicsRealization
    d N epsilon tau.1 parameters.Lambda parameters.Gamma rule)
  (associated : Definition57AssociatedTransportRealization d ell
    (definition510Equation526PhysicalRegularSplitRetainedOneLayerMolecule
      split regular) epsilon tau)
  (context₁ : ∀ (z0 : Definition51FullConfiguration d N)
    (index : Definition510AllowedPrimeIndex
      (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N
      parameters.Lambda split.two_le_Lambda split.source.2.1),
    Definition53TruncatedMoleculeEvent truncated
      (boundary₁.clusters.molecule
        (split.retainedAllowedPrimePair regular small boundary₁.clusters index).first.1) z0 →
    Definition53TruncatedMoleculeEvent truncated
      (boundary₁.clusters.molecule
        (split.retainedAllowedPrimePair regular small boundary₁.clusters index).second.1) z0 →
    Definition57FixedInteractionContext truncated
      (boundary₁.clusters.molecule
        (split.retainedAllowedPrimePair regular small boundary₁.clusters index).first.1)
      (boundary₁.clusters.molecule
        (split.retainedAllowedPrimePair regular small boundary₁.clusters index).second.1) z0)
  (context₂ : ∀ (z0 : Definition51FullConfiguration d N)
    (index : Definition510AllowedPrimeIndex
      (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N
      parameters.Lambda split.two_le_Lambda split.source.2.1),
    Definition53TruncatedMoleculeEvent truncated
      (boundary₂.clusters.molecule
        (split.retainedAllowedPrimePair regular small boundary₂.clusters index).first.1) z0 →
    Definition53TruncatedMoleculeEvent truncated
      (boundary₂.clusters.molecule
        (split.retainedAllowedPrimePair regular small boundary₂.clusters index).second.1) z0 →
    Definition57FixedInteractionContext truncated
      (boundary₂.clusters.molecule
        (split.retainedAllowedPrimePair regular small boundary₂.clusters index).first.1)
      (boundary₂.clusters.molecule
        (split.retainedAllowedPrimePair regular small boundary₂.clusters index).second.1) z0)

private theorem retainedFactor_interaction_iff
    (index : Definition510AllowedPrimeIndex
      (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N
      parameters.Lambda split.two_le_Lambda split.source.2.1)
    (z0 : Definition51FullConfiguration d N) :
    (split.retainedEquation529Boundary regular small boundary₁ rule
      truncated associated context₁).allowedPrimeInteraction index z0 ↔
    (split.retainedEquation529Boundary regular small boundary₂ rule
      truncated associated context₂).allowedPrimeInteraction index z0 := by
  classical
  let first := split.retainedEquation529Boundary regular small boundary₁ rule
    truncated associated context₁
  let second := split.retainedEquation529Boundary regular small boundary₂ rule
    truncated associated context₂
  let pair₁ := split.retainedAllowedPrimePair regular small boundary₁.clusters index
  let pair₂ := split.retainedAllowedPrimePair regular small boundary₂.clusters index
  obtain ⟨iso₁, labels₁, edge₁⟩ := retainedFactor_reconstruction_iso
    (boundary₁.clusters.realizes pair₁.first.1)
    (boundary₂.clusters.realizes pair₂.first.1) pair₁.firstEdge pair₂.firstEdge (by
      rw [pair₁.firstEdge_eq, pair₂.firstEdge_eq]
      apply split.retainedSourceDeletedEdgeEmbedding.injective
      exact (split.retainedAllowedPrimePair_first_source regular small boundary₁.clusters index).trans
        (split.retainedAllowedPrimePair_first_source regular small boundary₂.clusters index).symm)
  obtain ⟨iso₂, labels₂, edge₂⟩ := retainedFactor_reconstruction_iso
    (boundary₁.clusters.realizes pair₁.second.1)
    (boundary₂.clusters.realizes pair₂.second.1) pair₁.secondEdge pair₂.secondEdge (by
      rw [pair₁.secondEdge_eq, pair₂.secondEdge_eq]
      apply split.retainedSourceDeletedEdgeEmbedding.injective
      exact (split.retainedAllowedPrimePair_second_source regular small boundary₁.clusters index).trans
        (split.retainedAllowedPrimePair_second_source regular small boundary₂.clusters index).symm)
  have firstEvent : first.allowedPrimeFirstClusterEvent index z0 ↔
      second.allowedPrimeFirstClusterEvent index z0 :=
    section5TruncatedMoleculeEvent_iff_of_labelMap iso₁ labels₁ z0
  have secondEvent : first.allowedPrimeSecondClusterEvent index z0 ↔
      second.allowedPrimeSecondClusterEvent index z0 :=
    section5TruncatedMoleculeEvent_iff_of_labelMap iso₂ labels₂ z0
  change first.allowedPrimeInteraction index z0 ↔ second.allowedPrimeInteraction index z0
  by_cases firstGood : first.allowedPrimeFirstClusterEvent index z0
  · have firstGood' := firstEvent.mp firstGood
    by_cases secondGood : first.allowedPrimeSecondClusterEvent index z0
    · have secondGood' := secondEvent.mp secondGood
      have set₁ := section5ParticleSet_eq_of_labelMap iso₁ labels₁
      have set₂ := section5ParticleSet_eq_of_labelMap iso₂ labels₂
      let context := first.interactionContext z0 index firstGood secondGood
      let targetContext := second.interactionContext z0 index firstGood' secondGood'
      let transported := definition57FixedInteractionContext_isoMap
        iso₁ set₁ labels₁ iso₂ set₂ labels₂ z0 context
      have natural := definition53EdgeInteraction_isoMap_iff_sameLabels
        iso₁ set₁ labels₁ iso₂ set₂ labels₂ z0 context pair₁.firstEdge pair₁.secondEdge
      rw [edge₁, edge₂] at natural
      have independent := definition57FixedInteractionContext_edgeInteraction_iff
        transported targetContext pair₂.firstEdge pair₂.secondEdge
      rw [Definition510Equation529RetainedBoundary.allowedPrimeInteraction,
        Definition510Equation529RetainedBoundary.allowedPrimeInteraction,
        dif_pos firstGood, dif_pos firstGood', dif_pos secondGood, dif_pos secondGood']
      exact natural.symm.trans independent
    · have secondBad' : ¬ second.allowedPrimeSecondClusterEvent index z0 :=
        fun event => secondGood (secondEvent.mpr event)
      simp only [Definition510Equation529RetainedBoundary.allowedPrimeInteraction,
        dif_pos firstGood, dif_pos firstGood', dif_neg secondGood, dif_neg secondBad']
  · have firstBad' : ¬ second.allowedPrimeFirstClusterEvent index z0 :=
      fun event => firstGood (firstEvent.mpr event)
    simp only [Definition510Equation529RetainedBoundary.allowedPrimeInteraction,
      dif_neg firstGood, dif_neg firstBad']

/-- The original total noninteraction factor is independent of the two
stored reconstruction families and their conditional context choices. -/
theorem retainedEquation529Boundary_allowedPrimeNoninteractionFactor_eq
    (index : Definition510AllowedPrimeIndex
      (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N
      parameters.Lambda split.two_le_Lambda split.source.2.1)
    (z0 : Definition51FullConfiguration d N) :
    (split.retainedEquation529Boundary regular small boundary₁ rule
      truncated associated context₁).allowedPrimeNoninteractionFactor index z0 =
    (split.retainedEquation529Boundary regular small boundary₂ rule
      truncated associated context₂).allowedPrimeNoninteractionFactor index z0 := by
  rw [← Definition510Equation529RetainedBoundary.one_sub_allowedPrimeInteractionIndicator_eq_noninteractionFactor,
    ← Definition510Equation529RetainedBoundary.one_sub_allowedPrimeInteractionIndicator_eq_noninteractionFactor]
  have events := retainedFactor_interaction_iff split regular small boundary₁ boundary₂
    rule truncated associated context₁ context₂ index z0
  unfold Definition510Equation529RetainedBoundary.allowedPrimeInteractionIndicator
    penroseEventIndicator
  rw [propext events]

/-- The literal finite AL-prime multiplier in equation (5.29) is unchanged
by reconstruction and conditional-context choices for this actual split. -/
theorem retainedEquation529Boundary_allowedPrimeNoninteractionMultiplier_eq
    (z0 : Definition51FullConfiguration d N) :
    (split.retainedEquation529Boundary regular small boundary₁ rule
      truncated associated context₁).allowedPrimeNoninteractionMultiplier z0 =
    (split.retainedEquation529Boundary regular small boundary₂ rule
      truncated associated context₂).allowedPrimeNoninteractionMultiplier z0 := by
  rw [Definition510Equation529RetainedBoundary.allowedPrimeNoninteractionMultiplier_eq_product,
    Definition510Equation529RetainedBoundary.allowedPrimeNoninteractionMultiplier_eq_product]
  apply Finset.prod_congr rfl
  intro index _
  exact split.retainedEquation529Boundary_allowedPrimeNoninteractionFactor_eq
    regular small boundary₁ boundary₂ rule truncated associated context₁ context₂ index z0

end Definition510Equation525526PhysicalSplitBoundary

end

end Boltzmann.HardSphere
