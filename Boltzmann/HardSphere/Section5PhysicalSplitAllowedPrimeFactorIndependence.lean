module

public import Boltzmann.HardSphere.Section5PhysicalSplitRetainedBoundary
public import Boltzmann.HardSphere.Equation510ArbitraryReconstructionCanonicalIso
public import Boltzmann.HardSphere.ExactPenroseEquation510CanonicalDockingWitnessAtNaturality
public import Boltzmann.Molecule.ODeletionGlobalConfluence
public import Boltzmann.HardSphere.Section5PhysicalComponentPresentation
public import Boltzmann.HardSphere.Section5PhysicalSplitAllowedPrimeDynamics
public import Boltzmann.HardSphere.ExactPenroseEquation510BoundaryChoiceIndependence
public import Boltzmann.HardSphere.SameLabelPairInteractionExistence

/-!
# Actual retained AL-prime factors and operators do not depend on boundary choices

For one actual physical split, the original oriented AL-prime source edges
identify the retained deleted endpoints and their cluster owners. Complete
all-O confluence compares the independently stored reconstruction targets.
The resulting full data isomorphisms preserve physical labels and the actual
raw interaction edges. The two original consumers compare the conditional
factors and their finite product with both supplied global context builders.

The three raw consumers instead transport genuine interaction-context
existence through those same-label isomorphisms. They compare the actual
factor and complete product at every full configuration without a global
builder. Equality of the certified equation-(5.10) indicator, exact ambient
chart and complete complement-preserving lift then compares the full raw
equation-(5.29) operator with the same associated transport. The proof uses
pointwise equality of the entire input function and does not invoke AE
context existence, compare different splits or prove equation (5.15).
-/

@[expose] public section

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
        dite_eq_left firstGood, dite_eq_left firstGood', dite_eq_left secondGood, dite_eq_left secondGood']
      exact natural.symm.trans independent
    · have secondBad' : ¬ second.allowedPrimeSecondClusterEvent index z0 :=
        fun event => secondGood (secondEvent.mpr event)
      simp only [Definition510Equation529RetainedBoundary.allowedPrimeInteraction,
        dite_eq_left firstGood, dite_eq_left firstGood', dite_eq_right secondGood, dite_eq_right secondBad']
  · have firstBad' : ¬ second.allowedPrimeFirstClusterEvent index z0 :=
      fun event => firstGood (firstEvent.mpr event)
    simp only [Definition510Equation529RetainedBoundary.allowedPrimeInteraction,
      dite_eq_right firstGood, dite_eq_right firstBad']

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

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Combinatorics
open scoped BigOperators NNReal

noncomputable section

private theorem rawBoundaryChoice_ambient_eq
    {N ell : ℕ} {M : Definition57OneLayerMolecule ell}
    (first second : Definition57ExactAmbientRealization N M) :
    first = second := by
  have particleSet_eq : first.particleSet = second.particleSet := by
    ext label
    constructor
    · intro hfirst
      obtain ⟨line, hline⟩ := first.lineLabelEquiv.surjective ⟨label, hfirst⟩
      have label_eq : (second.lineLabelEquiv line).1 = label := by
        apply Subtype.ext
        calc
          (second.lineLabelEquiv line).1.1 = M.molecule.labels line :=
            second.label_eq line
          _ = (first.lineLabelEquiv line).1.1 := (first.label_eq line).symm
          _ = label.1 := congrArg (fun value => value.1.1) hline
      rw [← label_eq]
      exact (second.lineLabelEquiv line).2
    · intro hsecond
      obtain ⟨line, hline⟩ := second.lineLabelEquiv.surjective ⟨label, hsecond⟩
      have label_eq : (first.lineLabelEquiv line).1 = label := by
        apply Subtype.ext
        calc
          (first.lineLabelEquiv line).1.1 = M.molecule.labels line :=
            first.label_eq line
          _ = (second.lineLabelEquiv line).1.1 := (second.label_eq line).symm
          _ = label.1 := congrArg (fun value => value.1.1) hline
      rw [← label_eq]
      exact (first.lineLabelEquiv line).2
  cases first with
  | mk firstParticleSet firstEquiv firstLabelEq =>
    cases second with
    | mk secondParticleSet secondEquiv secondLabelEq =>
      dsimp only at particleSet_eq
      subst secondParticleSet
      have equiv_eq : firstEquiv = secondEquiv := by
        apply Equiv.ext
        intro line
        apply Subtype.ext
        apply Subtype.ext
        exact (firstLabelEq line).trans (secondLabelEq line).symm
      subst secondEquiv
      rfl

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
  {rule : Definition51ModifiedEvolutionRule d N epsilon}
  (truncated : Definition53TruncatedPartialDynamicsRealization
    d N epsilon tau.1 parameters.Lambda parameters.Gamma rule)

/-- The actual raw AL-prime factor is independent of both supplied carrier
boundaries, without any everywhere-defined interaction-context choice. -/
theorem retainedAllowedPrimeNoninteractionFactorOfDynamics_boundary_eq
    (index : Definition510AllowedPrimeIndex
      (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N
      parameters.Lambda split.two_le_Lambda split.source.2.1)
    (z0 : Definition51FullConfiguration d N) :
    split.retainedAllowedPrimeNoninteractionFactorOfDynamics
        regular small boundary₁ truncated index z0 =
      split.retainedAllowedPrimeNoninteractionFactorOfDynamics
        regular small boundary₂ truncated index z0 := by
  classical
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
  have set₁ := section5ParticleSet_eq_of_labelMap iso₁ labels₁
  have set₂ := section5ParticleSet_eq_of_labelMap iso₂ labels₂
  have events := definition53_exists_edgeInteraction_isoMap_iff_sameLabels
    (truncated := truncated) iso₁ set₁ labels₁ iso₂ set₂ labels₂ z0
    pair₁.firstEdge pair₁.secondEdge
  rw [edge₁, edge₂] at events
  change
    1 - penroseEventIndicator
      (∃ context : Definition57FixedInteractionContext truncated
        (boundary₁.clusters.molecule pair₁.first.1)
        (boundary₁.clusters.molecule pair₁.second.1) z0,
        Definition53EdgeInteraction context.toDefinition53InteractionContext
          pair₁.firstEdge pair₁.secondEdge) =
    1 - penroseEventIndicator
      (∃ context : Definition57FixedInteractionContext truncated
        (boundary₂.clusters.molecule pair₂.first.1)
        (boundary₂.clusters.molecule pair₂.second.1) z0,
        Definition53EdgeInteraction context.toDefinition53InteractionContext
          pair₂.firstEdge pair₂.secondEdge)
  rw [propext events]

/-- The complete original raw AL-prime product is independent of carrier
boundary choices at every full initial configuration. -/
theorem retainedAllowedPrimeNoninteractionMultiplierOfDynamics_boundary_eq
    (z0 : Definition51FullConfiguration d N) :
    split.retainedAllowedPrimeNoninteractionMultiplierOfDynamics
        regular small boundary₁ truncated z0 =
      split.retainedAllowedPrimeNoninteractionMultiplierOfDynamics
        regular small boundary₂ truncated z0 := by
  classical
  unfold retainedAllowedPrimeNoninteractionMultiplierOfDynamics
  apply Finset.prod_congr rfl
  intro index _
  exact split.retainedAllowedPrimeNoninteractionFactorOfDynamics_boundary_eq
    regular small boundary₁ boundary₂ truncated index z0

/-- With the same associated transport, the full raw equation-(5.29)
operator is independent of supplied carrier-boundary choices pointwise. -/
theorem retainedEquation529OperatorOfDynamics_boundary_eq
    (associated : Definition57AssociatedTransportRealization d ell
      (definition510Equation526PhysicalRegularSplitRetainedOneLayerMolecule
        split regular) epsilon tau)
    (f : Definition57Function (Definition51FullConfiguration d N))
    (z0 : Definition51FullConfiguration d N) :
    split.retainedEquation529OperatorOfDynamics
        regular small boundary₁ truncated associated f z0 =
      split.retainedEquation529OperatorOfDynamics
        regular small boundary₂ truncated associated f z0 := by
  let M := definition510Equation526PhysicalRegularSplitRetainedOneLayerMolecule
    split regular
  let transport : Definition57ExactAmbientRealization N M →
      Definition57LinearOperator (Definition51FullConfiguration d N) :=
    fun ambient =>
      let chart := finiteLabelConfigurationEquiv
        (ambient.lineLabelEquiv.symm.trans Identity.equivFin)
      Definition510Equation529RetainedBoundary.liftPartialLinearOperator
        ambient.particleSet
        (definition57ConjugateLinearOperator chart.symm
          associated.transportOperator)
  have transports : transport boundary₁.ambient = transport boundary₂.ambient :=
    congrArg transport (rawBoundaryChoice_ambient_eq boundary₁.ambient boundary₂.ambient)
  have inputs :
      (fun z => definition57ExactTruncatedMoleculeIndicator truncated M boundary₁ z *
        (split.retainedAllowedPrimeNoninteractionMultiplierOfDynamics
          regular small boundary₁ truncated z * f z)) =
      (fun z => definition57ExactTruncatedMoleculeIndicator truncated M boundary₂ z *
        (split.retainedAllowedPrimeNoninteractionMultiplierOfDynamics
          regular small boundary₂ truncated z * f z)) := by
    funext z
    rw [definition57ExactTruncatedMoleculeIndicator_boundary_eq
      truncated M boundary₁ boundary₂ z,
      split.retainedAllowedPrimeNoninteractionMultiplierOfDynamics_boundary_eq
        regular small boundary₁ boundary₂ truncated z]
  change (-1 : ℝ) ^ split.source.2.1.1.card *
      transport boundary₁.ambient
        (fun z => definition57ExactTruncatedMoleculeIndicator truncated M boundary₁ z *
          (split.retainedAllowedPrimeNoninteractionMultiplierOfDynamics
            regular small boundary₁ truncated z * f z)) z0 =
    (-1 : ℝ) ^ split.source.2.1.1.card *
      transport boundary₂.ambient
        (fun z => definition57ExactTruncatedMoleculeIndicator truncated M boundary₂ z *
          (split.retainedAllowedPrimeNoninteractionMultiplierOfDynamics
            regular small boundary₂ truncated z * f z)) z0
  rw [transports]
  exact congrArg
    (fun input => (-1 : ℝ) ^ split.source.2.1.1.card *
      transport boundary₂.ambient input z0) inputs

end Definition510Equation525526PhysicalSplitBoundary

end

end Boltzmann.HardSphere
