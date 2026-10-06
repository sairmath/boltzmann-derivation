module

public import Boltzmann.HardSphere.Equation510ArbitraryReconstructionCanonicalIso
public import Boltzmann.HardSphere.ExactPenroseEquation510CanonicalDockingWitnessAtNaturality
public import Boltzmann.Molecule.ODeletionGlobalConfluence
public import Boltzmann.HardSphere.Section5PhysicalComponentPresentation
public import Boltzmann.HardSphere.SameLabelPairSwapInteraction

/-!
# The certified equation-(5.10) indicator is independent of its boundary choices

Two supplied boundaries for the same molecule can store different all-O
deletions, reconstructed carriers and orientations of joined pairs. Complete
confluence and the original source readers identify their actual physical
labels and raw interaction edges. A transported genuine interaction witness
supplies the target existential event, including reversed pair presentations.

The three literal factors are compared at the same full initial state and
selected truncated dynamics. The overlap-order factor retains its existing
certified schedule; no converse to the paper's literal precollision order,
boundary existence or unconditional interaction-context construction is
asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators NNReal

noncomputable section

private def boundaryChoice_identityRelabeling {ell : ℕ}
    (M : Definition57OneLayerMolecule ell) :
    Definition57OrderPreservingNonrootRelabeling M.molecule M.molecule where
  dataIso := MoleculeDataIso.refl M.molecule.data
  rootLabel_map := fun _ _ => rfl
  order_within_component := fun _ _ _ order => order

private theorem boundaryChoice_identityCluster {ell : ℕ}
    (M : Definition57OneLayerMolecule ell)
    (cluster : Definition57ExactCluster M.molecule) :
    definition57ExactEquation510UniformClusterEquiv
      (boundaryChoice_identityRelabeling M) cluster = cluster := by
  refine Quotient.inductionOn cluster ?_
  intro edge
  rfl

private theorem boundaryChoice_identitySkeleton {ell : ℕ}
    (M : Definition57OneLayerMolecule ell)
    (edge : M.molecule.data.incidence.CSkeletonEdge) :
    (boundaryChoice_identityRelabeling M).dataIso.incidenceIso.cSkeletonEdgeEquiv
      edge = edge := by
  apply Subtype.ext
  change Finset.map (Equiv.refl _).toEmbedding edge.1 = edge.1
  simp

private theorem boundaryChoice_reconstruction_iso
    {N ell : ℕ} {M : Definition57OneLayerMolecule ell}
    {firstCluster secondCluster : Definition57ExactCluster M.molecule}
    {first second : Definition53OneLayerCMolecule N ell}
    (firstReconstruction : Definition57ExactClusterReconstruction M firstCluster first)
    (secondReconstruction : Definition57ExactClusterReconstruction M secondCluster second)
    (sameCluster : firstCluster = secondCluster) :
    ∃ iso : MoleculeDataIso first.data second.data,
      (∀ line, second.particleLabel (iso.incidenceIso.lineEquiv line) =
        first.particleLabel line) ∧
      ∀ (firstEdge : first.data.incidence.Edge)
        (secondEdge : second.data.incidence.Edge),
        (firstReconstruction.deletedEdgeEquiv
            (first.data.incidence.maximalOvSegmentOf firstEdge)).1 =
          (secondReconstruction.deletedEdgeEquiv
            (second.data.incidence.maximalOvSegmentOf secondEdge)).1 →
        iso.incidenceIso.edgeEquiv firstEdge = secondEdge := by
  classical
  have ownerMap : definition57ExactEquation510UniformClusterEquiv
      (boundaryChoice_identityRelabeling M) firstCluster = secondCluster :=
    (boundaryChoice_identityCluster M firstCluster).trans sameCluster
  clear sameCluster
  cases ownerMap
  let identity := boundaryChoice_identityRelabeling M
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
  · intro firstEdge secondEdge same
    have targetReader :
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
      rw [boundaryChoice_identitySkeleton]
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

private theorem boundaryChoice_ambient_eq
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


private theorem boundaryChoice_joinedPair_event_imp
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (first second : Definition57ExactEquation510CarrierBoundary N ell M)
    (z0 : Definition51FullConfiguration d N)
    (pair : Definition57ExactJoinedClusterEdgePair M) :
    Definition57ExactJoinedPairInteractionEvent truncated M first z0 pair →
      Definition57ExactJoinedPairInteractionEvent truncated M second z0 pair := by
  rintro ⟨sourceWitness⟩
  let pair₁ := first.joinedPair pair
  let pair₂ := second.joinedPair pair
  have pairEq : Sym2.mk pair₁.first pair₁.second =
      Sym2.mk pair₂.first pair₂.second :=
    pair₁.pair_eq.symm.trans pair₂.pair_eq
  rcases Sym2.eq_iff.mp pairEq with aligned | reversed
  · obtain ⟨iso₁, labels₁, edges₁⟩ := boundaryChoice_reconstruction_iso
      (first.clusters.realizes pair₁.first.1)
      (second.clusters.realizes pair₂.first.1)
      (congrArg (fun endpoint : Definition57ExactClusterEdge M => endpoint.1) aligned.1)
    obtain ⟨iso₂, labels₂, edges₂⟩ := boundaryChoice_reconstruction_iso
      (first.clusters.realizes pair₁.second.1)
      (second.clusters.realizes pair₂.second.1)
      (congrArg (fun endpoint : Definition57ExactClusterEdge M => endpoint.1) aligned.2)
    have edge₁ := edges₁ pair₁.firstEdge pair₂.firstEdge (by
      rw [pair₁.firstEdge_eq, pair₂.firstEdge_eq]
      exact congrArg (fun endpoint : Definition57ExactClusterEdge M => endpoint.2.1) aligned.1)
    have edge₂ := edges₂ pair₁.secondEdge pair₂.secondEdge (by
      rw [pair₁.secondEdge_eq, pair₂.secondEdge_eq]
      exact congrArg (fun endpoint : Definition57ExactClusterEdge M => endpoint.2.1) aligned.2)
    have set₁ := section5ParticleSet_eq_of_labelMap iso₁ labels₁
    have set₂ := section5ParticleSet_eq_of_labelMap iso₂ labels₂
    let transported := definition57FixedInteractionContext_isoMap
      iso₁ set₁ labels₁ iso₂ set₂ labels₂ z0 sourceWitness.context
    have natural := definition53EdgeInteraction_isoMap_iff_sameLabels
      iso₁ set₁ labels₁ iso₂ set₂ labels₂ z0 sourceWitness.context
        pair₁.firstEdge pair₁.secondEdge
    rw [edge₁, edge₂] at natural
    exact ⟨{ context := transported, interaction := natural.mpr sourceWitness.interaction }⟩
  · obtain ⟨iso₁, labels₁, edges₁⟩ := boundaryChoice_reconstruction_iso
      (first.clusters.realizes pair₁.first.1)
      (second.clusters.realizes pair₂.second.1)
      (congrArg (fun endpoint : Definition57ExactClusterEdge M => endpoint.1) reversed.1)
    obtain ⟨iso₂, labels₂, edges₂⟩ := boundaryChoice_reconstruction_iso
      (first.clusters.realizes pair₁.second.1)
      (second.clusters.realizes pair₂.first.1)
      (congrArg (fun endpoint : Definition57ExactClusterEdge M => endpoint.1) reversed.2)
    have edge₁ := edges₁ pair₁.firstEdge pair₂.secondEdge (by
      rw [pair₁.firstEdge_eq, pair₂.secondEdge_eq]
      exact congrArg (fun endpoint : Definition57ExactClusterEdge M => endpoint.2.1) reversed.1)
    have edge₂ := edges₂ pair₁.secondEdge pair₂.firstEdge (by
      rw [pair₁.secondEdge_eq, pair₂.firstEdge_eq]
      exact congrArg (fun endpoint : Definition57ExactClusterEdge M => endpoint.2.1) reversed.2)
    have set₁ := section5ParticleSet_eq_of_labelMap iso₁ labels₁
    have set₂ := section5ParticleSet_eq_of_labelMap iso₂ labels₂
    let transported := definition57FixedInteractionContext_isoMap
      iso₁ set₁ labels₁ iso₂ set₂ labels₂ z0 sourceWitness.context
    have natural := definition53EdgeInteraction_isoMap_iff_sameLabels
      iso₁ set₁ labels₁ iso₂ set₂ labels₂ z0 sourceWitness.context
        pair₁.firstEdge pair₁.secondEdge
    rw [edge₁, edge₂] at natural
    exact ⟨{
      context := definition57FixedInteractionContext_swap transported
      interaction :=
        (definition53EdgeInteraction_swap_iff_sameLabels
          transported pair₂.secondEdge pair₂.firstEdge).mpr
          (natural.mpr sourceWitness.interaction)
    }⟩

/-- At the same full initial configuration and actual truncated dynamics,
the original certified equation-(5.10) indicator is independent of both
supplied reconstruction and joined-pair presentation choices. -/
theorem definition57ExactTruncatedMoleculeIndicator_boundary_eq
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (first second : Definition57ExactEquation510CarrierBoundary N ell M)
    (z0 : Definition51FullConfiguration d N) :
    definition57ExactTruncatedMoleculeIndicator truncated M first z0 =
      definition57ExactTruncatedMoleculeIndicator truncated M second z0 := by
  classical
  have clusters :
      (∏ cluster : Definition57ExactCluster M.molecule,
        definition53TruncatedMoleculeIndicator truncated
          (first.clusters.molecule cluster) z0) =
      ∏ cluster : Definition57ExactCluster M.molecule,
        definition53TruncatedMoleculeIndicator truncated
          (second.clusters.molecule cluster) z0 := by
    apply Finset.prod_congr rfl
    intro cluster _
    obtain ⟨iso, labels, _edges⟩ := boundaryChoice_reconstruction_iso
      (first.clusters.realizes cluster) (second.clusters.realizes cluster) rfl
    have events := section5TruncatedMoleculeEvent_iff_of_labelMap
      (truncated := truncated) iso labels z0
    unfold definition53TruncatedMoleculeIndicator
    rw [propext events]
  have pairs :
      (∏ pair : Definition57ExactJoinedClusterEdgePair M,
        definition57ExactJoinedPairInteractionIndicator truncated M first z0 pair) =
      ∏ pair : Definition57ExactJoinedClusterEdgePair M,
        definition57ExactJoinedPairInteractionIndicator truncated M second z0 pair := by
    apply Finset.prod_congr rfl
    intro pair _
    have events : Definition57ExactJoinedPairInteractionEvent truncated M first z0 pair ↔
        Definition57ExactJoinedPairInteractionEvent truncated M second z0 pair :=
      ⟨boundaryChoice_joinedPair_event_imp truncated M first second z0 pair,
        boundaryChoice_joinedPair_event_imp truncated M second first z0 pair⟩
    unfold definition57ExactJoinedPairInteractionIndicator
    rw [propext events]
  rw [definition57Equation510AtCertifiedBoundary,
    definition57Equation510AtCertifiedBoundary, clusters, pairs,
    boundaryChoice_ambient_eq first.ambient second.ambient]

end

end Boltzmann.HardSphere
