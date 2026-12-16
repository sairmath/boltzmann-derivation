module

public import Boltzmann.HardSphere.Section5RestrictedActualEdges
public import Boltzmann.HardSphere.ComponentRestrictionJoinedPairPresentation
public import Boltzmann.HardSphere.Section5ActualAEJoinedPairPresentation

/-!
# Actual timed contacts on the original restricted joined pairs

The published owned-edge presentation dichotomy supplies both orientations.
The same restricted-cluster isomorphisms now transport actual interaction
contexts and precollision at the unchanged time, after exact raw-edge
identification. No total dynamics or supplied event compatibility is used.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule Boltzmann.Molecule.ComponentRestrictionConstruction
open scoped NNReal
noncomputable section

variable {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (Lambda Gamma : ℕ) (tau : ℝ≥0) (initial : Definition51FullConfiguration d N)

private def timedPair (first second : Definition53OneLayerCMolecule N ell)
    (left : first.data.incidence.Edge) (right : second.data.incidence.Edge) (time : ℝ≥0) : Prop :=
  ∃ disjoint : Disjoint first.particleSet second.particleSet,
    ∃ context : EdgeContext hd positive Lambda Gamma tau ⟨first, second, disjoint⟩ initial,
      EdgeInteraction context left right ∧ EdgePrecollisionAt context left right time

private theorem timedPair_iso
    {first second first' second' : Definition53OneLayerCMolecule N ell}
    (leftIso : MoleculeDataIso first.data first'.data)
    (leftLabels : ∀ line, first'.particleLabel (leftIso.incidenceIso.lineEquiv line) = first.particleLabel line)
    (rightIso : MoleculeDataIso second.data second'.data)
    (rightLabels : ∀ line, second'.particleLabel (rightIso.incidenceIso.lineEquiv line) = second.particleLabel line)
    (left : first.data.incidence.Edge) (right : second.data.incidence.Edge) (time : ℝ≥0) :
    timedPair hd positive Lambda Gamma tau initial first second left right time ↔
      timedPair hd positive Lambda Gamma tau initial first' second'
        (leftIso.incidenceIso.edgeEquiv left) (rightIso.incidenceIso.edgeEquiv right) time := by
  have leftSet := section5ParticleSet_eq_of_labelMap leftIso leftLabels
  have rightSet := section5ParticleSet_eq_of_labelMap rightIso rightLabels
  constructor
  · rintro ⟨disjoint, active⟩
    have disjoint' : Disjoint first'.particleSet second'.particleSet := by rwa [leftSet, rightSet]
    exact ⟨disjoint', (exists_interaction_contact_iso
      (source := ⟨first, second, disjoint⟩) (target := ⟨first', second', disjoint'⟩)
      leftIso leftLabels rightIso rightLabels left right time).mp active⟩
  · rintro ⟨disjoint, active⟩
    have disjoint' : Disjoint first.particleSet second.particleSet := by rwa [← leftSet, ← rightSet]
    exact ⟨disjoint', (exists_interaction_contact_iso
      (source := ⟨first, second, disjoint'⟩) (target := ⟨first', second', disjoint⟩)
      leftIso leftLabels rightIso rightLabels left right time).mpr active⟩

private theorem timedPair_swap (first second : Definition53OneLayerCMolecule N ell)
    (left : first.data.incidence.Edge) (right : second.data.incidence.Edge) (time : ℝ≥0) :
    timedPair hd positive Lambda Gamma tau initial first second left right time ↔
      timedPair hd positive Lambda Gamma tau initial second first right left time := by
  constructor
  · rintro ⟨disjoint, active⟩
    exact ⟨disjoint.symm, (exists_interaction_contact_swap hd positive Lambda Gamma tau initial
      ⟨first, second, disjoint⟩ left right time).mp active⟩
  · rintro ⟨disjoint, active⟩
    exact ⟨disjoint.symm, (exists_interaction_contact_swap hd positive Lambda Gamma tau initial
      ⟨second, first, disjoint⟩ right left time).mp active⟩

variable (M : Definition57OneLayerMolecule ell)
  (selected : Finset M.molecule.data.incidence.MoleculeComponent)
  (globalDeletion : AllODeletedCMolecule M.molecule.data)
  (localDeletion : AllODeletedCMolecule (restrictedActualOneLayer M selected).molecule.data)
  (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)

local notation "localBoundary" => restrictedActualLocalBoundary M selected localDeletion bounds
local notation "originalBoundary" => restrictedActualGlobalBoundary M globalDeletion bounds
local notation "restriction" => canonicalComponentRestrictionRealization M.molecule.wellFormed selected

private theorem endpointPair_timed_iff
    (localFirst localSecond : Definition57ExactClusterEdge (restrictedActualOneLayer M selected))
    (originalFirst originalSecond : Definition57ExactClusterEdge M)
    (firstOwned : originalFirst = definition57ExactClusterEdgeEmbeddingSelectedSource
      (source := M) (target := restrictedActualOneLayer M selected) restriction localFirst)
    (secondOwned : originalSecond = definition57ExactClusterEdgeEmbeddingSelectedSource
      (source := M) (target := restrictedActualOneLayer M selected) restriction localSecond)
    (localLeft : ((localBoundary).clusters.molecule localFirst.1).data.incidence.Edge)
    (localRight : ((localBoundary).clusters.molecule localSecond.1).data.incidence.Edge)
    (originalLeft : ((originalBoundary).clusters.molecule originalFirst.1).data.incidence.Edge)
    (originalRight : ((originalBoundary).clusters.molecule originalSecond.1).data.incidence.Edge)
    (localLeftRead : ((localBoundary).clusters.realizes localFirst.1).deletedEdgeEquiv
      (((localBoundary).clusters.molecule localFirst.1).data.incidence.maximalOvSegmentOf localLeft) = localFirst.2)
    (localRightRead : ((localBoundary).clusters.realizes localSecond.1).deletedEdgeEquiv
      (((localBoundary).clusters.molecule localSecond.1).data.incidence.maximalOvSegmentOf localRight) = localSecond.2)
    (originalLeftRead : ((originalBoundary).clusters.realizes originalFirst.1).deletedEdgeEquiv
      (((originalBoundary).clusters.molecule originalFirst.1).data.incidence.maximalOvSegmentOf originalLeft) = originalFirst.2)
    (originalRightRead : ((originalBoundary).clusters.realizes originalSecond.1).deletedEdgeEquiv
      (((originalBoundary).clusters.molecule originalSecond.1).data.incidence.maximalOvSegmentOf originalRight) = originalSecond.2)
    (time : ℝ≥0) :
    timedPair hd positive Lambda Gamma tau initial
        ((localBoundary).clusters.molecule localFirst.1) ((localBoundary).clusters.molecule localSecond.1)
        localLeft localRight time ↔
      timedPair hd positive Lambda Gamma tau initial
        ((originalBoundary).clusters.molecule originalFirst.1) ((originalBoundary).clusters.molecule originalSecond.1)
        originalLeft originalRight time := by
  subst originalFirst
  subst originalSecond
  have leftRead := restrictedActualClusterDataIso_rawEdge_eq M selected globalDeletion localDeletion bounds
    localFirst.1 localLeft originalLeft (originalLeftRead.trans
      (congrArg (definition57ExactClusterDeletedEdgeEquivSelectedSource
        (source := M) (target := restrictedActualOneLayer M selected) restriction localFirst.1) localLeftRead).symm)
  have rightRead := restrictedActualClusterDataIso_rawEdge_eq M selected globalDeletion localDeletion bounds
    localSecond.1 localRight originalRight (originalRightRead.trans
      (congrArg (definition57ExactClusterDeletedEdgeEquivSelectedSource
        (source := M) (target := restrictedActualOneLayer M selected) restriction localSecond.1) localRightRead).symm)
  rw [leftRead, rightRead]
  exact timedPair_iso hd positive Lambda Gamma tau initial
    (first := (localBoundary).clusters.molecule localFirst.1)
    (second := (localBoundary).clusters.molecule localSecond.1)
    (first' := (originalBoundary).clusters.molecule (restrictedActualCluster M selected localFirst.1))
    (second' := (originalBoundary).clusters.molecule (restrictedActualCluster M selected localSecond.1))
    (restrictedActualClusterDataIso M selected globalDeletion localDeletion localFirst.1)
    (restrictedActualClusterDataIso_particleLabel M selected globalDeletion localDeletion localFirst.1 bounds)
    (restrictedActualClusterDataIso M selected globalDeletion localDeletion localSecond.1)
    (restrictedActualClusterDataIso_particleLabel M selected globalDeletion localDeletion localSecond.1 bounds)
    localLeft localRight time

/-- Actual local and original joined pairs have exactly the same timed
interaction, for the literal original edge embedding in either orientation. -/
theorem restrictedActualJoinedPairTimedEvent_iff
    (pair : Definition57ExactJoinedClusterEdgePair (restrictedActualOneLayer M selected)) (time : ℝ≥0) :
    let originalPair := definition57ExactJoinedClusterEdgePairEmbeddingSelectedSource
      (source := M) (target := restrictedActualOneLayer M selected) restriction pair
    (∃ context : EdgeContext hd positive Lambda Gamma tau
        (joinedPairMolecules (restrictedActualOneLayer M selected) localBoundary pair) initial,
      EdgeInteraction context ((localBoundary).joinedPair pair).firstEdge ((localBoundary).joinedPair pair).secondEdge ∧
        EdgePrecollisionAt context ((localBoundary).joinedPair pair).firstEdge
          ((localBoundary).joinedPair pair).secondEdge time) ↔
    (∃ context : EdgeContext hd positive Lambda Gamma tau
        (joinedPairMolecules M originalBoundary originalPair) initial,
      EdgeInteraction context ((originalBoundary).joinedPair originalPair).firstEdge
          ((originalBoundary).joinedPair originalPair).secondEdge ∧
        EdgePrecollisionAt context ((originalBoundary).joinedPair originalPair).firstEdge
          ((originalBoundary).joinedPair originalPair).secondEdge time) := by
  dsimp only
  let originalPair := definition57ExactJoinedClusterEdgePairEmbeddingSelectedSource
    (source := M) (target := restrictedActualOneLayer M selected) restriction pair
  let localP := (localBoundary).joinedPair pair
  let originalP := (originalBoundary).joinedPair originalPair
  have localRead :
      (∃ context : EdgeContext hd positive Lambda Gamma tau
          (joinedPairMolecules (restrictedActualOneLayer M selected) localBoundary pair) initial,
        EdgeInteraction context localP.firstEdge localP.secondEdge ∧
          EdgePrecollisionAt context localP.firstEdge localP.secondEdge time) ↔
      timedPair hd positive Lambda Gamma tau initial
        ((localBoundary).clusters.molecule localP.first.1) ((localBoundary).clusters.molecule localP.second.1)
        localP.firstEdge localP.secondEdge time :=
    ⟨fun active => ⟨(joinedPairMolecules (restrictedActualOneLayer M selected) localBoundary pair).particleSets_disjoint, active⟩,
      fun ⟨_, active⟩ => active⟩
  have originalRead :
      timedPair hd positive Lambda Gamma tau initial
        ((originalBoundary).clusters.molecule originalP.first.1) ((originalBoundary).clusters.molecule originalP.second.1)
        originalP.firstEdge originalP.secondEdge time ↔
      (∃ context : EdgeContext hd positive Lambda Gamma tau
          (joinedPairMolecules M originalBoundary originalPair) initial,
        EdgeInteraction context originalP.firstEdge originalP.secondEdge ∧
          EdgePrecollisionAt context originalP.firstEdge originalP.secondEdge time) :=
    ⟨fun ⟨_, active⟩ => active,
      fun active => ⟨(joinedPairMolecules M originalBoundary originalPair).particleSets_disjoint, active⟩⟩
  apply localRead.trans
  apply Iff.trans _ originalRead
  obtain ⟨first, second⟩ | ⟨first, second⟩ :=
    definition57ExactJoinedPairPresentation_selectedSource_aligned_or_swapped
      (source := M) (target := restrictedActualOneLayer M selected) restriction originalBoundary localBoundary pair
  · exact endpointPair_timed_iff hd positive Lambda Gamma tau initial M selected globalDeletion localDeletion bounds
      localP.first localP.second originalP.first originalP.second first second
      localP.firstEdge localP.secondEdge originalP.firstEdge originalP.secondEdge
      localP.firstEdge_eq localP.secondEdge_eq originalP.firstEdge_eq originalP.secondEdge_eq time
  · exact (timedPair_swap hd positive Lambda Gamma tau initial _ _ localP.firstEdge localP.secondEdge time).trans
      (endpointPair_timed_iff hd positive Lambda Gamma tau initial M selected globalDeletion localDeletion bounds
        localP.second localP.first originalP.first originalP.second first second
        localP.secondEdge localP.firstEdge originalP.firstEdge originalP.secondEdge
        localP.secondEdge_eq localP.firstEdge_eq originalP.firstEdge_eq originalP.secondEdge_eq time)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
