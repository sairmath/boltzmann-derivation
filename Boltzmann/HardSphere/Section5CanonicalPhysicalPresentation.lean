module

public import Boltzmann.HardSphere.Section5ActualAEJoinedPairPresentation
public import Boltzmann.HardSphere.Section5PaperOIndexingPresentation

/-!
# Actual canonical presentation on arbitrary physical particle subsets

Canonical deletion docking already compares complete reconstructed data.
Physical label preservation fixes its induced permutation on every cluster
label. This suffices for actual event transport even when the ambient
particle set contains particles outside the molecule.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

/-- The induced ambient permutation fixes every reconstructed cluster
label of a physical presentation; no full ambient label-set premise. -/
theorem physicalInducedPermutation_clusterLabel
    {N ell : ℕ} {first second : Definition57OneLayerMolecule ell}
    (firstBoundary : Definition57ExactEquation510CarrierBoundary N ell first)
    (secondBoundary : Definition57ExactEquation510CarrierBoundary N ell second)
    (iso : PhysicalLabeledMoleculeIso first.molecule second.molecule)
    (cluster : Definition57ExactCluster first.molecule)
    (line : (firstBoundary.clusters.molecule cluster).data.incidence.Line) :
    definition57ExactEquation510InducedAmbientPermutation
        (Boltzmann.HardSphere.PhysicalLabeledMoleculeIso.toDefinition57OrderPreservingNonrootRelabeling iso)
        firstBoundary.ambient secondBoundary.ambient
        ((firstBoundary.clusters.molecule cluster).particleLabel line) =
      (firstBoundary.clusters.molecule cluster).particleLabel line := by
  let sourceLine := ((firstBoundary.clusters.realizes cluster).lineEquiv line).1
  have named : (firstBoundary.ambient.lineLabelEquiv sourceLine).1 =
      (firstBoundary.clusters.molecule cluster).particleLabel line := by
    apply Subtype.ext
    exact (firstBoundary.ambient.label_eq sourceLine).trans
      ((firstBoundary.clusters.realizes cluster).label_eq line).symm
  rw [← named, definition57ExactEquation510InducedAmbientPermutation_lineLabel]
  apply Subtype.ext
  exact (secondBoundary.ambient.label_eq _).trans
    ((iso.label_map sourceLine).trans (firstBoundary.ambient.label_eq sourceLine).symm)

variable {N ell : ℕ} {first second : Definition57OneLayerMolecule ell}
  (firstDeletion : AllODeletedCMolecule first.molecule.data)
  (secondDeletion : AllODeletedCMolecule second.molecule.data)
  (firstBounds : ∀ line, first.molecule.labels line ∈ Finset.Icc 1 N)
  (secondBounds : ∀ line, second.molecule.labels line ∈ Finset.Icc 1 N)
  (iso : PhysicalLabeledMoleculeIso first.molecule second.molecule)

local notation "firstBoundary" => definition57ExactCanonicalCarrierBoundary_of_labels
  first firstDeletion firstBounds first.molecule.labels.injective
local notation "secondBoundary" => definition57ExactCanonicalCarrierBoundary_of_labels
  second secondDeletion secondBounds second.molecule.labels.injective
local notation "relabeling" => Boltzmann.HardSphere.PhysicalLabeledMoleculeIso.toDefinition57OrderPreservingNonrootRelabeling iso

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (Lambda Gamma : ℕ) (tau : ℝ≥0) (initial : Definition51FullConfiguration d N)

include iso in
/-- The complete actual BODY product is independent of physical
presentation and independently chosen complete deletion on any subset. -/
theorem canonicalPhysical_clusterSupport_eq :
    clusterSupportIndicator first firstBoundary hd positive Lambda Gamma tau initial =
      clusterSupportIndicator second secondBoundary hd positive Lambda Gamma tau initial := by
  let witness := definition57ExactCanonicalDockingWitnessAt_ofAllODeletionIsoNormalFormCriterion
    allODeletionIsoNormalFormCriterion_proved firstDeletion secondDeletion relabeling
  unfold clusterSupportIndicator
  apply Fintype.prod_equiv iso.dataIso.incidenceIso.deletedClusterEquiv
  intro cluster
  let docking := witness.clusterMoleculeDockingAt firstBounds secondBounds
    first.molecule.labels.injective second.molecule.labels.injective cluster
  have labels (line) :
      ((secondBoundary).clusters.molecule
          (iso.dataIso.incidenceIso.deletedClusterEquiv cluster)).particleLabel
        (docking.iso.incidenceIso.lineEquiv line) =
        ((firstBoundary).clusters.molecule cluster).particleLabel line :=
    (docking.label_eq line).trans (physicalInducedPermutation_clusterLabel
      firstBoundary secondBoundary iso cluster line)
  exact congrArg (fun event : Prop => if event then (1 : ℝ) else 0)
    (propext (actualTopologicalMoleculeEvent_physicalIso_iff hd positive Lambda Gamma tau
      (first := (firstBoundary).clusters.molecule cluster)
      (second := (secondBoundary).clusters.molecule (iso.dataIso.incidenceIso.deletedClusterEquiv cluster))
      docking.iso labels initial))

/-- Actual timed joined-pair events transport on arbitrary particle subsets.
Only the cluster labels are used; arbitrary action on outside particles
in the auxiliary ambient extension never enters the dynamics. -/
theorem canonicalPhysical_joinedPairTimedEvent_iff
    (pair : Definition57ExactJoinedClusterEdgePair first) (time : ℝ≥0) :
    let mapped := definition57ExactJoinedClusterEdgePairEquiv
      (source := first) (target := second) iso.dataIso.incidenceIso pair
    (∃ context : EdgeContext hd positive Lambda Gamma tau
        (joinedPairMolecules first firstBoundary pair) initial,
      EdgeInteraction context ((firstBoundary).joinedPair pair).firstEdge
          ((firstBoundary).joinedPair pair).secondEdge ∧
        EdgePrecollisionAt context ((firstBoundary).joinedPair pair).firstEdge
          ((firstBoundary).joinedPair pair).secondEdge time) ↔
    (∃ context : EdgeContext hd positive Lambda Gamma tau
        (joinedPairMolecules second secondBoundary mapped) initial,
      EdgeInteraction context ((secondBoundary).joinedPair mapped).firstEdge
          ((secondBoundary).joinedPair mapped).secondEdge ∧
        EdgePrecollisionAt context ((secondBoundary).joinedPair mapped).firstEdge
          ((secondBoundary).joinedPair mapped).secondEdge time) := by
  dsimp only
  let witness := definition57ExactCanonicalDockingWitnessAt_ofAllODeletionIsoNormalFormCriterion
    allODeletionIsoNormalFormCriterion_proved firstDeletion secondDeletion relabeling
  let docking := definition57ExactCanonicalOrientedJoinedPairDockingAt
    firstBounds secondBounds first.molecule.labels.injective second.molecule.labels.injective witness pair
  let mapped := definition57ExactJoinedClusterEdgePairEquiv
    (source := first) (target := second) iso.dataIso.incidenceIso pair
  let sourcePair := joinedPairMolecules first firstBoundary pair
  let targetPair := joinedPairMolecules second secondBoundary mapped
  let sourceP := (firstBoundary).joinedPair pair
  let targetP := (secondBoundary).joinedPair mapped
  cases docking with
  | aligned docking =>
    have firstLabels (line) := (docking.first_label_eq line).trans
      (physicalInducedPermutation_clusterLabel firstBoundary secondBoundary iso sourceP.first.1 line)
    have secondLabels (line) := (docking.second_label_eq line).trans
      (physicalInducedPermutation_clusterLabel firstBoundary secondBoundary iso sourceP.second.1 line)
    have comparison := exists_interaction_contact_iso
      (hd := hd) (positive := positive) (Lambda := Lambda) (Gamma := Gamma) (tau := tau) (initial := initial)
      (source := sourcePair) (target := targetPair) docking.firstIso firstLabels docking.secondIso secondLabels
      sourceP.firstEdge sourceP.secondEdge time
    apply comparison.trans
    exact iff_of_eq (congrArg₂ (fun left right =>
      ∃ context : EdgeContext hd positive Lambda Gamma tau targetPair initial,
        EdgeInteraction context left right ∧ EdgePrecollisionAt context left right time)
      docking.firstEdge_eq.symm docking.secondEdge_eq.symm)
  | swapped docking =>
    have firstLabels (line) := (docking.sourceFirst_label_eq line).trans
      (physicalInducedPermutation_clusterLabel firstBoundary secondBoundary iso sourceP.first.1 line)
    have secondLabels (line) := (docking.sourceSecond_label_eq line).trans
      (physicalInducedPermutation_clusterLabel firstBoundary secondBoundary iso sourceP.second.1 line)
    have comparison := exists_interaction_contact_iso
      (hd := hd) (positive := positive) (Lambda := Lambda) (Gamma := Gamma) (tau := tau) (initial := initial)
      (source := sourcePair) (target := definition53SwapDisjointMoleculePair targetPair)
      docking.sourceFirstIso firstLabels docking.sourceSecondIso secondLabels
      sourceP.firstEdge sourceP.secondEdge time
    apply comparison.trans
    apply Iff.trans _ (exists_interaction_contact_swap hd positive Lambda Gamma tau initial
      targetPair targetP.firstEdge targetP.secondEdge time).symm
    exact iff_of_eq (congrArg₂ (fun left right =>
      ∃ context : EdgeContext hd positive Lambda Gamma tau
          (definition53SwapDisjointMoleculePair targetPair) initial,
        EdgeInteraction context left right ∧ EdgePrecollisionAt context left right time)
      docking.sourceFirstEdge_eq.symm docking.sourceSecondEdge_eq.symm)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
