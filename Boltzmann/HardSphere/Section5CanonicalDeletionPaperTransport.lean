module

public import Boltzmann.HardSphere.Section5ActualCreationTracePaperWeight
public import Boltzmann.HardSphere.Section5PaperOIndexingPresentation

/-!
# Exact paper factors under a change of complete O deletion

The published all-O normal form and canonical oriented docking compare the
two reconstructions. The original actual timed-event transport is reused;
neither the physical input nor any selected contact time is changed.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

variable {N ell : ℕ} (M : Definition57OneLayerMolecule ell)
  (firstDeletion secondDeletion : AllODeletedCMolecule M.molecule.data)
  (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
  (injective : Function.Injective M.molecule.labels)
  (fullLabels : M.molecule.labels.labelSet = Finset.Icc 1 N)

def identityRelabeling :=
  Boltzmann.HardSphere.PhysicalLabeledMoleculeIso.toDefinition57OrderPreservingNonrootRelabeling
    (PhysicalLabeledMoleculeIso.refl M.molecule)

include fullLabels

theorem canonicalAmbient_identity :
    definition57ExactEquation510InducedAmbientPermutation (identityRelabeling M)
      (definition57ExactCanonicalAmbientRealization M bounds injective)
      (definition57ExactCanonicalAmbientRealization M bounds injective) =
      Equiv.refl (Definition46ParticleLabel N) := by
  apply Equiv.ext
  intro label
  have member : label.1 ∈ M.molecule.labels.labelSet := by
    rw [fullLabels]
    exact label.2
  obtain ⟨line, labelEq⟩ := (M.molecule.labels.mem_labelSet _).mp member
  let ambient := definition57ExactCanonicalAmbientRealization M bounds injective
  have named : (ambient.lineLabelEquiv line).1 = label := by
    apply Subtype.ext
    exact (ambient.label_eq line).trans labelEq
  change definition57ExactEquation510InducedAmbientPermutation (identityRelabeling M) ambient ambient label = label
  rw [← named, definition57ExactEquation510InducedAmbientPermutation_lineLabel]
  rfl

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (Lambda Gamma : ℕ) (tau : ℝ≥0) (initial : Definition51FullConfiguration d N)

/-- The entire actual cluster indicator is unchanged by the choice of
complete deletion, using the existing canonical reconstruction isomorphisms. -/
theorem canonicalDeletion_clusterSupport_eq :
    clusterSupportIndicator M (definition57ExactCanonicalCarrierBoundary_of_labels M firstDeletion bounds injective)
        hd positive Lambda Gamma tau initial =
      clusterSupportIndicator M (definition57ExactCanonicalCarrierBoundary_of_labels M secondDeletion bounds injective)
        hd positive Lambda Gamma tau initial := by
  let witness := definition57ExactCanonicalDockingWitnessAt_ofAllODeletionIsoNormalFormCriterion
    allODeletionIsoNormalFormCriterion_proved firstDeletion secondDeletion (identityRelabeling M)
  unfold clusterSupportIndicator
  apply Finset.prod_congr rfl
  intro cluster _
  let docking := witness.clusterMoleculeDockingAt bounds bounds injective injective cluster
  have labels := docking.label_eq
  erw [canonicalAmbient_identity M bounds injective fullLabels] at labels
  have events := actualTopologicalMoleculeEvent_physicalIso_iff hd positive Lambda Gamma tau
    docking.iso labels initial
  have sameCluster : (identityRelabeling M).dataIso.incidenceIso.deletedClusterEquiv cluster = cluster := by
    refine Quotient.inductionOn cluster ?_
    intro edge
    rfl
  change actualTopologicalMoleculeEvent hd positive Lambda Gamma tau _ initial ↔
    actualTopologicalMoleculeEvent hd positive Lambda Gamma tau
      ((definition57ExactCanonicalCarrierBoundary_of_labels M secondDeletion bounds injective).clusters.molecule
        ((identityRelabeling M).dataIso.incidenceIso.deletedClusterEquiv cluster)) initial at events
  rw [sameCluster] at events
  rw [propext events]

/-- Complete joined-pair interactions and their specified contact times
are unchanged by canonical reconstruction from a different all-O deletion. -/
theorem canonicalDeletion_joinedPairTimedEvent_iff
    (indexing : Definition57ExactPaperOAtomIndexing M) (atom : Definition57LayerOAtom M) (time : ℝ≥0) :
    let firstBoundary := definition57ExactCanonicalCarrierBoundary_of_labels M firstDeletion bounds injective
    let secondBoundary := definition57ExactCanonicalCarrierBoundary_of_labels M secondDeletion bounds injective
    let pair := indexing.joinedPair atom
    (∃ context : EdgeContext hd positive Lambda Gamma tau (joinedPairMolecules M firstBoundary pair) initial,
      EdgeInteraction context (firstBoundary.joinedPair pair).firstEdge (firstBoundary.joinedPair pair).secondEdge ∧
        EdgePrecollisionAt context (firstBoundary.joinedPair pair).firstEdge (firstBoundary.joinedPair pair).secondEdge time) ↔
    (∃ context : EdgeContext hd positive Lambda Gamma tau (joinedPairMolecules M secondBoundary pair) initial,
      EdgeInteraction context (secondBoundary.joinedPair pair).firstEdge (secondBoundary.joinedPair pair).secondEdge ∧
        EdgePrecollisionAt context (secondBoundary.joinedPair pair).firstEdge (secondBoundary.joinedPair pair).secondEdge time) := by
  dsimp only
  let witness := definition57ExactCanonicalDockingWitnessAt_ofAllODeletionIsoNormalFormCriterion
    allODeletionIsoNormalFormCriterion_proved firstDeletion secondDeletion (identityRelabeling M)
  let docking := definition57ExactCanonicalOrientedJoinedPairDockingAt
    bounds bounds injective injective witness (indexing.joinedPair atom)
  have comparison := timedEvent_orientedDocking_iff
    (definition57ExactCanonicalCarrierBoundary_of_labels M firstDeletion bounds injective)
    (definition57ExactCanonicalCarrierBoundary_of_labels M secondDeletion bounds injective)
    (fun molecules firstEdge secondEdge time =>
      ∃ context : EdgeContext hd positive Lambda Gamma tau molecules initial,
        EdgeInteraction context firstEdge secondEdge ∧ EdgePrecollisionAt context firstEdge secondEdge time)
    (fun firstIso firstLabels secondIso secondLabels firstEdge secondEdge time =>
      exists_interaction_contact_iso firstIso firstLabels secondIso secondLabels firstEdge secondEdge time)
    (fun molecules firstEdge secondEdge time =>
      exists_interaction_contact_swap hd positive Lambda Gamma tau initial molecules firstEdge secondEdge time)
    (identityRelabeling M) (indexing.joinedPair atom) docking
    (canonicalAmbient_identity M bounds injective fullLabels) time
  have sameAtom : definition57ExactLayerOAtomEquiv (source := M) (target := M)
      (identityRelabeling M).dataIso.incidenceIso atom = atom := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  have samePair := paperOAtomIndexing_joinedPair_presentation (identityRelabeling M).dataIso indexing indexing atom
  rw [sameAtom] at samePair
  dsimp only at comparison
  rw [← samePair] at comparison
  exact comparison

/-- Change only the complete deletion used by canonical reconstruction;
every original O clock remains exactly the same. -/
def PaperOverlapTimeRealization.canonicalDeletionMap
    {indexing : Definition57ExactPaperOAtomIndexing M}
    (times : PaperOverlapTimeRealization M
      (definition57ExactCanonicalCarrierBoundary_of_labels M firstDeletion bounds injective)
      hd positive Lambda Gamma tau initial indexing) :
    PaperOverlapTimeRealization M
      (definition57ExactCanonicalCarrierBoundary_of_labels M secondDeletion bounds injective)
      hd positive Lambda Gamma tau initial indexing := by
  let boundary := definition57ExactCanonicalCarrierBoundary_of_labels M secondDeletion bounds injective
  have contacts (atom : Definition57LayerOAtom M) :=
    (canonicalDeletion_joinedPairTimedEvent_iff M firstDeletion secondDeletion bounds injective fullLabels
      hd positive Lambda Gamma tau initial indexing atom (times.overlapTime atom)).mp
      ⟨(times.interaction atom).context, (times.interaction atom).interaction, times.actualPrecollision atom⟩
  exact {
    interaction := fun atom => ⟨Classical.choose (contacts atom), (Classical.choose_spec (contacts atom)).1⟩
    overlapTime := times.overlapTime
    actualPrecollision := fun atom => (Classical.choose_spec (contacts atom)).2 }

/-- The full weight at a transported realization is unchanged. The
existing cluster comparison supplies the first factor; both second factors
are one on their genuine realizations and the original O times are equal. -/
theorem paperWeightAtRealization_canonicalDeletionMap
    {indexing : Definition57ExactPaperOAtomIndexing M}
    (times : PaperOverlapTimeRealization M
      (definition57ExactCanonicalCarrierBoundary_of_labels M firstDeletion bounds injective)
      hd positive Lambda Gamma tau initial indexing) :
    paperWeightAtRealization M
        (definition57ExactCanonicalCarrierBoundary_of_labels M secondDeletion bounds injective)
        hd positive Lambda Gamma tau
        (times.canonicalDeletionMap M firstDeletion secondDeletion bounds injective fullLabels
          hd positive Lambda Gamma tau initial) =
      paperWeightAtRealization M
        (definition57ExactCanonicalCarrierBoundary_of_labels M firstDeletion bounds injective)
        hd positive Lambda Gamma tau times := by
  let mapped := times.canonicalDeletionMap M firstDeletion secondDeletion bounds injective fullLabels
    hd positive Lambda Gamma tau initial
  have pairs : (∏ pair, definition57PropositionIndicator
      (JoinedPairInteractionEvent M
        (definition57ExactCanonicalCarrierBoundary_of_labels M secondDeletion bounds injective)
        hd positive Lambda Gamma tau initial pair)) =
      ∏ pair, definition57PropositionIndicator
        (JoinedPairInteractionEvent M
          (definition57ExactCanonicalCarrierBoundary_of_labels M firstDeletion bounds injective)
          hd positive Lambda Gamma tau initial pair) := by
    apply Finset.prod_congr rfl
    intro pair _
    rw [(definition57PropositionIndicator_eq_one_iff _).mpr (mapped.pairEvent pair),
      (definition57PropositionIndicator_eq_one_iff _).mpr (times.pairEvent pair)]
  unfold paperWeightAtRealization
  rw [← canonicalDeletion_clusterSupport_eq M firstDeletion secondDeletion bounds injective fullLabels
    hd positive Lambda Gamma tau initial, pairs]
  rfl

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
