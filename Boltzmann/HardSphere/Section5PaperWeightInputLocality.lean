module

public import Boltzmann.HardSphere.Section5CanonicalPhysicalPaperWeight
public import Boltzmann.HardSphere.Section5OriginalEventLocality

/-!
# Locality of the complete actual ordered paper event

The original BODY and existence of genuinely ordered O contacts use only
physical molecule labels. Transport keeps every original contact clock.
The accepted AE choice-independence theorem then provides a local
representative of the complete paper weight.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

variable {d N ell : ℕ} (M : Definition57OneLayerMolecule ell)
  (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (Lambda Gamma : ℕ) (tau : ℝ≥0)
  {first second : Definition51FullConfiguration d N}
  (same : ∀ label : Definition46ParticleLabel N, label.1 ∈ M.molecule.labels.labelSet →
    first label = second label)

include same in
private theorem cluster_input_same (cluster : Definition57ExactCluster M.molecule)
    (label : Definition46ParticleLabel N)
    (member : label ∈ (boundary.clusters.molecule cluster).particleSet) :
    first label = second label := by
  obtain ⟨line, lineEq⟩ := (boundary.clusters.molecule cluster).lineLabelEquiv.surjective ⟨label, member⟩
  apply same label
  apply (M.molecule.labels.mem_labelSet _).mpr
  refine ⟨((boundary.clusters.realizes cluster).lineEquiv line).1, ?_⟩
  exact ((boundary.clusters.realizes cluster).label_eq line).symm.trans
    (congrArg (fun value => value.1.1) lineEq)

include same in
/-- The original complete BODY product ignores every outside particle. -/
theorem clusterSupportIndicator_input_congr :
    clusterSupportIndicator M boundary hd positive Lambda Gamma tau first =
      clusterSupportIndicator M boundary hd positive Lambda Gamma tau second := by
  unfold clusterSupportIndicator
  apply Finset.prod_congr rfl
  intro cluster _
  rw [propext (actualTopologicalMoleculeEvent_input_congr hd positive Lambda Gamma tau
    (boundary.clusters.molecule cluster) (cluster_input_same M boundary same cluster))]

include same in
private def transport_times
    {indexing : Definition57ExactPaperOAtomIndexing M}
    (times : PaperOverlapTimeRealization M boundary hd positive Lambda Gamma tau first indexing) :
    PaperOverlapTimeRealization M boundary hd positive Lambda Gamma tau second indexing := by
  have contacts (atom : Definition57LayerOAtom M) :
      ∃ context : EdgeContext hd positive Lambda Gamma tau
          (joinedPairMolecules M boundary (indexing.joinedPair atom)) second,
        EdgeInteraction context (boundary.joinedPair (indexing.joinedPair atom)).firstEdge
          (boundary.joinedPair (indexing.joinedPair atom)).secondEdge ∧
        EdgePrecollisionAt context (boundary.joinedPair (indexing.joinedPair atom)).firstEdge
          (boundary.joinedPair (indexing.joinedPair atom)).secondEdge (times.overlapTime atom) := by
    apply (existsTimedEdgeInteraction_input_congr hd positive Lambda Gamma tau
      (joinedPairMolecules M boundary (indexing.joinedPair atom))
      (cluster_input_same M boundary same _) (cluster_input_same M boundary same _)
      _ _ (times.overlapTime atom)).mp
    exact ⟨(times.interaction atom).context, (times.interaction atom).interaction,
      times.actualPrecollision atom⟩
  exact {
    interaction := fun atom => ⟨Classical.choose (contacts atom), (Classical.choose_spec (contacts atom)).1⟩
    overlapTime := times.overlapTime
    actualPrecollision := fun atom => (Classical.choose_spec (contacts atom)).2 }

include same in
/-- All genuine O clocks and their literal order survive a change outside
the physical molecule; no new chronological choice is made. -/
theorem paperOrderedContactEvent_input_congr
    (indexing : Definition57ExactPaperOAtomIndexing M) :
    paperOrderedContactEvent M boundary hd positive Lambda Gamma tau indexing first ↔
      paperOrderedContactEvent M boundary hd positive Lambda Gamma tau indexing second := by
  constructor
  · rintro ⟨times, order⟩
    exact ⟨transport_times M boundary hd positive Lambda Gamma tau same times, order⟩
  · rintro ⟨times, order⟩
    exact ⟨transport_times M boundary hd positive Lambda Gamma tau
      (fun label member => (same label member).symm) times, order⟩

include same in
/-- The existing AE representative of the complete paper weight is
pointwise local on the original molecule labels. -/
theorem body_orderedContact_input_congr
    (indexing : Definition57ExactPaperOAtomIndexing M) :
    clusterSupportIndicator M boundary hd positive Lambda Gamma tau first *
        definition57PropositionIndicator
          (paperOrderedContactEvent M boundary hd positive Lambda Gamma tau indexing first) =
      clusterSupportIndicator M boundary hd positive Lambda Gamma tau second *
        definition57PropositionIndicator
          (paperOrderedContactEvent M boundary hd positive Lambda Gamma tau indexing second) := by
  rw [clusterSupportIndicator_input_congr M boundary hd positive Lambda Gamma tau same,
    propext (paperOrderedContactEvent_input_congr M boundary hd positive Lambda Gamma tau same indexing)]

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
