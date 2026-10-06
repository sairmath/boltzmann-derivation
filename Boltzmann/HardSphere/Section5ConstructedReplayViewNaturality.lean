module

public import Boltzmann.HardSphere.Section5ConstructedHistoryReplayView
public import Boltzmann.HardSphere.Section5ActualHistoryReplayNaturality

/-!
# Constructed finite-history views and decisions under actual coordinate maps

Source: Definition 3.17 and the coordinate correspondence needed for
(5.15), arXiv:2408.07818v3, pp.30,42. The chosen successful subset is
transported by uniqueness of actual replay, while the outside branch is
transported by failure equivalence. Thus the constructed view and Boolean
do not require the legacy independent-oracle coherence assumption.
For actual trajectories, the explicit conjugacy describes a coordinate
copy; no equality of independently selected prescribed flows is claimed.
The geometric relative-prefix converse remains an independent obligation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Boltzmann.HardSphere
open scoped NNReal
noncomputable section

/-- The actual total view commutes with the full molecule map, including
failed histories. Its chosen subset is compared by proved uniqueness. -/
theorem section5FiniteReplayView_isoMap
    {source target : MoleculeData} (iso : MoleculeDataIso source target)
    (wellFormed : source.WellFormed)
    {sourceLabels : NormalizedLineLabeling source.incidence}
    {targetLabels : NormalizedLineLabeling target.incidence}
    (compatible : iso.NormalizedLineLabelingCompatible sourceLabels targetLabels)
    (word : List (DistinctParticlePair source.incidence.lineCount)) :
    iso.mapPrefixReductionView (section5FiniteReplayView source sourceLabels word) =
      section5FiniteReplayView target targetLabels
        (word.map (distinctLabelPairCongr iso.lineFinEquiv)) := by
  classical
  by_cases success : ∃ completed, Section5PrescribedAtomReplay source sourceLabels ∅ word completed
  · obtain ⟨completed, replay⟩ := success
    have sourceView := (section5FiniteReplayView_eq_submolecule_iff
      wellFormed.linePathWellFormed sourceLabels word completed).mpr replay
    have targetReplay := replay.isoMap iso compatible
    simp only [Finset.map_empty] at targetReplay
    have targetView := (section5FiniteReplayView_eq_submolecule_iff
      (iso.wellFormed wellFormed).linePathWellFormed targetLabels
      (word.map (distinctLabelPairCongr iso.lineFinEquiv))
      (completed.map iso.incidenceIso.atomEquiv.toEmbedding)).mpr targetReplay
    rw [sourceView, targetView]
    rfl
  · have sourceView := (section5FiniteReplayView_eq_outside_iff
      source sourceLabels word).mpr success
    have targetFailure : ¬ ∃ completed, Section5PrescribedAtomReplay target targetLabels ∅
        (word.map (distinctLabelPairCongr iso.lineFinEquiv)) completed := by
      have equivalence := Section5PrescribedAtomReplay.exists_final_isoMap_iff
        iso compatible ∅ word
      simpa only [Finset.map_empty] using fun witness => success (equivalence.mp witness)
    have targetView := (section5FiniteReplayView_eq_outside_iff
      target targetLabels (word.map (distinctLabelPairCongr iso.lineFinEquiv))).mpr targetFailure
    rw [sourceView, targetView]
    rfl

/-- Constructed actual-history views commute with the same coordinate
copy, because both actual event words and their replay are covariant. -/
theorem section5_actualReplayView_isoMap
    {sourceData targetData : MoleculeData} (iso : MoleculeDataIso sourceData targetData)
    (wellFormed : sourceData.WellFormed)
    {sourceLabels : NormalizedLineLabeling sourceData.incidence}
    {targetLabels : NormalizedLineLabeling targetData.incidence}
    (compatible : iso.NormalizedLineLabelingCompatible sourceLabels targetLabels)
    {d : ℕ} {epsilon : ℝ} {query : ℝ≥0}
    {gamma : RawTrajectory d sourceData.incidence.lineCount}
    {delta : RawTrajectory d targetData.incidence.lineCount}
    (conjugacy : TrajectoryConjugate gamma delta iso.lineFinEquiv)
    (source : RegularTrajectoryOn epsilon gamma query)
    (target : RegularTrajectoryOn epsilon delta query) :
    iso.mapPrefixReductionView (source.section5ReplayView sourceLabels) =
      target.section5ReplayView targetLabels := by
  unfold RegularTrajectoryOn.section5ReplayView
  rw [← conjugacy.section5DistinctCollisionWord_map source target]
  exact section5FiniteReplayView_isoMap iso wellFormed compatible source.section5DistinctCollisionWord

/-- The actual constructed Boolean is covariant, without any externally
chosen oracle or separately assumed equality of reduction views. -/
theorem section5_actualReplayDecision_isoMap
    {sourceData targetData : MoleculeData} (iso : MoleculeDataIso sourceData targetData)
    (wellFormed : sourceData.WellFormed)
    {sourceLabels : NormalizedLineLabeling sourceData.incidence}
    {targetLabels : NormalizedLineLabeling targetData.incidence}
    (compatible : iso.NormalizedLineLabelingCompatible sourceLabels targetLabels)
    {d : ℕ} {epsilon : ℝ} {query : ℝ≥0}
    {gamma : RawTrajectory d sourceData.incidence.lineCount}
    {delta : RawTrajectory d targetData.incidence.lineCount}
    (conjugacy : TrajectoryConjugate gamma delta iso.lineFinEquiv)
    (source : RegularTrajectoryOn epsilon gamma query)
    (target : RegularTrajectoryOn epsilon delta query)
    (pair : DistinctParticlePair sourceData.incidence.lineCount) :
    target.section5ReplayDecision targetLabels (distinctLabelPairCongr iso.lineFinEquiv pair) =
      source.section5ReplayDecision sourceLabels pair := by
  unfold RegularTrajectoryOn.section5ReplayDecision
  rw [← section5_actualReplayView_isoMap iso wellFormed compatible conjugacy source target]
  exact iso.decide_moleculePrescribedGateForReductionView_map sourceLabels targetLabels compatible
    (source.section5ReplayView sourceLabels) pair

end
end Boltzmann.Molecule

