module

public import Boltzmann.Molecule.CompletedCandidateLargerHorizonPieces
public import Boltzmann.Molecule.Definition317GeometricPrescription
public import Boltzmann.Molecule.HistoryFreeContinuationAdmissibility

/-!
# Genuine geometric candidate extension along its own literal free tail

A completed prescribed candidate extends to any later observation in the
SAME original final-layer band on its own history free continuation. The
entire molecule data, selected ambient atoms, incidence maps, physical
lines, event clocks and global piece carriers are unchanged. Only horizon
relevance and the final event-window upper bound are enlarged.

This constructs a genuine candidate and a genuine relative witness. It
does not assert that the original trajectory is free beyond the old query,
cross a final-layer band, or transfer a whole witness to a source piece.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.CompletedPrescribedCandidateLineRealization
open Classical Set Boltzmann.HardSphere
open scoped NNReal
noncomputable section

variable {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau query : ℝ≥0}
variable {labels : NormalizedLineLabeling ambient.incidence}
variable {gamma : RawTrajectory d ambient.incidence.lineCount}
variable (admissible : AdmissibleTrajectory epsilon gamma)
variable {candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon
  (historyFreeContinuation (restrictTrajectory gamma query)) tau query}
variable (lines : CompletedPrescribedCandidateLineRealization labels candidate)

private theorem restrict_admissible {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    (admissible : AdmissibleTrajectory epsilon gamma) (times : Set ℝ≥0) :
    AdmissibleTrajectoryOn epsilon gamma times where
  piecewiseAffine particle := by
    obtain ⟨breaks, discrete, flight⟩ := admissible.piecewiseAffine particle
    exact ⟨breaks, discrete.mono Set.inter_subset_left,
      fun first second _ _ before separated => flight first second before separated⟩
  positionContinuous particle := (admissible.positionContinuous particle).continuousOn
  velocityLeftContinuous particle time _ :=
    (admissible.velocityLeftContinuous particle time).mono Set.inter_subset_right
  discontinuityTimesDiscrete := admissible.discontinuityTimesDiscrete.mono Set.inter_subset_left
  collisionLaw _ discontinuous := admissible.collisionLaw discontinuous

include admissible in
private def collisionHorizonEquiv (later : ℝ≥0) (after : query ≤ later) :
    CollisionOccurrenceOn epsilon (historyFreeContinuation (restrictTrajectory gamma query)) query ≃
      CollisionOccurrenceOn epsilon (historyFreeContinuation (restrictTrajectory gamma query)) later where
  toFun event := ⟨event.time, ⟨zero_le, event.time_mem_window.2.trans after⟩, event.collisionAt⟩
  invFun event := ⟨event.time, ⟨zero_le,
    ((collisionAt_historyFreeContinuation_iff admissible query event.time).mp event.collisionAt).1.le⟩,
    event.collisionAt⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

include admissible lines in
/-- Extend the actual candidate on its OWN free continuation within its
original final-layer band. The original molecule and every event clock are
unchanged; genuine maximal pieces are reindexed with unchanged carriers. -/
def freeTailCandidate (later : ℝ≥0) (after : query ≤ later)
    (band : InCompletedPrescribedLayerBand candidate.data.layers.bounds.ellHi tau later) :
    CompletedPrescribedCMoleculeReductionCandidate epsilon
      (historyFreeContinuation (restrictTrajectory gamma query)) tau later where
  data := candidate.data
  isCMolecule := candidate.isCMolecule
  reduction := {
    dimension_at_least_two := candidate.reduction.dimension_at_least_two
    firstLayer_eq_one := candidate.reduction.firstLayer_eq_one
    epsilon_pos := candidate.reduction.epsilon_pos
    tau_pos := candidate.reduction.tau_pos
    terminal_in_band := band
    moleculeWellFormed := candidate.reduction.moleculeWellFormed
    trajectoryAdmissible := restrict_admissible
      (admissibleTrajectory_historyFreeContinuation admissible query) _
    segmentPieceEquiv := candidate.reduction.segmentPieceEquiv.trans
      (lines.largerHorizonPieceEquiv admissible later after)
    events := {
      eventTime := candidate.reduction.events.eventTime
      collisionEquiv := candidate.reduction.events.collisionEquiv.trans
        (collisionHorizonEquiv admissible later after)
      overlapEmbedding := {
        toFun := fun atom => False.elim (by
          have impossible := (candidate.isCMolecule atom.1).symm.trans atom.2
          cases impossible)
        inj' := fun first _ _ => False.elim (by
          have impossible := (candidate.isCMolecule first.1).symm.trans first.2
          cases impossible) }
      collision_time := candidate.reduction.events.collision_time
      overlap_time := fun atom => False.elim (by
        have impossible := (candidate.isCMolecule atom.1).symm.trans atom.2
        cases impossible) }
    collision_incidence := candidate.reduction.collision_incidence
    overlap_incidence := fun atom => False.elim (by
      have impossible := (candidate.isCMolecule atom.1).symm.trans atom.2
      cases impossible)
    parent_time_order := candidate.reduction.parent_time_order
    sameLine_sameParticle := candidate.reduction.sameLine_sameParticle
    layer_time := by
      intro atom
      have original := candidate.reduction.layer_time atom
      by_cases earlier : (candidate.data.layers.atomLayer atom).1 < candidate.data.layers.bounds.ellHi
      · simpa only [prescribedLayerTimeWindow, ite_eq_left earlier] using original
      · simp only [prescribedLayerTimeWindow, ite_eq_right earlier, Set.mem_Icc] at original ⊢
        exact ⟨original.1, original.2.trans after⟩ }

include admissible in
/-- The extension retains the original COMPLETE line equivalence and all
physical particle readers, including untouched and empty lines. -/
def freeTailLineRealization (later : ℝ≥0) (after : query ≤ later)
    (band : InCompletedPrescribedLayerBand candidate.data.layers.bounds.ellHi tau later) :
    CompletedPrescribedCandidateLineRealization labels (lines.freeTailCandidate admissible later after band) where
  lineEquiv := lines.lineEquiv
  particleLabel_map := lines.particleLabel_map

include admissible in
/-- The original selected ambient atoms, atom/edge/port maps, line owners
and exact inherited atom layers all survive the genuine free-tail extension. -/
def freeTailSubmoleculeRealization {completed : AtomSubmolecule ambient}
    (relative : CompletedPrescribedCandidateSubmoleculeRealization labels candidate completed)
    (later : ℝ≥0) (after : query ≤ later)
    (band : InCompletedPrescribedLayerBand candidate.data.layers.bounds.ellHi tau later) :
    CompletedPrescribedCandidateSubmoleculeRealization labels
      (relative.lineRealization.freeTailCandidate admissible later after band) completed where
  lineRealization := relative.lineRealization.freeTailLineRealization admissible later after band
  submoleculeRealization := relative.submoleculeRealization
  ambientLowestLayerPositive := relative.ambientLowestLayerPositive
  atomLayer_map := relative.atomLayer_map
  atomIncidentLine_map := relative.atomIncidentLine_map

private theorem freeContinuation_restrict_later {d N : ℕ} (gamma : RawTrajectory d N)
    {query later : ℝ≥0} (after : query ≤ later) :
    historyFreeContinuation (restrictTrajectory
      (historyFreeContinuation (restrictTrajectory gamma query)) later) =
      historyFreeContinuation (restrictTrajectory gamma query) := by
  funext time particle
  by_cases before : time ≤ later
  · simp only [historyFreeContinuation, dite_eq_left before, restrictTrajectory]
  · rw [historyFreeContinuation, dite_eq_right before]
    change Kinetic.freeTransport ((time : ℝ) - (later : ℝ))
      (historyFreeContinuation (restrictTrajectory gamma query) later particle) =
      historyFreeContinuation (restrictTrajectory gamma query) time particle
    rw [historyFreeContinuation_apply_of_ge _ after,
      historyFreeContinuation_apply_of_ge _ (after.trans (le_of_not_ge before))]
    simp only [restrictTrajectory]
    rw [← Kinetic.freeTransport_add]
    congr 1
    ring

include admissible in
/-- A genuine relative candidate gives a genuine geometric prefix at
every later observation of its OWN literal free tail in the same final
band. The completed ambient atom set and all relative maps are retained. -/
theorem geometricPrefix_freeTail {completed : AtomSubmolecule ambient}
    (relative : CompletedPrescribedCandidateSubmoleculeRealization labels candidate completed)
    (later : ℝ≥0) (after : query ≤ later)
    (band : InCompletedPrescribedLayerBand candidate.data.layers.bounds.ellHi tau later) :
    Definition317GeometricPrefix (epsilon := epsilon) tau labels
      (restrictTrajectory (historyFreeContinuation (restrictTrajectory gamma query)) later) completed := by
  unfold Definition317GeometricPrefix
  rw [freeContinuation_restrict_later gamma after]
  exact Or.inr ⟨relative.lineRealization.freeTailCandidate admissible later after band,
    ⟨freeTailSubmoleculeRealization admissible relative later after band⟩⟩

end
end Boltzmann.Molecule.CompletedPrescribedCandidateLineRealization
