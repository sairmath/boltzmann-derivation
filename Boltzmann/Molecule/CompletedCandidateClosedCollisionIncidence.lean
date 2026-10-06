module

public import Boltzmann.Molecule.CompletedCandidateClosedPieceEquiv
public import Boltzmann.Molecule.TrajectoryPieceClosedHistoryGerms
public import Boltzmann.Molecule.HistoryFreeContinuationOccurrences

/-!
# Complete actual collision carrier and both-side candidate incidence

The existing candidate collision equivalence and literal history-free
continuation identify ALL candidate C-atoms with the original trajectory's
actual collisions strictly before the query, inside the original horizon.
The already constructed segment-to-original-piece equivalence preserves
both temporal incidence sides at every one of these actual events.

The particle reader and strict closed-history collision locality supply
actual participation; exact closed-history carriers supply the side germs.
No atom identity in an ambient embedding, original-source layer equality,
candidate extension/restriction, or selected-support law is inferred.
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

include admissible in
/-- The entire original candidate C-atom carrier is in bijection with ALL
original actual collision occurrences strictly before the query. The
original observation horizon is preserved by the explicit occurrence cast. -/
def actualClosedHistoryCollisionEquiv (horizon : ℝ≥0) (bounded : query ≤ horizon) :
    candidate.data.incidence.CollisionAtom ≃
      {event : CollisionOccurrenceOn epsilon gamma horizon // event.time < query} :=
  (candidate.reduction.events.collisionEquiv.trans
    (historyFreeContinuationCollisionOccurrenceEquiv admissible query)).trans
    { toFun := fun event =>
        ⟨⟨event.1.time, ⟨zero_le, event.1.time_mem_window.2.trans bounded⟩, event.1.collisionAt⟩, event.2⟩
      invFun := fun event =>
        ⟨⟨event.1.time, ⟨zero_le, event.2.le⟩, event.1.collisionAt⟩, event.2⟩
      left_inv := fun event => by apply Subtype.ext; apply Subtype.ext; rfl
      right_inv := fun event => by apply Subtype.ext; apply Subtype.ext; rfl }

include admissible lines in
/-- The constructed complete atom/event and segment/piece equivalences
retain the original candidate event clock and BOTH actual temporal
incidences at every C-atom. Strict-past membership is derived from the free
continuation, rather than imposed as an extra candidate restriction. -/
theorem actualClosedHistoryCollisionEquiv_time_incidence
    (horizon : ℝ≥0) (bounded : query ≤ horizon) (atom : candidate.data.incidence.CollisionAtom) :
    let event := actualClosedHistoryCollisionEquiv (candidate := candidate) admissible horizon bounded atom
    event.1.time = candidate.reduction.events.eventTime atom.1 ∧
      ∀ (segment : candidate.data.incidence.MaximalOvSegment) (side : Side),
        segment.IncidentAtOnSide atom.1 side →
          (lines.actualClosedHistoryPieceEquiv admissible horizon bounded segment).1.1.TouchesCollisionOnSide side event.1 := by
  let original := candidate.reduction.events.collisionEquiv atom
  have strict : original.time < query :=
    ((collisionAt_historyFreeContinuation_iff admissible query original.time).mp original.collisionAt).1
  have sharedHistory : TrajectoryPrefixEquivalent query
      (historyFreeContinuation (restrictTrajectory gamma query)) gamma :=
    restrictTrajectory_historyFreeContinuation (restrictTrajectory gamma query)
  refine ⟨?_, ?_⟩
  · exact (candidate.reduction.events.collision_time atom).symm
  · intro segment side incidence
    have source := candidate.reduction.collision_incidence atom segment side incidence
    have readers := lines.actualClosedHistoryPieceEquiv_readers admissible horizon bounded segment
    constructor
    · change (lines.actualClosedHistoryPieceEquiv admissible horizon bounded segment).1.1.ApproachesTimeFromSide
        side original.time
      cases side with
      | bottom =>
          exact ((lines.actualClosedHistoryPieceEquiv admissible horizon bounded segment).1.1.approaches_bottom_iff_of_closedHistory_carrier_eq
              (candidate.reduction.segmentPieceEquiv segment).1 readers.2.1 strict.le).mpr source.1
      | top =>
          exact ((lines.actualClosedHistoryPieceEquiv admissible horizon bounded segment).1.1.approaches_top_iff_of_closedHistory_carrier_eq
              (candidate.reduction.segmentPieceEquiv segment).1 readers.2.1 strict).mpr source.1
    · change ParticleParticipatesInCollisionAt epsilon gamma original.time
        (lines.actualClosedHistoryPieceEquiv admissible horizon bounded segment).1.1.particle
      rw [readers.1]
      obtain ⟨partner, normal, collision⟩ := source.2
      exact ⟨partner, normal, (sharedHistory.collisionAtPair_iff_of_lt strict epsilon _ partner normal).mp collision⟩

end
end Boltzmann.Molecule.CompletedPrescribedCandidateLineRealization
