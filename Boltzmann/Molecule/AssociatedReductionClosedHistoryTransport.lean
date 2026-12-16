module

public import Boltzmann.HardSphere.CanonicalCollisionWordOriginalReduction
public import Boltzmann.Molecule.StrictPrefixOverlapLocality

/-!
# Transport full C/O reductions along an equal closed history

The global maximal pieces are transported by their proved closed traces.
All collisions are retained, and every originally selected overlap is
transported with its exact time and unordered physical pair. The overlap
carrier is only an embedding: incidental overlaps need not be selected and
no finite catalogue of all overlaps is assumed.

Selected overlaps must be strictly before the observation endpoint. Both
endpoint phase continuities and both endpoint noncollision conditions are
explicit, as in the existing C-only transport. Nothing identifies an
outgoing terminal germ. This constructs the original thirteen-field
associated reduction, without a new reduction interface or a dynamics law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AssociatedTopologicalReduction

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

variable {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
  {gamma delta : RawTrajectory d N} {tau : ℝ≥0}
  (reduction : AssociatedTopologicalReduction data epsilon gamma tau)
  (history : TrajectoryPrefixEquivalent (associatedTransportTime data tau) gamma delta)
  (sourceContinuous : ∀ particle : Fin N,
    ContinuousAt (fun time => gamma time particle) (associatedTransportTime data tau))
  (targetContinuous : ∀ particle : Fin N,
    ContinuousAt (fun time => delta time particle) (associatedTransportTime data tau))
  (noSource : ¬ CollisionAt epsilon gamma (associatedTransportTime data tau))
  (noTarget : ¬ CollisionAt epsilon delta (associatedTransportTime data tau))
  (strictOverlaps : ∀ atom : data.incidence.OverlapAtom,
    (reduction.events.overlapEmbedding atom).time < associatedTransportTime data tau)
  (targetAdmissible : AdmissibleTrajectoryOn epsilon delta
    (associatedReductionTimeWindow data tau))

/-- Transfer the full actual reduction, including every selected O-event,
through the same closed history. Original event clocks and particles remain
literal; the maximal-piece equivalence is constructed internally. -/
def transportClosedHistoryOfStrictOverlaps :
    AssociatedTopologicalReduction data epsilon delta tau where
  dimension_at_least_two := reduction.dimension_at_least_two
  lowestLayerPositive := reduction.lowestLayerPositive
  epsilon_pos := reduction.epsilon_pos
  tau_pos := reduction.tau_pos
  moleculeWellFormed := reduction.moleculeWellFormed
  trajectoryAdmissible := targetAdmissible
  segmentPieceEquiv := reduction.segmentPieceEquiv.trans
    (history.maximalPieceEquiv sourceContinuous targetContinuous)
  events :=
    { eventTime := reduction.events.eventTime
      collisionEquiv := reduction.events.collisionEquiv.trans
        (history.closedCollisionOccurrenceEquiv_of_not_terminalCollision
          epsilon noSource noTarget)
      overlapEmbedding :=
        { toFun := fun atom => (history.strictOverlapOccurrenceEquiv epsilon
            ⟨reduction.events.overlapEmbedding atom, strictOverlaps atom⟩).1
          inj' := by
            intro first second equal
            apply reduction.events.overlapEmbedding.injective
            apply Subtype.ext
            exact congrArg (fun event : OverlapOccurrenceOn epsilon delta
              (associatedTransportTime data tau) => event.1) equal }
      collision_time := reduction.events.collision_time
      overlap_time := reduction.events.overlap_time }
  collision_incidence := by
    intro atom segment side incidence
    have touches := reduction.collision_incidence atom segment side incidence
    have before : (reduction.events.collisionEquiv atom).time <
        associatedTransportTime data tau := by
      apply lt_of_le_of_ne (reduction.events.collisionEquiv atom).time_mem_window.2
      intro equal
      exact noSource (equal ▸ (reduction.events.collisionEquiv atom).collisionAt)
    change
      (history.maximalPieceEquiv sourceContinuous targetContinuous
        (reduction.segmentPieceEquiv segment)).1.ApproachesTimeFromSide side
          (reduction.events.collisionEquiv atom).time ∧
      ParticleParticipatesInCollisionAt epsilon delta
        (reduction.events.collisionEquiv atom).time
        (history.maximalPieceEquiv sourceContinuous targetContinuous
          (reduction.segmentPieceEquiv segment)).1.particle
    constructor
    · exact (history.maximalPieceEquiv_approachesTimeFromSide_iff
        sourceContinuous targetContinuous (reduction.segmentPieceEquiv segment)
        side (reduction.events.collisionEquiv atom).time before).mpr touches.1
    · rw [history.maximalPieceEquiv_particle]
      obtain ⟨other, normal, actual⟩ := touches.2
      exact ⟨other, normal,
        (history.collisionAtPair_iff_of_lt before epsilon
          (reduction.segmentPieceEquiv segment).1.particle other normal).mp actual⟩
  overlap_incidence := by
    intro atom segment side incidence
    have touches := reduction.overlap_incidence atom segment side incidence
    change
      (history.maximalPieceEquiv sourceContinuous targetContinuous
        (reduction.segmentPieceEquiv segment)).1.ApproachesTimeFromSide side
          (reduction.events.overlapEmbedding atom).time ∧
      (history.maximalPieceEquiv sourceContinuous targetContinuous
        (reduction.segmentPieceEquiv segment)).1.particle ∈
          (reduction.events.overlapEmbedding atom).pair
    constructor
    · exact (history.maximalPieceEquiv_approachesTimeFromSide_iff
        sourceContinuous targetContinuous (reduction.segmentPieceEquiv segment)
        side (reduction.events.overlapEmbedding atom).time (strictOverlaps atom)).mpr touches.1
    · rw [history.maximalPieceEquiv_particle]
      exact touches.2
  parent_time_order := reduction.parent_time_order
  sameLine_sameParticle := by
    intro first second sameLine
    change
      (history.maximalPieceEquiv sourceContinuous targetContinuous
        (reduction.segmentPieceEquiv first)).1.particle =
      (history.maximalPieceEquiv sourceContinuous targetContinuous
        (reduction.segmentPieceEquiv second)).1.particle
    rw [history.maximalPieceEquiv_particle, history.maximalPieceEquiv_particle]
    exact reduction.sameLine_sameParticle first second sameLine
  layer_time := reduction.layer_time

/-- All original atom clocks are unchanged, including selected overlaps. -/
theorem transportClosedHistoryOfStrictOverlaps_eventTime (atom : data.incidence.Atom) :
    (reduction.transportClosedHistoryOfStrictOverlaps history sourceContinuous
      targetContinuous noSource noTarget strictOverlaps targetAdmissible).events.eventTime atom =
      reduction.events.eventTime atom := rfl

/-- Each original segment keeps its actual physical owner. -/
theorem transportClosedHistoryOfStrictOverlaps_particle
    (segment : data.incidence.MaximalOvSegment) :
    ((reduction.transportClosedHistoryOfStrictOverlaps history sourceContinuous
      targetContinuous noSource noTarget strictOverlaps targetAdmissible).segmentPieceEquiv
        segment).1.particle = (reduction.segmentPieceEquiv segment).1.particle :=
  history.maximalPieceEquiv_particle sourceContinuous targetContinuous _

/-- Each selected original overlap retains its specified unordered pair;
simultaneous overlaps on different pairs are not collapsed. -/
theorem transportClosedHistoryOfStrictOverlaps_overlapPair
    (atom : data.incidence.OverlapAtom) :
    ((reduction.transportClosedHistoryOfStrictOverlaps history sourceContinuous
      targetContinuous noSource noTarget strictOverlaps targetAdmissible).events.overlapEmbedding
        atom).pair = (reduction.events.overlapEmbedding atom).pair := rfl

end

end Boltzmann.Molecule.AssociatedTopologicalReduction
