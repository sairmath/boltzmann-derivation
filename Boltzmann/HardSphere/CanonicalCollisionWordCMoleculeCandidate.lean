module

public import Boltzmann.HardSphere.CanonicalCollisionWordClosedReduction
public import Boltzmann.Molecule.CMoleculeReduction

/-!
# A genuine original C-molecule reduction candidate for a finite history

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and Remark 3.9,
Definitions 3.15--3.17, Definition 3.22 and Remark 3.24, printed pages
27--30 and 32--33. At lowest layer one, the associated and original
closed horizons are equal. Equality transport retains the actual global
maximal pieces, event identities, clocks and BOTH incidence sides.

The actual canonical closed reduction therefore supplies the EXISTING
CMoleculeReductionCandidate, rather than assuming a candidate or a molecule.
Its trajectory is the literal incoming-history free continuation and its
data are the constructed chronological word data, including every physical
particle and isolated line. Dimension and diameter positivity come from
the actual modified-dynamics certificate; no extra such premise is needed.

This proves existence for this finite-history construction, not uniqueness
of whole molecule data, links or closed layer choices. Zero and grid events
strictly before the query remain. No strict D, noGrid, prescribed terminal
band, semantic oracle, measurability, or original-future identity is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open scoped NNReal

noncomputable section

namespace Boltzmann.Molecule

open Boltzmann.HardSphere

private theorem castMaximalPiece_particle
    {d N : ℕ} {trajectory : RawTrajectory d N} {first last : ℝ≥0}
    (same : first = last) (piece : MaximalTrajectoryLinearPiece trajectory first) :
    ((Equiv.cast (congrArg (MaximalTrajectoryLinearPiece trajectory) same)) piece).1.particle =
      piece.1.particle := by
  subst last
  rfl

private theorem castCollisionOccurrence_time
    {d N : ℕ} {epsilon : ℝ} {trajectory : RawTrajectory d N} {first last : ℝ≥0}
    (same : first = last) (event : CollisionOccurrenceOn epsilon trajectory first) :
    ((Equiv.cast (congrArg (CollisionOccurrenceOn epsilon trajectory) same)) event).time =
      event.time := by
  subst last
  rfl

private theorem castOverlapOccurrence_time
    {d N : ℕ} {epsilon : ℝ} {trajectory : RawTrajectory d N} {first last : ℝ≥0}
    (same : first = last) (event : OverlapOccurrenceOn epsilon trajectory first) :
    ((Equiv.cast (congrArg (OverlapOccurrenceOn epsilon trajectory) same)) event).time =
      event.time := by
  subst last
  rfl

private theorem castMaximalPiece_touchesCollision
    {d N : ℕ} {epsilon : ℝ} {trajectory : RawTrajectory d N} {first last : ℝ≥0}
    (same : first = last) (piece : MaximalTrajectoryLinearPiece trajectory first)
    (side : Side) (event : CollisionOccurrenceOn epsilon trajectory first) :
    ((Equiv.cast (congrArg (MaximalTrajectoryLinearPiece trajectory) same)) piece).1.TouchesCollisionOnSide side
          ((Equiv.cast (congrArg (CollisionOccurrenceOn epsilon trajectory) same)) event) ↔
      piece.1.TouchesCollisionOnSide side event := by
  subst last
  rfl

private theorem castMaximalPiece_touchesOverlap
    {d N : ℕ} {epsilon : ℝ} {trajectory : RawTrajectory d N} {first last : ℝ≥0}
    (same : first = last) (piece : MaximalTrajectoryLinearPiece trajectory first)
    (side : Side) (event : OverlapOccurrenceOn epsilon trajectory first) :
    ((Equiv.cast (congrArg (MaximalTrajectoryLinearPiece trajectory) same)) piece).1.TouchesOverlapOnSide side
          ((Equiv.cast (congrArg (OverlapOccurrenceOn epsilon trajectory) same)) event) ↔
      piece.1.TouchesOverlapOnSide side event := by
  subst last
  rfl

/-- At the SAME lowest layer one, convert every field to the original
Definition-3.8 certificate by the proved equality of the closed horizons. -/
def AssociatedTopologicalReduction.toTopologicalReduction
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {trajectory : RawTrajectory d N} {tau : ℝ≥0}
    (reduction : AssociatedTopologicalReduction data epsilon trajectory tau)
    (firstLayer : data.layers.bounds.ellLo = 1) :
    TopologicalReduction data epsilon trajectory tau := by
  let same := associatedTransportTime_eq_reductionHorizon_of_ellLo_eq_one
    (tau := tau) firstLayer
  let pieces := Equiv.cast (congrArg (MaximalTrajectoryLinearPiece trajectory) same)
  let collisions := Equiv.cast (congrArg (CollisionOccurrenceOn epsilon trajectory) same)
  let overlaps := Equiv.cast (congrArg (OverlapOccurrenceOn epsilon trajectory) same)
  refine
    { dimension_at_least_two := reduction.dimension_at_least_two
      firstLayer_eq_one := firstLayer
      epsilon_pos := reduction.epsilon_pos
      tau_pos := reduction.tau_pos
      moleculeWellFormed := reduction.moleculeWellFormed
      trajectoryAdmissible := ?_
      segmentPieceEquiv := reduction.segmentPieceEquiv.trans pieces
      events := {
        eventTime := reduction.events.eventTime
        collisionEquiv := reduction.events.collisionEquiv.trans collisions
        overlapEmbedding := reduction.events.overlapEmbedding.trans overlaps.toEmbedding
        collision_time := ?_
        overlap_time := ?_ }
      collision_incidence := ?_
      overlap_incidence := ?_
      parent_time_order := reduction.parent_time_order
      sameLine_sameParticle := ?_
      layer_time := ?_ }
  · rw [← associatedReductionTimeWindow_eq_reductionTimeWindow_of_ellLo_eq_one firstLayer]
    exact reduction.trajectoryAdmissible
  · intro atom
    exact (reduction.events.collision_time atom).trans
      (castCollisionOccurrence_time same (reduction.events.collisionEquiv atom)).symm
  · intro atom
    exact (reduction.events.overlap_time atom).trans
      (castOverlapOccurrence_time same (reduction.events.overlapEmbedding atom)).symm
  · intro atom segment side incidence
    exact (castMaximalPiece_touchesCollision same (reduction.segmentPieceEquiv segment)
      side (reduction.events.collisionEquiv atom)).mpr
        (reduction.collision_incidence atom segment side incidence)
  · intro atom segment side incidence
    exact (castMaximalPiece_touchesOverlap same (reduction.segmentPieceEquiv segment)
      side (reduction.events.overlapEmbedding atom)).mpr
        (reduction.overlap_incidence atom segment side incidence)
  · intro first second related
    change (pieces (reduction.segmentPieceEquiv first)).1.particle =
      (pieces (reduction.segmentPieceEquiv second)).1.particle
    exact (castMaximalPiece_particle same (reduction.segmentPieceEquiv first)).trans
      ((reduction.sameLine_sameParticle first second related).trans
        (castMaximalPiece_particle same (reduction.segmentPieceEquiv second)).symm)
  · intro atom
    rw [← associatedLayerTimeWindow_eq_layerTimeWindow_of_ellLo_eq_one firstLayer]
    exact reduction.layer_time atom

/-- The conversion keeps the stored clock function definitionally unchanged. -/
theorem AssociatedTopologicalReduction.toTopologicalReduction_eventTime
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {trajectory : RawTrajectory d N} {tau : ℝ≥0}
    (reduction : AssociatedTopologicalReduction data epsilon trajectory tau)
    (firstLayer : data.layers.bounds.ellLo = 1) (atom : data.incidence.Atom) :
    (reduction.toTopologicalReduction firstLayer).events.eventTime atom =
      reduction.events.eventTime atom := rfl

end Boltzmann.Molecule

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate

open Boltzmann.Molecule

variable {d N : ℕ} {epsilon : ℝ}
  {Pro : ModifiedGoverningProperty d N epsilon}
  {initial : Configuration d N} {query : ℝ≥0}
  (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
  (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
  (ell : ℕ) (ellPositive : 1 ≤ ell) (tau : PositiveLayerWidth)
  (queryBound : query ≤ (ell : ℝ≥0) * tau.1)

/-- A constructed inhabitant of the original Remark-3.9 candidate carrier,
not a supplied reduction-existence hypothesis. -/
def strictPastCollisionWordCMoleculeCandidate :
    CMoleculeReductionCandidate d N ell epsilon
      (historyFreeContinuation (restrictTrajectory certificate.trajectory query)) tau.1 where
  data := regular.strictPastCollisionWordMoleculeData ell ellPositive tau queryBound
  highestLayer_eq := rfl
  isCMolecule := physicalCollisionWordRawIncidence_isCMolecule regular.strictPastCollisionOrderedPairs
  reduction := (certificate.strictPastCollisionWordClosedReduction
    regular ell ellPositive tau queryBound).toTopologicalReduction (by rfl)

/-- The candidate retains the exact canonical molecule, with no renaming
or alternative equal-cardinality carrier choice. -/
theorem strictPastCollisionWordCMoleculeCandidate_data :
    (certificate.strictPastCollisionWordCMoleculeCandidate
      regular ell ellPositive tau queryBound).data =
      regular.strictPastCollisionWordMoleculeData ell ellPositive tau queryBound := rfl

/-- The candidate retains all original particles, including isolated lines,
and exactly the original strict-past collision count; its link carrier is empty. -/
theorem strictPastCollisionWordCMoleculeCandidate_counts :
    (certificate.strictPastCollisionWordCMoleculeCandidate
      regular ell ellPositive tau queryBound).data.incidence.atomCount =
        regular.strictPastCollisionCount ∧
      (certificate.strictPastCollisionWordCMoleculeCandidate
        regular ell ellPositive tau queryBound).data.incidence.lineCount = N ∧
      (certificate.strictPastCollisionWordCMoleculeCandidate
        regular ell ellPositive tau queryBound).data.incidence.linkCount = 0 :=
  ⟨regular.strictPastCollisionOrderedPairs_length, rfl, rfl⟩

/-- All particle lines of the actual candidate remain full original root lines. -/
theorem strictPastCollisionWordCMoleculeCandidate_isFull :
    (certificate.strictPastCollisionWordCMoleculeCandidate
      regular ell ellPositive tau queryBound).data.IsFull :=
  physicalCollisionWordRawIncidence_isFull regular.strictPastCollisionOrderedPairs

/-- Equality transport of the horizon leaves each actual event clock unchanged. -/
theorem strictPastCollisionWordCMoleculeCandidate_eventTime
    (atom : (regular.strictPastCollisionWordMoleculeData
      ell ellPositive tau queryBound).incidence.Atom) :
    (certificate.strictPastCollisionWordCMoleculeCandidate
      regular ell ellPositive tau queryBound).reduction.events.eventTime atom =
      regular.strictPastCollisionWordAtomTime atom :=
  certificate.strictPastCollisionWordClosedReduction_eventTime
    regular ell ellPositive tau queryBound atom

end Boltzmann.HardSphere.ModifiedDynamicsCertificate

end
