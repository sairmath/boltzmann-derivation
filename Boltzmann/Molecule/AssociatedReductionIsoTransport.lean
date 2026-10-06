module

public import Boltzmann.Molecule.AssociatedTopologicalReduction
public import Boltzmann.Molecule.Isomorphism
public import Boltzmann.Molecule.TrajectoryPieceTransport

/-!
# Transport of the atom-event correspondence along an isomorphism

A molecule-data isomorphism together with a trajectory conjugation
carries an atom-event correspondence from one carrier to the other: the
event time of a target atom is the event time of its preimage, and the
collision and overlap assignments compose the atom equivalences with the
occurrence correspondences of the conjugate trajectories.  Equal layer
bounds identify the two associated transport horizons, so occurrence
carriers are compared over the same time carrier without casts.

Everything here is proved; no boundary is consumed.
-/

@[expose] public section

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- Collision atoms correspond along a raw-incidence isomorphism. -/
def RawIncidenceIso.collisionAtomEquiv {M M' : RawIncidence}
    (iso : RawIncidenceIso M M') :
    M.CollisionAtom ≃ M'.CollisionAtom :=
  Equiv.subtypeEquiv iso.atomEquiv (fun atom => by
    rw [iso.atomKind_map])

/-- The canonical line-index equivalence of a raw-incidence
isomorphism. -/
def RawIncidenceIso.lineIndexEquiv {M M' : RawIncidence}
    (iso : RawIncidenceIso M M') :
    Fin M.lineCount ≃ Fin M'.lineCount :=
  Identity.equivFin.symm.trans (iso.lineEquiv.trans Identity.equivFin)

/-- Overlap atoms correspond along a raw-incidence isomorphism. -/
def RawIncidenceIso.overlapAtomEquiv {M M' : RawIncidence}
    (iso : RawIncidenceIso M M') :
    M.OverlapAtom ≃ M'.OverlapAtom :=
  Equiv.subtypeEquiv iso.atomEquiv (fun atom => by
    rw [iso.atomKind_map])

/-- Equal layer bounds identify the associated transport horizons. -/
theorem associatedTransportTime_eq_of_bounds
    {source target : MoleculeData}
    (hbounds : source.layers.bounds = target.layers.bounds) (tau : ℝ≥0) :
    associatedTransportTime source tau =
      associatedTransportTime target tau := by
  unfold associatedTransportTime associatedLayerCount
  rw [hbounds]

/-- Reindex a collision-occurrence carrier along an equality of
horizons: the underlying times are untouched. -/
def collisionOccurrenceHorizonCast {d n : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d n} {T T' : ℝ≥0} (h : T = T') :
    CollisionOccurrenceOn epsilon gamma T ≃
      CollisionOccurrenceOn epsilon gamma T' :=
  Equiv.subtypeEquivRight (fun t => by rw [h])

/-- Reindex an overlap-occurrence carrier along an equality of horizons:
the underlying events are untouched. -/
def overlapOccurrenceHorizonCast {d n : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d n} {T T' : ℝ≥0} (h : T = T') :
    OverlapOccurrenceOn epsilon gamma T ≃
      OverlapOccurrenceOn epsilon gamma T' :=
  Equiv.subtypeEquivRight (fun event => by rw [h])

/-- Transport an atom-event correspondence along a molecule-data
isomorphism and a trajectory conjugation. -/
def AssociatedAtomEventCorrespondence.isoTransport
    {d n n' : ℕ} {source target : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d n} {gamma' : RawTrajectory d n'}
    {e : Fin n ≃ Fin n'} {tau : ℝ≥0}
    (iso : MoleculeDataIso source target)
    (h : TrajectoryConjugate gamma gamma' e)
    (events : AssociatedAtomEventCorrespondence source epsilon gamma tau) :
    AssociatedAtomEventCorrespondence target epsilon gamma' tau where
  eventTime atom :=
    events.eventTime (iso.incidenceIso.atomEquiv.symm atom)
  collisionEquiv :=
    iso.incidenceIso.collisionAtomEquiv.symm.trans
      (events.collisionEquiv.trans
        ((h.collisionOccurrenceEquiv epsilon).trans
          (collisionOccurrenceHorizonCast
            (associatedTransportTime_eq_of_bounds iso.bounds_eq tau))))
  overlapEmbedding :=
    (iso.incidenceIso.overlapAtomEquiv.symm.toEmbedding).trans
      (events.overlapEmbedding.trans
        (((h.overlapOccurrenceEquiv epsilon).trans
          (overlapOccurrenceHorizonCast
            (associatedTransportTime_eq_of_bounds
              iso.bounds_eq tau))).toEmbedding))
  collision_time atom :=
    events.collision_time (iso.incidenceIso.collisionAtomEquiv.symm atom)
  overlap_time atom :=
    events.overlap_time (iso.incidenceIso.overlapAtomEquiv.symm atom)

/-- The velocity-discontinuity time sets of conjugate trajectories are
equal: discontinuity of any particle corresponds across the index
equivalence. -/
theorem TrajectoryConjugate.velocityDiscontinuityTimes_eq
    {d n n' : ℕ} {gamma : RawTrajectory d n}
    {gamma' : RawTrajectory d n'} {e : Fin n ≃ Fin n'}
    (h : TrajectoryConjugate gamma gamma' e) :
    velocityDiscontinuityTimes gamma = velocityDiscontinuityTimes gamma' := by
  ext t
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨e i, (h.velocityDiscontinuousAt_iff i t).mp hi⟩
  · rintro ⟨i, hi⟩
    refine ⟨e.symm i, (h.velocityDiscontinuousAt_iff (e.symm i) t).mpr ?_⟩
    rwa [e.apply_symm_apply]

/-- Local admissibility transfers along a trajectory conjugation. -/
theorem TrajectoryConjugate.admissibleTrajectoryOn_map
    {d n n' : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d n}
    {gamma' : RawTrajectory d n'} {e : Fin n ≃ Fin n'}
    (h : TrajectoryConjugate gamma gamma' e) {times : Set ℝ≥0}
    (hadmissible : AdmissibleTrajectoryOn epsilon gamma times) :
    AdmissibleTrajectoryOn epsilon gamma' times where
  piecewiseAffine particle := by
    obtain ⟨breakTimes, hdiscrete, hflight⟩ :=
      hadmissible.piecewiseAffine (e.symm particle)
    refine ⟨breakTimes, hdiscrete, ?_⟩
    intro a b ha hb hab hdisjoint
    have hpiece := (h.freeFlight_iff (e.symm particle) _).mp
      (hflight a b ha hb hab hdisjoint)
    rwa [e.apply_symm_apply] at hpiece
  positionContinuous particle := by
    have hcontinuous := hadmissible.positionContinuous (e.symm particle)
    rw [h.position_eq (e.symm particle), e.apply_symm_apply]
      at hcontinuous
    exact hcontinuous
  velocityLeftContinuous particle time ht := by
    have hleft := hadmissible.velocityLeftContinuous
      (e.symm particle) time ht
    rw [h.velocity_eq (e.symm particle), e.apply_symm_apply] at hleft
    exact hleft
  discontinuityTimesDiscrete := by
    rw [← h.velocityDiscontinuityTimes_eq]
    exact hadmissible.discontinuityTimesDiscrete
  collisionLaw := by
    intro time ht hdiscontinuous
    rw [← h.velocityDiscontinuityTimes_eq] at hdiscontinuous
    exact (h.collisionAt_iff epsilon time).mp
      (hadmissible.collisionLaw ht hdiscontinuous)

/-- Rewrite the trajectory argument of an associated topological
reduction along an equality of trajectories. -/
def AssociatedTopologicalReduction.trajectoryCast
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma gamma' : RawTrajectory d data.incidence.lineCount}
    {tau : ℝ≥0} (h : gamma = gamma')
    (reduction : AssociatedTopologicalReduction data epsilon gamma tau) :
    AssociatedTopologicalReduction data epsilon gamma' tau :=
  h ▸ reduction

/-- The trajectory cast preserves the time carrier of every represented
piece. -/
@[simp]
theorem AssociatedTopologicalReduction.trajectoryCast_segmentPieceEquiv_times
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma gamma' : RawTrajectory d data.incidence.lineCount}
    {tau : ℝ≥0} (h : gamma = gamma')
    (reduction : AssociatedTopologicalReduction data epsilon gamma tau)
    (segment : data.incidence.MaximalOvSegment) :
    (((reduction.trajectoryCast h).segmentPieceEquiv segment).1).times =
      ((reduction.segmentPieceEquiv segment).1).times := by
  subst h
  rfl

/-- The trajectory cast preserves the particle of every represented
piece. -/
@[simp]
theorem AssociatedTopologicalReduction.trajectoryCast_segmentPieceEquiv_particle
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma gamma' : RawTrajectory d data.incidence.lineCount}
    {tau : ℝ≥0} (h : gamma = gamma')
    (reduction : AssociatedTopologicalReduction data epsilon gamma tau)
    (segment : data.incidence.MaximalOvSegment) :
    (((reduction.trajectoryCast h).segmentPieceEquiv
        segment).1).particle =
      ((reduction.segmentPieceEquiv segment).1).particle := by
  subst h
  rfl

/-- The trajectory cast preserves every event time. -/
@[simp]
theorem AssociatedTopologicalReduction.trajectoryCast_events_eventTime
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma gamma' : RawTrajectory d data.incidence.lineCount}
    {tau : ℝ≥0} (h : gamma = gamma')
    (reduction : AssociatedTopologicalReduction data epsilon gamma tau)
    (atom : data.incidence.Atom) :
    (reduction.trajectoryCast h).events.eventTime atom =
      reduction.events.eventTime atom := by
  subst h
  rfl

/-- Full-axis admissibility transfers along a trajectory conjugation. -/
theorem TrajectoryConjugate.admissibleTrajectory_map
    {d n n' : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d n}
    {gamma' : RawTrajectory d n'} {e : Fin n ≃ Fin n'}
    (h : TrajectoryConjugate gamma gamma' e)
    (hadmissible : AdmissibleTrajectory epsilon gamma) :
    AdmissibleTrajectory epsilon gamma' where
  piecewiseAffine particle := by
    obtain ⟨breakTimes, hdiscrete, hflight⟩ :=
      hadmissible.piecewiseAffine (e.symm particle)
    refine ⟨breakTimes, hdiscrete, ?_⟩
    intro a b hab hdisjoint
    have hpiece := (h.freeFlight_iff (e.symm particle) _).mp
      (hflight a b hab hdisjoint)
    rwa [e.apply_symm_apply] at hpiece
  positionContinuous particle := by
    have hcontinuous := hadmissible.positionContinuous (e.symm particle)
    rw [h.position_eq (e.symm particle), e.apply_symm_apply]
      at hcontinuous
    exact hcontinuous
  velocityLeftContinuous particle time := by
    have hleft := hadmissible.velocityLeftContinuous
      (e.symm particle) time
    unfold VelocityLeftContinuousAt at hleft ⊢
    rw [h.velocity_eq (e.symm particle), e.apply_symm_apply] at hleft
    exact hleft
  discontinuityTimesDiscrete := by
    rw [← h.velocityDiscontinuityTimes_eq]
    exact hadmissible.discontinuityTimesDiscrete
  collisionLaw := by
    intro time hdiscontinuous
    rw [← h.velocityDiscontinuityTimes_eq] at hdiscontinuous
    exact (h.collisionAt_iff epsilon time).mp
      (hadmissible.collisionLaw hdiscontinuous)

/-- Reindex a maximal-piece carrier along an equality of horizons: only
the closure clause reads the horizon. -/
def maximalPieceHorizonCast {d n : ℕ} {gamma : RawTrajectory d n}
    {T T' : ℝ≥0} (h : T = T') :
    MaximalTrajectoryLinearPiece gamma T ≃
      MaximalTrajectoryLinearPiece gamma T' := by
  subst h
  exact Equiv.refl _

end

end Boltzmann.Molecule
