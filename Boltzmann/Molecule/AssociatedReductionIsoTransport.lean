import Boltzmann.Molecule.AssociatedTopologicalReduction
import Boltzmann.Molecule.Isomorphism
import Boltzmann.Molecule.TrajectoryPieceTransport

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

end

end Boltzmann.Molecule
