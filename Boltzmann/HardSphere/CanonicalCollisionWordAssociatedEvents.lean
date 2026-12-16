module

public import Boltzmann.HardSphere.CanonicalCollisionWordMoleculeData
public import Boltzmann.HardSphere.HistoryFreeContinuationAmbientOccurrences
public import Boltzmann.Molecule.AssociatedTopologicalReduction

/-!
# Actual associated events of the canonical collision-word molecule

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and
3.15--3.17, Definition 3.22 and Remark 3.24, printed pages 27--30
and 32--33. The constructed molecule starts at layer one, so its
actual associated duration is the supplied CLOSED ambient horizon
ell*tau. That horizon may strictly exceed the original history query.

Its original C-atoms correspond to ALL actual closed-window collision
occurrences of the literal incoming-history free continuation. The
event clock is exactly the original sorted atom time, not merely a
clock recovered from a chosen equal-cardinality event map. Original
O-atoms are absent by the literal C-only construction; the empty-domain
overlap embedding does NOT claim that the trajectory has no overlaps.

All layer-time conclusions are CLOSED-window statements, allowing zero
and grid-boundary events. No noGrid or strict time-domain premise,
governing certificate, positive dimension or diameter, segment-piece
equivalence, full associated reduction or original-future equality is
asserted. The supplied regularity is for the original trajectory at its
query horizon, not an assumed regularity certificate for the continuation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.RegularTrajectoryOn

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {query : ℝ≥0}
  (regular : RegularTrajectoryOn epsilon gamma query)
  (ell : ℕ) (ellPositive : 1 ≤ ell) (tau : PositiveLayerWidth)
  (queryBound : query ≤ (ell : ℝ≥0) * tau.1)

/-- The original associated duration is exactly the supplied ambient
horizon, using the constructed molecule's actual lowest layer one. -/
theorem strictPastCollisionWordMoleculeData_associatedTransportTime :
    associatedTransportTime
        (regular.strictPastCollisionWordMoleculeData ell ellPositive tau queryBound) tau.1 =
      (ell : ℝ≥0) * tau.1 := by
  calc
    _ = reductionHorizon
        (regular.strictPastCollisionWordMoleculeData ell ellPositive tau queryBound) tau.1 :=
      associatedTransportTime_eq_reductionHorizon_of_ellLo_eq_one (by rfl)
    _ = _ := regular.strictPastCollisionWordMoleculeData_horizon
      ell ellPositive tau queryBound

/-- The original overlap-atom carrier is genuinely empty because every
constructed word atom has kind C, independently of incidental overlaps. -/
theorem strictPastCollisionWordMoleculeData_overlapAtom_isEmpty :
    IsEmpty
      (regular.strictPastCollisionWordMoleculeData ell ellPositive tau queryBound).incidence.OverlapAtom := by
  refine ⟨fun atom => ?_⟩
  have impossible := atom.2
  change AtomKind.C = AtomKind.O at impossible
  cases impossible

/-- The actual original associated event structure: unchanged atom clocks,
the proved closed ambient collision equivalence, and an empty-domain
overlap embedding. No event alignment is supplied as a premise. -/
def strictPastCollisionWordAssociatedEvents :
    AssociatedAtomEventCorrespondence
      (regular.strictPastCollisionWordMoleculeData ell ellPositive tau queryBound) epsilon
      (historyFreeContinuation (restrictTrajectory gamma query)) tau.1 := by
  let ambient := associatedTransportTime
    (regular.strictPastCollisionWordMoleculeData ell ellPositive tau queryBound) tau.1
  have queryLe : query ≤ ambient := by
    dsimp only [ambient]
    rw [regular.strictPastCollisionWordMoleculeData_associatedTransportTime
      ell ellPositive tau queryBound]
    exact queryBound
  have noOverlap :
      (regular.strictPastCollisionWordMoleculeData ell ellPositive tau queryBound).incidence.OverlapAtom →
        False :=
    (regular.strictPastCollisionWordMoleculeData_overlapAtom_isEmpty
      ell ellPositive tau queryBound).false
  exact {
    eventTime := regular.strictPastCollisionWordAtomTime
    collisionEquiv := regular.strictPastCollisionWordAmbientContinuationOccurrenceEquiv
      ambient queryLe
    overlapEmbedding := {
      toFun := fun atom => (noOverlap atom).elim
      inj' := fun atom _ _ => (noOverlap atom).elim }
    collision_time := fun atom =>
      (regular.strictPastCollisionWordAmbientContinuationOccurrenceEquiv_time
        ambient queryLe atom).symm
    overlap_time := fun atom => (noOverlap atom).elim }

/-- The stored event-time map is definitionally the SAME original atom clock. -/
theorem strictPastCollisionWordAssociatedEvents_eventTime
    (atom : (regular.strictPastCollisionWordMoleculeData
      ell ellPositive tau queryBound).incidence.Atom) :
    (regular.strictPastCollisionWordAssociatedEvents ell ellPositive tau queryBound).eventTime atom =
      regular.strictPastCollisionWordAtomTime atom := rfl

/-- The actual ambient collision occurrence retains that SAME atom time. -/
theorem strictPastCollisionWordAssociatedEvents_collision_time
    (atom : (regular.strictPastCollisionWordMoleculeData
      ell ellPositive tau queryBound).incidence.CollisionAtom) :
    ((regular.strictPastCollisionWordAssociatedEvents
      ell ellPositive tau queryBound).collisionEquiv atom).time =
      regular.strictPastCollisionWordAtomTime atom.1 :=
  ((regular.strictPastCollisionWordAssociatedEvents
    ell ellPositive tau queryBound).collision_time atom).symm

/-- The inverse collision correspondence recovers the literal ambient
occurrence time on its SAME original constructed atom. -/
theorem strictPastCollisionWordAssociatedEvents_collisionEquiv_symm_time
    (event : CollisionOccurrenceOn epsilon
      (historyFreeContinuation (restrictTrajectory gamma query))
      (associatedTransportTime
        (regular.strictPastCollisionWordMoleculeData ell ellPositive tau queryBound) tau.1)) :
    regular.strictPastCollisionWordAtomTime
        (((regular.strictPastCollisionWordAssociatedEvents
          ell ellPositive tau queryBound).collisionEquiv.symm event).1) = event.time := by
  have clock := (regular.strictPastCollisionWordAssociatedEvents
    ell ellPositive tau queryBound).collision_time
      ((regular.strictPastCollisionWordAssociatedEvents
        ell ellPositive tau queryBound).collisionEquiv.symm event)
  rw [Equiv.apply_symm_apply] at clock
  exact clock

/-- Each original event belongs to its original CLOSED associated layer
window. Zero and grid-boundary times are retained; no strict D is used. -/
theorem strictPastCollisionWordAssociatedEvents_layer_time
    (atom : (regular.strictPastCollisionWordMoleculeData
      ell ellPositive tau queryBound).incidence.Atom) :
    (regular.strictPastCollisionWordAssociatedEvents ell ellPositive tau queryBound).eventTime atom ∈
      associatedLayerTimeWindow
        (regular.strictPastCollisionWordMoleculeData ell ellPositive tau queryBound) tau.1
        ((regular.strictPastCollisionWordMoleculeData
          ell ellPositive tau queryBound).layers.atomLayer atom) := by
  rw [regular.strictPastCollisionWordAssociatedEvents_eventTime]
  rw [associatedLayerTimeWindow_eq_layerTimeWindow_of_ellLo_eq_one
    (data := regular.strictPastCollisionWordMoleculeData ell ellPositive tau queryBound)
    (tau := tau.1) (by rfl)]
  exact regular.strictPastCollisionWordMoleculeData_layer_time
    ell ellPositive tau queryBound atom

end

end Boltzmann.HardSphere.RegularTrajectoryOn
