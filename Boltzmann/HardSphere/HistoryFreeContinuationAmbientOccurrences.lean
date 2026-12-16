module

public import Boltzmann.Molecule.HistoryFreeContinuationOccurrences
public import Boltzmann.HardSphere.PhysicalCollisionWordActualEvents

/-!
# Exact continuation occurrences in a larger closed ambient window

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 3.15--3.17,
printed pages 27--30. The literal incoming free continuation is cut at
`query`, but its closed occurrence carrier is read on a separate ambient
window ending at `ambient`, with `query ≤ ambient`. Its actual collisions
are precisely the original occurrences strictly before `query`.

Both maps preserve the actual event time. For a regular original history,
composition with the constructed chronological word's actual atom map
gives the literal C-atom equivalence, not an equal-cardinality choice.
Zero-time events remain when strictly before the cut; an original collision
at the cut is absent from this particular incoming free continuation.

No no-zero, no-terminal, grid-avoidance, governing-certificate, layer,
reduction-existence, or new finiteness premise is introduced. This is an
event-carrier bridge, not a full associated reduction or an identification
of the original trajectory's future with its free continuation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

/-- The closed occurrence carrier on any ambient window containing the
cut corresponds exactly to the original strict-past occurrences. -/
def historyFreeContinuationAmbientCollisionOccurrenceEquiv
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    (admissible : AdmissibleTrajectory epsilon gamma)
    (query ambient : ℝ≥0) (queryLe : query ≤ ambient) :
    CollisionOccurrenceOn epsilon
        (historyFreeContinuation (restrictTrajectory gamma query)) ambient ≃
      {event : CollisionOccurrenceOn epsilon gamma query // event.time < query} where
  toFun event := by
    have collision :=
      (collisionAt_historyFreeContinuation_iff admissible query event.time).mp
        event.collisionAt
    exact ⟨⟨event.time, ⟨bot_le, collision.1.le⟩, collision.2⟩, collision.1⟩
  invFun event :=
    ⟨event.1.time,
      ⟨event.1.time_mem_window.1, event.1.time_mem_window.2.trans queryLe⟩,
      (collisionAt_historyFreeContinuation_iff admissible query event.1.time).mpr
        ⟨event.2, event.1.collisionAt⟩⟩
  left_inv event := by
    apply Subtype.ext
    rfl
  right_inv event := by
    apply Subtype.ext
    apply Subtype.ext
    rfl

/-- Reading an ambient occurrence as an original event does not change its clock. -/
theorem historyFreeContinuationAmbientCollisionOccurrenceEquiv_time
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    (admissible : AdmissibleTrajectory epsilon gamma)
    (query ambient : ℝ≥0) (queryLe : query ≤ ambient)
    (event : CollisionOccurrenceOn epsilon
      (historyFreeContinuation (restrictTrajectory gamma query)) ambient) :
    (historyFreeContinuationAmbientCollisionOccurrenceEquiv
      admissible query ambient queryLe event).1.time = event.time :=
  rfl

/-- The original strict event is inserted at its SAME time in the ambient window. -/
theorem historyFreeContinuationAmbientCollisionOccurrenceEquiv_symm_time
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    (admissible : AdmissibleTrajectory epsilon gamma)
    (query ambient : ℝ≥0) (queryLe : query ≤ ambient)
    (event : {event : CollisionOccurrenceOn epsilon gamma query // event.time < query}) :
    ((historyFreeContinuationAmbientCollisionOccurrenceEquiv
      admissible query ambient queryLe).symm event).time = event.1.time :=
  rfl

namespace RegularTrajectoryOn

variable {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
  {query : ℝ≥0} (regular : RegularTrajectoryOn epsilon gamma query)

/-- The SAME constructed collision atoms name all closed occurrences of the
incoming continuation on the larger ambient window. -/
def strictPastCollisionWordAmbientContinuationOccurrenceEquiv
    (ambient : ℝ≥0) (queryLe : query ≤ ambient) :
    (physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs).CollisionAtom ≃
      CollisionOccurrenceOn epsilon
        (historyFreeContinuation (restrictTrajectory gamma query)) ambient :=
  regular.strictPastCollisionWordAtomOccurrenceEquiv.trans
    (historyFreeContinuationAmbientCollisionOccurrenceEquiv
      regular.admissible query ambient queryLe).symm

/-- Forward atom correspondence retains the actual original atom clock. -/
theorem strictPastCollisionWordAmbientContinuationOccurrenceEquiv_time
    (ambient : ℝ≥0) (queryLe : query ≤ ambient)
    (atom : (physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs).CollisionAtom) :
    (regular.strictPastCollisionWordAmbientContinuationOccurrenceEquiv
      ambient queryLe atom).time = regular.strictPastCollisionWordAtomTime atom.1 :=
  rfl

/-- Inverse atom correspondence recovers that SAME ambient occurrence time. -/
theorem strictPastCollisionWordAmbientContinuationOccurrenceEquiv_symm_time
    (ambient : ℝ≥0) (queryLe : query ≤ ambient)
    (event : CollisionOccurrenceOn epsilon
      (historyFreeContinuation (restrictTrajectory gamma query)) ambient) :
    regular.strictPastCollisionWordAtomTime
        ((regular.strictPastCollisionWordAmbientContinuationOccurrenceEquiv
          ambient queryLe).symm event).1 = event.time :=
  congrArg (fun occurrence : CollisionOccurrenceOn epsilon
    (historyFreeContinuation (restrictTrajectory gamma query)) ambient => occurrence.time)
    ((regular.strictPastCollisionWordAmbientContinuationOccurrenceEquiv
      ambient queryLe).apply_symm_apply event)

end RegularTrajectoryOn

end

end Boltzmann.HardSphere
