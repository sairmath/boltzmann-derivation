module

public import Boltzmann.HardSphere.AlexanderIncomingEdgeEquiv
public import Boltzmann.HardSphere.AlexanderMaximalPieceHorizon

/-!
# Genuine incoming-to-closed physical piece transport across an event gap

For two observations `T < S` with no actual collision in `(T,S)`, the
incoming maximal pieces at `S` are exactly the global maximal pieces whose
closures meet `[0,T]`. Actual free flight, including the incoming value at
`S`, brings every later piece back to `T`. Conversely, closure relevance at
`T` supplies an actual time strictly below `S`. Thus terminal outgoing germs
at `T` are retained even if `T = 0` or `S` is the next collision.

The equivalence keeps literal particle labels and global time sets. The
event-gap hypotheses are explicit intermediate trajectory hypotheses, not
new certificate fields; the prescribed-prefix application derives them
from the already proved finiteness of its actual collision carrier.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open scoped NNReal

namespace Boltzmann.Molecule

open Boltzmann.HardSphere Set

variable {d N : ℕ} {ε : ℝ} {Pro : ModifiedGoverningProperty d N ε}
  {Z : Boltzmann.Configuration d N} (certificate : ModifiedDynamicsCertificate ε Pro Z)
  {T S : ℝ≥0} (after : T < S)
  (noEvents : ∀ t ∈ Ioo T S, ¬ CollisionAt ε certificate.trajectory t)

include after noEvents

/-- A later incoming piece actually reaches the old horizon in closure.
The same-particle free flight on `(T,S]` proves the nontrivial direction. -/
theorem alexander_incomingPiece_closureMeetsEarlierHorizon
    (piece : AlexanderIncomingMaximalPiece certificate.trajectory S) :
    (closure piece.1.1.times ∩ Icc 0 T).Nonempty := by
  obtain ⟨t, member, _nonnegative, within⟩ := piece.2
  by_cases earlier : t ≤ T
  · exact ⟨t, subset_closure member, zero_le, earlier⟩
  · have later : T < t := lt_of_not_ge earlier
    have gap : CollisionFreeInterval ε certificate.trajectory T S :=
      ⟨after, Set.disjoint_left.mpr (fun t between collision => noEvents t between collision)⟩
    have flight := certificate.freeFlightTrajectory piece.1.1.particle
      (gap.particle piece.1.1.particle)
    have incoming := flight.alexander_Ioc after
      (certificate.admissible.positionContinuous piece.1.1.particle)
      (certificate.admissible.velocityLeftContinuous piece.1.1.particle S)
    obtain ⟨other, ⟨owner, contains⟩, _unique⟩ :=
      alexander_existsUnique_maximalPiece_of_Ioc_flight incoming after (le_refl S)
    have equal : other = piece.1 := maximalTrajectoryLinearPiece_eq_of_mem
      other piece.1 owner (contains ⟨later, within⟩) member
    have approached := (other.1.alexander_approaches_of_Ioc_subset after contains).1.mem_closure
    rw [equal] at approached
    exact ⟨T, approached, zero_le, le_rfl⟩

/-- Actual horizon transport is a bijection with the ORIGINAL closed
piece carrier, including the outgoing germs at the earlier observation. -/
def alexanderIncomingToClosedPieceEquiv :
    AlexanderIncomingMaximalPiece certificate.trajectory S ≃
      MaximalTrajectoryLinearPiece certificate.trajectory T :=
  Equiv.ofBijective
    (fun piece => alexander_rehorizonMaximalPiece piece.1 T
      (alexander_incomingPiece_closureMeetsEarlierHorizon certificate after noEvents piece))
    ⟨fun first second equal => Subtype.ext (alexander_rehorizonMaximalPiece_injective equal),
      fun piece => by
        have laterRelevant : (closure piece.1.times ∩ Icc 0 S).Nonempty := by
          obtain ⟨t, atPiece, within⟩ := piece.1.closureMeetsHorizon
          exact ⟨t, atPiece, within.1, within.2.trans after.le⟩
        let later := alexander_rehorizonMaximalPiece piece S laterRelevant
        have meets : (later.1.times ∩ Icc 0 S).Nonempty := by
          obtain ⟨t, atPiece, within⟩ := piece.1.closureMeetsHorizon
          obtain ⟨u, before, member⟩ := mem_closure_iff.mp atPiece (Iio S) isOpen_Iio
            (within.2.trans_lt after)
          exact ⟨u, member, zero_le, before.le⟩
        refine ⟨⟨later, meets⟩, ?_⟩
        apply Subtype.ext
        exact TrajectoryLinearPiece.alexander_ext _ _ rfl rfl⟩

/-- The closed-piece equivalence retains the literal physical particle. -/
theorem alexanderIncomingToClosedPieceEquiv_particle
    (piece : AlexanderIncomingMaximalPiece certificate.trajectory S) :
    (alexanderIncomingToClosedPieceEquiv certificate after noEvents piece).1.particle =
      piece.1.1.particle := rfl

/-- The equivalence retains the global time set, not merely its closure. -/
theorem alexanderIncomingToClosedPieceEquiv_times
    (piece : AlexanderIncomingMaximalPiece certificate.trajectory S) :
    (alexanderIncomingToClosedPieceEquiv certificate after noEvents piece).1.times =
      piece.1.1.times := rfl

/-- Both temporal sides, including the initial incoming singleton, survive
the exact closed-horizon transport without reversing orientation. -/
theorem alexanderIncomingToClosedPieceEquiv_approaches_iff
    (piece : AlexanderIncomingMaximalPiece certificate.trajectory S) (side : Side) (t : ℝ≥0) :
    (alexanderIncomingToClosedPieceEquiv certificate after noEvents piece).1.ApproachesTimeFromSide side t ↔
      piece.1.1.ApproachesTimeFromSide side t := Iff.rfl

end Boltzmann.Molecule
