module

public import Boltzmann.Molecule.Cutting.ToyTrajectoryPieceEventGap
public import Boltzmann.Molecule.Cutting.ToySortedLeftContinuity

/-!
# The actual incoming endpoint of an original free-flight interval

Continuous positions and the original left-continuous velocity extend an
open free-flight interval to its incoming right endpoint. This makes that
endpoint part of the original globally maximal incoming piece. The argument
does not attach the outgoing germ to the incoming piece, or impose a global
interval carrier beyond the two supplied endpoints.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

/-- The original incoming-value convention includes the right endpoint of
an actual open free-flight interval. Only position continuity and original
left velocity continuity at that endpoint are needed. -/
theorem toy_particleFreeFlightOn_Ioc_of_incoming
    {d N : ℕ} {gamma : RawTrajectory d N} {particle : Fin N}
    {lower upper : ℝ≥0} (horder : lower < upper)
    (hflight : ParticleFreeFlightOn gamma particle (Set.Ioo lower upper))
    (hposition : ContinuousAt (trajectoryPosition gamma particle) upper)
    (hvelocity : VelocityLeftContinuousAt gamma particle upper) :
    ParticleFreeFlightOn gamma particle (Set.Ioc lower upper) := by
  obtain ⟨initial, speed, hpositions, hvelocities⟩ := hflight
  have hclosure : upper ∈ closure (Set.Ioo lower upper) := by
    rw [closure_Ioo horder.ne]
    exact ⟨horder.le, le_rfl⟩
  have hupperVelocity : trajectoryVelocity gamma particle upper = speed :=
    (hvelocity.mono (fun _ ht => ht.2.le)).eq_const_of_mem_closure hclosure hvelocities
  have haffine : Continuous (fun time : ℝ≥0 => initial + (time : ℝ) • speed) :=
    continuous_const.add (NNReal.continuous_coe.smul continuous_const)
  have hupperPosition : trajectoryPosition gamma particle upper =
      initial + (upper : ℝ) • speed := by
    apply sub_eq_zero.mp
    exact (hposition.sub haffine.continuousAt).continuousWithinAt.eq_const_of_mem_closure
      hclosure (fun time ht => by
        change trajectoryPosition gamma particle time - (initial + (time : ℝ) • speed) = 0
        exact sub_eq_zero.mpr (hpositions ht))
  refine ⟨initial, speed, ?_, ?_⟩
  · intro time htime
    rcases lt_or_eq_of_le htime.2 with hlt | rfl
    · exact hpositions ⟨htime.1, hlt⟩
    · exact hupperPosition
  · intro time htime
    rcases lt_or_eq_of_le htime.2 with hlt | rfl
    · exact hvelocities ⟨htime.1, hlt⟩
    · exact hupperVelocity

/-- The concrete sorted trajectory discharges the incoming regularity
premises using its proved continuous position and original left velocity. -/
theorem toySortedRodTrajectory_freeFlightOn_Ioc_of_Ioo
    {d N : ℕ} (direction : Velocity d) (epsilon : ℝ) (X V : Fin N → ℝ)
    (hV : Function.Injective V) (rank : Fin N) {lower upper : ℝ≥0}
    (horder : lower < upper)
    (hflight : ParticleFreeFlightOn (toySortedRodTrajectory direction epsilon X V)
      rank (Set.Ioo lower upper)) :
    ParticleFreeFlightOn (toySortedRodTrajectory direction epsilon X V)
      rank (Set.Ioc lower upper) :=
  toy_particleFreeFlightOn_Ioc_of_incoming horder hflight
    (toySortedRodTrajectory_position_continuous direction epsilon X V rank).continuousAt
    (toySortedRodTrajectory_velocity_leftContinuous direction epsilon X V hV rank upper)

/-- A global maximal piece containing an actual open interval also contains
its incoming right endpoint under the original endpoint regularity laws. -/
theorem toy_maximalTrajectoryLinearPiece_mem_right_of_incoming
    {d N : ℕ} {gamma : RawTrajectory d N} {horizon : ℝ≥0}
    (piece : MaximalTrajectoryLinearPiece gamma horizon) {lower upper : ℝ≥0}
    (horder : lower < upper) (hinterval : Set.Ioo lower upper ⊆ piece.1.times)
    (hposition : ContinuousAt (trajectoryPosition gamma piece.1.particle) upper)
    (hvelocity : VelocityLeftContinuousAt gamma piece.1.particle upper) :
    upper ∈ piece.1.times := by
  have hflight : ParticleFreeFlightOn gamma piece.1.particle (Set.Ioo lower upper) := by
    obtain ⟨initial, speed, hpositions, hvelocities⟩ := piece.1.freeFlight
    exact ⟨initial, speed, fun _ ht => hpositions (hinterval ht),
      fun _ ht => hvelocities (hinterval ht)⟩
  have hclosed := toy_particleFreeFlightOn_Ioc_of_incoming horder hflight hposition hvelocity
  obtain ⟨time, htime⟩ := Set.nonempty_Ioo.mpr horder
  have hsubset := toy_maximalTrajectoryLinearPiece_absorbs_freeFlight piece
    (show (Set.Ioc lower upper).OrdConnected from inferInstance) hclosed
    (hinterval htime) ⟨htime.1, htime.2.le⟩
  exact hsubset ⟨horder, le_rfl⟩

end Boltzmann.Molecule
