module

public import Boltzmann.Molecule.TopologicalReduction
public import Mathlib.Topology.Order.DenselyOrdered

/-!
# Genuine global maximality from interval carriers and endpoint jumps

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8, printed
pages 27--28. These general lemmas isolate the actual interval-extension
arguments used by the initial, terminal and bond piece constructions.
The input is an existing literal `TrajectoryLinearPiece`, including its
nonempty global carrier, free-flight law and closure-horizon condition.
The endpoint velocity jumps and, at an excluded lower endpoint, velocity
left continuity are explicit assumptions about that same particle.

Any proper same-particle order-connected free-flight extension forces
constant velocity through a jumping endpoint. At an excluded endpoint,
the resulting right continuity combines with the supplied actual left
continuity. Thus genuine global maximality is derived, not assumed.

No carrier is truncated to the observation horizon. The event may be zero;
the incoming Iic carrier may be the singleton {0}, and the observation
horizon may be zero. No additional endpoint-versus-horizon inequality,
collision law, molecule, phase alignment or physical indicator is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TrajectoryLinearPiece

open Classical Filter Set Boltzmann.HardSphere
open scoped NNReal Topology

noncomputable section

variable {d N : ℕ} {gamma : RawTrajectory d N} {horizon : ℝ≥0}

/-- An included upper endpoint with an actual velocity jump makes a full
incoming half-line piece globally maximal, including the singleton at zero. -/
theorem isMaximal_of_times_eq_Iic
    (piece : TrajectoryLinearPiece gamma horizon) (time : ℝ≥0)
    (carrier : piece.times = Iic time)
    (jump : VelocityDiscontinuousAt gamma piece.particle time) :
    piece.IsMaximal := by
  rw [piece.isMaximal_iff]
  intro larger contains query hquery
  rw [carrier]
  change query ≤ time
  by_contra hnot
  have after : time < query := lt_of_not_ge hnot
  obtain ⟨_, velocity, _, hvelocity⟩ := larger.freeFlight
  have zeroMem : (0 : ℝ≥0) ∈ larger.times := by
    apply contains.2
    rw [carrier]
    change (0 : ℝ≥0) ≤ time
    exact bot_le
  apply jump
  change ContinuousAt (trajectoryVelocity gamma piece.particle) time
  rw [contains.1]
  apply (continuousAt_const : ContinuousAt
    (fun _ : ℝ≥0 ↦ velocity) time).congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds after] with nearby hnearby
  change nearby < query at hnearby
  exact hvelocity (larger.ordConnected.out zeroMem hquery ⟨bot_le, hnearby.le⟩)

/-- A full outgoing half-line piece is globally maximal when the excluded
endpoint genuinely jumps and its actual velocity path is left-continuous. -/
theorem isMaximal_of_times_eq_Ioi
    (piece : TrajectoryLinearPiece gamma horizon) (time : ℝ≥0)
    (carrier : piece.times = Ioi time)
    (jump : VelocityDiscontinuousAt gamma piece.particle time)
    (leftContinuous : VelocityLeftContinuousAt gamma piece.particle time) :
    piece.IsMaximal := by
  rw [piece.isMaximal_iff]
  intro larger contains query hquery
  rw [carrier]
  change time < query
  by_contra hnot
  have before : query ≤ time := le_of_not_gt hnot
  have after : time < time + 1 := lt_add_of_pos_right time zero_lt_one
  have postMem : time + 1 ∈ larger.times := by
    apply contains.2
    rw [carrier]
    exact after
  have eventMem : time ∈ larger.times :=
    larger.ordConnected.out hquery postMem ⟨before, after.le⟩
  have rightSubset : Ici time ⊆ larger.times := by
    intro nearby hnearby
    change time ≤ nearby at hnearby
    rcases lt_or_eq_of_le hnearby with later | equal
    · apply contains.2
      rw [carrier]
      exact later
    · simpa only [← equal] using eventMem
  obtain ⟨_, velocity, _, hvelocity⟩ := larger.freeFlight
  have rightContinuous : ContinuousWithinAt
      (trajectoryVelocity gamma piece.particle) (Ici time) time := by
    apply (continuousWithinAt_const : ContinuousWithinAt
      (fun _ : ℝ≥0 ↦ velocity) (Ici time) time).congr_of_mem
    · intro nearby hnearby
      rw [contains.1]
      exact hvelocity (rightSubset hnearby)
    · change time ≤ time
      exact le_rfl
  have left : ContinuousWithinAt
      (trajectoryVelocity gamma piece.particle) (Iic time) time := leftContinuous
  apply jump
  change ContinuousAt (trajectoryVelocity gamma piece.particle) time
  simpa only [Iic_union_Ici, continuousWithinAt_univ] using left.union rightContinuous

/-- An actual open-lower/closed-upper interval piece is globally maximal
at genuine jumps on both ends, with left continuity at its excluded end. -/
theorem isMaximal_of_times_eq_Ioc
    (piece : TrajectoryLinearPiece gamma horizon) (lower upper : ℝ≥0)
    (before : lower < upper) (carrier : piece.times = Ioc lower upper)
    (lowerJump : VelocityDiscontinuousAt gamma piece.particle lower)
    (upperJump : VelocityDiscontinuousAt gamma piece.particle upper)
    (leftContinuous : VelocityLeftContinuousAt gamma piece.particle lower) :
    piece.IsMaximal := by
  rw [piece.isMaximal_iff]
  intro larger contains query hquery
  have upperMem : upper ∈ larger.times := by
    apply contains.2
    rw [carrier]
    exact ⟨before, le_rfl⟩
  obtain ⟨_, velocity, _, hvelocity⟩ := larger.freeFlight
  rw [carrier]
  change lower < query ∧ query ≤ upper
  constructor
  · by_contra hnot
    have earlier : query ≤ lower := le_of_not_gt hnot
    have lowerMem : lower ∈ larger.times :=
      larger.ordConnected.out hquery upperMem ⟨earlier, before.le⟩
    have rightContinuous : ContinuousWithinAt
        (trajectoryVelocity gamma piece.particle) (Ici lower) lower := by
      rw [contains.1]
      apply (continuousWithinAt_const : ContinuousWithinAt
        (fun _ : ℝ≥0 ↦ velocity) (Ici lower) lower).congr_of_eventuallyEq
      · filter_upwards [self_mem_nhdsWithin,
          Filter.Eventually.filter_mono nhdsWithin_le_nhds
            (Iio_mem_nhds before)] with nearby hnearby hupper
        change lower ≤ nearby at hnearby
        change nearby < upper at hupper
        exact hvelocity (larger.ordConnected.out hquery upperMem
          ⟨earlier.trans hnearby, hupper.le⟩)
      · exact hvelocity lowerMem
    have left : ContinuousWithinAt
        (trajectoryVelocity gamma piece.particle) (Iic lower) lower := leftContinuous
    apply lowerJump
    change ContinuousAt (trajectoryVelocity gamma piece.particle) lower
    simpa only [Iic_union_Ici, continuousWithinAt_univ] using left.union rightContinuous
  · by_contra hnot
    have later : upper < query := lt_of_not_ge hnot
    obtain ⟨middle, lowerMiddle, middleUpper⟩ := exists_between before
    have middleMem : middle ∈ larger.times := by
      apply contains.2
      rw [carrier]
      exact ⟨lowerMiddle, middleUpper.le⟩
    apply upperJump
    change ContinuousAt (trajectoryVelocity gamma piece.particle) upper
    rw [contains.1]
    apply (continuousAt_const : ContinuousAt
      (fun _ : ℝ≥0 ↦ velocity) upper).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds middleUpper later] with nearby hnearby
    exact hvelocity (larger.ordConnected.out middleMem hquery
      ⟨hnearby.1.le, hnearby.2.le⟩)

end

end Boltzmann.Molecule.TrajectoryLinearPiece
