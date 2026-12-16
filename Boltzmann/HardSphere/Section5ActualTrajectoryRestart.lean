module

public import Boltzmann.HardSphere.BareExtendedCertificateRestart
public import Boltzmann.HardSphere.RegularTrajectory
public import Boltzmann.HardSphere.PrescribedCollisionEventGraph
public import Boltzmann.Molecule.TopologicalReduction

/-!
# Actual collision events and regularity under a literal time restart

Source: Definition 3.7 and the supported layer composition (5.92)--(5.94),
arXiv:2408.07818v3, printed pp.27, 58--59. All statements use the existing
literal path `rawTrajectoryTimeShift gamma start`, evaluated at
`gamma (time + start)`, with unchanged physical particle labels. A genuine
shifted velocity jump reflects to an original jump even at the new zero.
Original admissibility converts that jump into an actual original collision.
At a noncollision restart time, the forward collision translation also
holds for every nonnegative local time. Finite collision sets and actual
collision-occurrence carriers consequently transport to the local window.

The noncollision restart endpoint is explicit; no null exceptional set is
silently discarded. No Alexander theorem is applied to arbitrary paths,
and no prescribed selector, molecule reduction or operator composition is
asserted. This is a deterministic statement about a given genuine path.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualTrajectoryRestart
open Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}

/-- Any velocity discontinuity of the literal restarted path was already
a discontinuity of the same original particle at the shifted time. The
implication includes local zero, without a positive-time premise. -/
theorem velocityDiscontinuousAt_source (particle : Fin N) (start time : ℝ≥0)
    (jump : VelocityDiscontinuousAt (rawTrajectoryTimeShift gamma start) particle time) :
    VelocityDiscontinuousAt gamma particle (time + start) := by
  intro continuous
  change ContinuousAt (trajectoryVelocity gamma particle) (time + start) at continuous
  change ¬ ContinuousAt (fun u => trajectoryVelocity gamma particle (u + start)) time at jump
  exact jump (continuous.comp (f := fun u : ℝ≥0 => u + start)
    (continuous_id.add continuous_const).continuousAt)

/-- Actual collision times of the restarted admissible path correspond
exactly to original collision times, including the noncollision zero. -/
theorem collisionAt_timeShift_iff (admissible : AdmissibleTrajectory epsilon gamma)
    (start : ℝ≥0) (noCollision : ¬ CollisionAt epsilon gamma start) (time : ℝ≥0) :
    CollisionAt epsilon (rawTrajectoryTimeShift gamma start) time ↔
      CollisionAt epsilon gamma (time + start) := by
  constructor
  · rintro ⟨first, second, normal, collision⟩
    exact admissible.collisionLaw ⟨first,
      velocityDiscontinuousAt_source first start time collision.discontinuities.first⟩
  · rintro ⟨first, second, normal, collision⟩
    have positive : 0 < time := by
      apply pos_iff_ne_zero.mpr
      intro atZero
      apply noCollision
      exact ⟨first, second, normal, by simpa only [atZero, zero_add] using collision⟩
    exact ⟨first, second, normal, collision.timeShift_of_pos start time positive⟩

/-- The exact finite-horizon collision set is the translated original
collision set, intersected with the unchanged local closed horizon. -/
theorem collisionTimesUpTo_timeShift_eq
    (admissible : AdmissibleTrajectory epsilon gamma)
    (start : ℝ≥0) (noCollision : ¬ CollisionAt epsilon gamma start) (duration : ℝ≥0) :
    collisionTimesUpTo epsilon (rawTrajectoryTimeShift gamma start) duration =
      ((fun time : ℝ≥0 => time + start) ⁻¹' collisionTimes epsilon gamma) ∩ Set.Iic duration := by
  ext time
  exact and_congr (collisionAt_timeShift_iff admissible start noCollision time) Iff.rfl

/-- Genuine finite collision regularity on the original enclosing horizon
implies regularity of the literal local trajectory. No uniform collision
bound and no almost-everywhere-to-pointwise promotion is used. -/
theorem regularTrajectoryOn_timeShift
    {horizon : ℝ≥0} (regular : RegularTrajectoryOn epsilon gamma horizon)
    (start duration : ℝ≥0) (bounded : duration + start ≤ horizon)
    (noCollision : ¬ CollisionAt epsilon gamma start) :
    RegularTrajectoryOn epsilon (rawTrajectoryTimeShift gamma start) duration := by
  refine ⟨regular.admissible.timeShift_of_not_collisionAt start noCollision, ?_⟩
  apply Set.Finite.of_injOn (f := fun time : ℝ≥0 => time + start)
    (t := collisionTimesUpTo epsilon gamma horizon)
  · intro time belongs
    exact ⟨(collisionAt_timeShift_iff regular.admissible start noCollision time).mp belongs.1,
      ((add_le_add_iff_right start).mpr belongs.2).trans bounded⟩
  · intro first _ second _ same
    exact add_right_cancel same
  · exact regular.collisionTimesFinite

/-- Actual collision occurrences, not merely their cardinalities, are in
bijection with the original occurrences strictly after the restart and at
or before the local terminal time. The inverse subtracts the same start. -/
def collisionOccurrenceEquiv
    (admissible : AdmissibleTrajectory epsilon gamma)
    (start duration : ℝ≥0) (noCollision : ¬ CollisionAt epsilon gamma start) :
    CollisionOccurrenceOn epsilon (rawTrajectoryTimeShift gamma start) duration ≃
      {event : CollisionOccurrenceOn epsilon gamma (duration + start) // start < event.time} where
  toFun event := by
    have collision : CollisionAt epsilon gamma (event.time + start) :=
      (collisionAt_timeShift_iff admissible start noCollision event.time).mp event.collisionAt
    have positive : 0 < event.time := by
      apply pos_iff_ne_zero.mpr
      intro atZero
      apply noCollision
      simpa only [atZero, zero_add] using collision
    exact ⟨⟨event.time + start,
      ⟨⟨zero_le, (add_le_add_iff_right start).mpr event.time_mem_window.2⟩, collision⟩⟩,
      lt_add_of_pos_left start positive⟩
  invFun event := by
    have cancel : event.1.time - start + start = event.1.time :=
      tsub_add_cancel_of_le event.2.le
    refine ⟨event.1.time - start, ⟨⟨zero_le, ?_⟩, ?_⟩⟩
    · apply (add_le_add_iff_right start).mp
      rw [cancel]
      exact event.1.time_mem_window.2
    · apply (collisionAt_timeShift_iff admissible start noCollision _).mpr
      rw [cancel]
      exact event.1.collisionAt
  left_inv event := by
    apply Subtype.ext
    exact add_tsub_cancel_right event.time start
  right_inv event := by
    apply Subtype.ext
    apply Subtype.ext
    exact tsub_add_cancel_of_le event.2.le

/-- The actual occurrence equivalence uses precisely the original shifted
clock, rather than an arbitrary bijection between finite event carriers. -/
theorem collisionOccurrenceEquiv_time
    (admissible : AdmissibleTrajectory epsilon gamma)
    (start duration : ℝ≥0) (noCollision : ¬ CollisionAt epsilon gamma start)
    (event : CollisionOccurrenceOn epsilon (rawTrajectoryTimeShift gamma start) duration) :
    ((collisionOccurrenceEquiv admissible start duration noCollision) event).1.time =
      event.time + start := rfl

/-- The occurrence equivalence preserves the SAME unordered pair of
original physical particle labels. A true original collision witness,
translated at its positive relative time, proves the endpoint identity. -/
theorem collisionOccurrenceEquiv_particlePair
    (admissible : AdmissibleTrajectory epsilon gamma)
    (start duration : ℝ≥0) (noCollision : ¬ CollisionAt epsilon gamma start)
    (event : CollisionOccurrenceOn epsilon (rawTrajectoryTimeShift gamma start) duration) :
    ((collisionOccurrenceEquiv admissible start duration noCollision) event).1.particlePair =
      event.particlePair := by
  let original := ((collisionOccurrenceEquiv admissible start duration noCollision) event).1
  have positive : 0 < event.time := by
    have later : 0 + start < event.time + start := by
      simpa only [zero_add, collisionOccurrenceEquiv_time] using
        ((collisionOccurrenceEquiv admissible start duration noCollision) event).2
    exact (add_lt_add_iff_right start).mp later
  obtain ⟨first, second, normal, collision⟩ := original.collisionAt
  have atShift : CollisionAtPair epsilon gamma (event.time + start) first second normal :=
    collision
  have localCollision := atShift.timeShift_of_pos start event.time positive
  exact (original.particlePair_eq_of_collisionAtPair collision).trans
    (event.particlePair_eq_of_collisionAtPair localCollision).symm

end
end Boltzmann.HardSphere.Section5ActualTrajectoryRestart
