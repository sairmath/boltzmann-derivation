module

public import Boltzmann.Molecule.Cutting.Section15BadPrefixActual

/-!
# A genuine noncollision endpoint immediately after an original event

Source: Definition 4.6 and the first-bad-prefix selection in Section 15.
For an actual sorted collision index, take the midpoint between its time
and the next actual collision time, or the original query if it was the
last event. The full ambient collision enumeration proves that this open
gap has no collision; no collision of another particle is skipped.

The same original trajectory restricted to this genuine noncollision
endpoint has exactly i+1 strict-past events and the literal ordered word
take(i+1). Original times, physical labels and repeated pairs are retained.
There is no AE argument and no replacement or free-continuation trajectory.
The new query is generally nongrid: no molecule reduction at the original
fixed layer width, or repair of the positive/zero first-band interface,
is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.RegularTrajectoryOn
noncomputable section
open Classical Boltzmann.Molecule
open scoped NNReal

variable {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {query : ℝ≥0}
  (regular : RegularTrajectoryOn epsilon gamma query)
  (index : Fin regular.strictPastCollisionCount)

/-- The right endpoint is the next ORIGINAL ambient event, or the original
query after the final strict-past event. -/
def section15AfterEventUpper : ℝ≥0 :=
  if next : index.val + 1 < regular.strictPastCollisionCount then
    regular.strictPastCollisionTime ⟨index.val + 1, next⟩ else query

/-- The original complete enumeration proves the gap collision-free. -/
theorem section15AfterEventUpper_spec :
    CollisionFreeInterval epsilon gamma (regular.strictPastCollisionTime index)
      (regular.section15AfterEventUpper index) ∧
      regular.section15AfterEventUpper index ≤ query := by
  unfold section15AfterEventUpper
  split_ifs with next
  · exact ⟨regular.collisionFreeInterval_strictPast_adjacent index ⟨index.val + 1, next⟩ rfl,
      (regular.strictPastCollisionTime_spec ⟨index.val + 1, next⟩).2.le⟩
  · have last : index.val + 1 = regular.strictPastCollisionCount := by
      have bound := index.isLt
      omega
    exact ⟨regular.collisionFreeInterval_strictPast_terminal index last, le_rfl⟩

/-- A concrete midpoint in that ORIGINAL collision-free gap. -/
def section15AfterEventQuery : ℝ≥0 :=
  (regular.strictPastCollisionTime index + regular.section15AfterEventUpper index) / 2

/-- The chosen endpoint is strictly after this event and strictly before
the next ambient event (or the original query). -/
theorem section15AfterEventQuery_bounds :
    regular.strictPastCollisionTime index < regular.section15AfterEventQuery index ∧
      regular.section15AfterEventQuery index < regular.section15AfterEventUpper index := by
  have ordered := (regular.section15AfterEventUpper_spec index).1.1
  unfold section15AfterEventQuery
  constructor
  · apply (lt_div_iff₀ (by norm_num : (0 : ℝ≥0) < 2)).mpr
    nlinarith
  · apply (div_lt_iff₀ (by norm_num : (0 : ℝ≥0) < 2)).mpr
    nlinarith

/-- In particular the new query lies strictly inside the original horizon. -/
theorem section15AfterEventQuery_lt_query :
    regular.section15AfterEventQuery index < query :=
  (regular.section15AfterEventQuery_bounds index).2.trans_le
    (regular.section15AfterEventUpper_spec index).2

/-- Pointwise absence of collision at the constructed actual endpoint. -/
theorem section15AfterEventQuery_noCollision :
    ¬ CollisionAt epsilon gamma (regular.section15AfterEventQuery index) := by
  intro collision
  exact Set.disjoint_left.mp (regular.section15AfterEventUpper_spec index).1.2
    (regular.section15AfterEventQuery_bounds index) collision

/-- Restrict the SAME original trajectory, without extending or replacing
its physical path or any particle label. -/
theorem section15AfterEventRegular :
    RegularTrajectoryOn epsilon gamma (regular.section15AfterEventQuery index) :=
  regular.mono (regular.section15AfterEventQuery_lt_query index).le

/-- The original strict event set after the chosen event is precisely its
old strict-past set plus that actual event, retaining the original time. -/
theorem section15AfterEventQuery_timeFinset :
    (regular.section15AfterEventRegular index).strictPastCollisionTimeFinset =
      insert (regular.strictPastCollisionTime index)
        (regular.strictPastCollisionTimeFinset.filter
          (fun time => time < regular.strictPastCollisionTime index)) := by
  rw [(regular.section15AfterEventRegular index).strictPastCollisionTimeFinset_eq_filter_of_le
    regular (regular.section15AfterEventQuery_lt_query index).le]
  ext time
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨member, before⟩
    by_cases strictlyEarlier : time < regular.strictPastCollisionTime index
    · exact Or.inr ⟨member, strictlyEarlier⟩
    · left
      apply le_antisymm _ (le_of_not_gt strictlyEarlier)
      by_contra notBefore
      have after : regular.strictPastCollisionTime index < time := lt_of_not_ge notBefore
      have beforeUpper := before.trans (regular.section15AfterEventQuery_bounds index).2
      exact Set.disjoint_left.mp (regular.section15AfterEventUpper_spec index).1.2
        ⟨after, beforeUpper⟩ (regular.mem_strictPastCollisionTimeFinset.mp member).1
  · rintro (rfl | ⟨member, before⟩)
    · exact ⟨regular.mem_strictPastCollisionTimeFinset.mpr
        (regular.strictPastCollisionTime_spec index),
        (regular.section15AfterEventQuery_bounds index).1⟩
    · exact ⟨member, before.trans (regular.section15AfterEventQuery_bounds index).1⟩

/-- The exact count includes the selected event, and no later event. -/
theorem section15AfterEventQuery_count :
    (regular.section15AfterEventRegular index).strictPastCollisionCount = index.val + 1 := by
  change (regular.section15AfterEventRegular index).strictPastCollisionTimeFinset.card = _
  rw [regular.section15AfterEventQuery_timeFinset index, Finset.card_insert_of_notMem (by simp)]
  exact congrArg (fun count => count + 1)
    (finiteTouchRank_orderEmbOfFin regular.strictPastCollisionTimeFinset index)

/-- The full genuine prefix including this event has exactly the same
ordered physical-pair entries at the same original list positions. -/
theorem section15AfterEventQuery_word :
    (regular.section15AfterEventRegular index).strictPastCollisionOrderedPairs =
      regular.strictPastCollisionOrderedPairs.take (index.val + 1) := by
  have exactWord := (regular.section15AfterEventRegular index).strictPastCollisionOrderedPairs_eq_take_of_le
    regular (regular.section15AfterEventQuery_lt_query index).le
  rw [regular.section15AfterEventQuery_count index] at exactWord
  exact exactWord

end
end Boltzmann.HardSphere.RegularTrajectoryOn
