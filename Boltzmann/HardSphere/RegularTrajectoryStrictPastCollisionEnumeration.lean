module

public import Boltzmann.HardSphere.RegularTrajectory
public import Boltzmann.HardSphere.FreeFlight
public import Mathlib.Data.Finset.Sort

/-!
# The exact strictly-past collision enumeration on a regular horizon

Locked source: arXiv:2408.07818v3, Definition 3.7 and Appendix A,
printed pages 27 and 186--188. This file sorts the ACTUAL collision times
supplied by `RegularTrajectoryOn`, not a proposed collision history.

The query-time collision is excluded because the physical trajectory value
there is incoming. A collision at zero is retained whenever the query is
positive. No collision-free interval is asserted for coincident endpoints.
The initial, adjacent, terminal and empty-enumeration intervals follow from
the literal range of the same sorted embedding. No free-flight, associated
reduction, governing rule, separation or quantitative collision-bound claim
is added here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open Set
open scoped NNReal

noncomputable section

namespace Boltzmann.HardSphere.RegularTrajectoryOn

variable {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
  {query : ℝ≥0} (regular : RegularTrajectoryOn epsilon gamma query)

/-- The strict-past part of the existing actual closed-horizon collision
finset. In particular, a collision exactly at `query` is not processed. -/
def strictPastCollisionTimeFinset : Finset ℝ≥0 :=
  regular.collisionTimeFinset.filter (fun time => time < query)

/-- The exact number of actual collisions strictly before the query. -/
def strictPastCollisionCount : ℕ :=
  regular.strictPastCollisionTimeFinset.card

/-- The increasing enumeration of all and only actual strict-past collision
times, on its exact finite carrier. -/
def strictPastCollisionTime : Fin regular.strictPastCollisionCount ↪o ℝ≥0 :=
  regular.strictPastCollisionTimeFinset.orderEmbOfFin rfl

@[simp]
theorem mem_strictPastCollisionTimeFinset {time : ℝ≥0} :
    time ∈ regular.strictPastCollisionTimeFinset ↔
      CollisionAt epsilon gamma time ∧ time < query := by
  rw [strictPastCollisionTimeFinset, Finset.mem_filter,
    regular.mem_collisionTimeFinset]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le⟩, h.2⟩⟩

/-- The finite count is the cardinality of the literal strict subset of
`collisionTimesUpTo`, not a bound or a replacement collision carrier. -/
theorem strictPastCollisionCount_eq_ncard :
    regular.strictPastCollisionCount =
      (collisionTimesUpTo epsilon gamma query ∩ Iio query).ncard := by
  have exactSet : (regular.strictPastCollisionTimeFinset : Set ℝ≥0) =
      collisionTimesUpTo epsilon gamma query ∩ Iio query := by
    ext time
    rw [Finset.mem_coe, regular.mem_strictPastCollisionTimeFinset]
    change (CollisionAt epsilon gamma time ∧ time < query) ↔
      (CollisionAt epsilon gamma time ∧ time ≤ query) ∧ time < query
    exact ⟨fun h => ⟨⟨h.1, h.2.le⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  exact (Set.ncard_coe_finset regular.strictPastCollisionTimeFinset).symm.trans
    (congrArg Set.ncard exactSet)

/-- Every enumerated time is an actual collision strictly before the query. -/
theorem strictPastCollisionTime_spec (index : Fin regular.strictPastCollisionCount) :
    CollisionAt epsilon gamma (regular.strictPastCollisionTime index) ∧
      regular.strictPastCollisionTime index < query := by
  apply regular.mem_strictPastCollisionTimeFinset.mp
  exact regular.strictPastCollisionTimeFinset.orderEmbOfFin_mem rfl index

/-- Completeness of the same sorted embedding; in particular this excludes
neither an actual zero-time collision nor any other strict-past event. -/
theorem exists_strictPastCollisionTime_iff {time : ℝ≥0} :
    (∃ index, regular.strictPastCollisionTime index = time) ↔
      CollisionAt epsilon gamma time ∧ time < query := by
  have exactRange : Set.range regular.strictPastCollisionTime =
      (regular.strictPastCollisionTimeFinset : Set ℝ≥0) :=
    regular.strictPastCollisionTimeFinset.range_orderEmbOfFin rfl
  change time ∈ Set.range regular.strictPastCollisionTime ↔ _
  rw [exactRange]
  exact regular.mem_strictPastCollisionTimeFinset

/-- Strict ordering is literal ordering of the actual event times. -/
theorem strictMono_strictPastCollisionTime :
    StrictMono regular.strictPastCollisionTime :=
  regular.strictPastCollisionTime.strictMono

/-- Consecutive actual collision times enclose no further collision. -/
theorem collisionFreeInterval_strictPast_adjacent
    (first second : Fin regular.strictPastCollisionCount)
    (adjacent : first.val + 1 = second.val) :
    CollisionFreeInterval epsilon gamma
      (regular.strictPastCollisionTime first) (regular.strictPastCollisionTime second) := by
  have indexLess : first < second := by
    change first.val < second.val
    omega
  refine ⟨regular.strictMono_strictPastCollisionTime indexLess, Set.disjoint_left.mpr ?_⟩
  intro time timeIn collision
  have beforeQuery : time < query :=
    timeIn.2.trans (regular.strictPastCollisionTime_spec second).2
  obtain ⟨index, rfl⟩ := regular.exists_strictPastCollisionTime_iff.mpr
    ⟨collision, beforeQuery⟩
  have afterFirst := regular.strictMono_strictPastCollisionTime.lt_iff_lt.mp timeIn.1
  have beforeSecond := regular.strictMono_strictPastCollisionTime.lt_iff_lt.mp timeIn.2
  change first.val < index.val at afterFirst
  change index.val < second.val at beforeSecond
  omega

/-- The initial interval is collision-free when the actual first event has
positive time. The zero-time case is deliberately not discarded. -/
theorem collisionFreeInterval_strictPast_initial
    (first : Fin regular.strictPastCollisionCount) (isFirst : first.val = 0)
    (positive : 0 < regular.strictPastCollisionTime first) :
    CollisionFreeInterval epsilon gamma 0 (regular.strictPastCollisionTime first) := by
  refine ⟨positive, Set.disjoint_left.mpr ?_⟩
  intro time timeIn collision
  have beforeQuery : time < query :=
    timeIn.2.trans (regular.strictPastCollisionTime_spec first).2
  obtain ⟨index, rfl⟩ := regular.exists_strictPastCollisionTime_iff.mpr
    ⟨collision, beforeQuery⟩
  have beforeFirst := regular.strictMono_strictPastCollisionTime.lt_iff_lt.mp timeIn.2
  change index.val < first.val at beforeFirst
  omega

/-- The last processed event is strictly before the query. There are no
collisions in between, even when the query itself is a collision time. -/
theorem collisionFreeInterval_strictPast_terminal
    (last : Fin regular.strictPastCollisionCount)
    (isLast : last.val + 1 = regular.strictPastCollisionCount) :
    CollisionFreeInterval epsilon gamma (regular.strictPastCollisionTime last) query := by
  refine ⟨(regular.strictPastCollisionTime_spec last).2, Set.disjoint_left.mpr ?_⟩
  intro time timeIn collision
  obtain ⟨index, rfl⟩ := regular.exists_strictPastCollisionTime_iff.mpr
    ⟨collision, timeIn.2⟩
  have afterLast := regular.strictMono_strictPastCollisionTime.lt_iff_lt.mp timeIn.1
  change last.val < index.val at afterLast
  have indexBound := index.isLt
  omega

/-- With no strict-past events, the whole nonempty initial-to-query open
interval is collision-free. The possible query-time collision is allowed. -/
theorem collisionFreeInterval_strictPast_empty
    (empty : regular.strictPastCollisionCount = 0) (positive : 0 < query) :
    CollisionFreeInterval epsilon gamma 0 query := by
  refine ⟨positive, Set.disjoint_left.mpr ?_⟩
  intro time timeIn collision
  obtain ⟨index, _⟩ := regular.exists_strictPastCollisionTime_iff.mpr
    ⟨collision, timeIn.2⟩
  have indexBound := index.isLt
  omega

end Boltzmann.HardSphere.RegularTrajectoryOn

end
