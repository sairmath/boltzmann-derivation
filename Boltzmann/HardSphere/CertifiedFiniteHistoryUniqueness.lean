module

public import Boltzmann.HardSphere.CertifiedHistoryCollisionFreePropagation
public import Boltzmann.HardSphere.RegularTrajectory
public import Mathlib.Data.Finset.Sort

/-!
# Same-rule uniqueness on finite actual collision histories

Locked source: arXiv:2408.07818v3, Definitions 3.7 and 3.15,
Remark 3.16 and Appendix A, printed pages 27, 29--30 and 186--188.
Two ACTUAL certificates of the SAME governing property with equal initial
configurations agree on a closed horizon when each actual collision set
on that horizon is finite.

The proof sorts the union of the two literal closed collision-time finsets,
with zero and the query inserted. There is no assumed matching of event
times, particles, collision counts, or words. Between consecutive sorted
points neither trajectory has an actual collision. Same-rule certified
prefix propagation then extends equality across each such interval.
The right germ at its lower boundary and incoming value at its upper
boundary are handled by that propagation theorem, not identified here.

Actual collisions at zero and at the terminal query are allowed. This is
uniqueness conditional on two supplied certificates and their genuine
finite histories, not existence, a uniform collision bound, selected-map
measurability, a branch-source characterization or an AE statement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate

open Set
open scoped NNReal

noncomputable section

/-- Equal initial data and finite ACTUAL closed collision sets force two
same-rule certificates to agree on the entire closed query prefix. -/
theorem prefixEquivalent_of_finiteCollisions
    {d N : ℕ} {epsilon : ℝ} {Pro : ModifiedGoverningProperty d N epsilon}
    {sourceInitial targetInitial : Configuration d N}
    (source : ModifiedDynamicsCertificate epsilon Pro sourceInitial)
    (target : ModifiedDynamicsCertificate epsilon Pro targetInitial)
    (initialEq : sourceInitial = targetInitial) (query : ℝ≥0)
    (sourceFinite : (collisionTimesUpTo epsilon source.trajectory query).Finite)
    (targetFinite : (collisionTimesUpTo epsilon target.trajectory query).Finite) :
    TrajectoryPrefixEquivalent query source.trajectory target.trajectory := by
  classical
  let sourceRegular : RegularTrajectoryOn epsilon source.trajectory query :=
    ⟨source.admissible, sourceFinite⟩
  let targetRegular : RegularTrajectoryOn epsilon target.trajectory query :=
    ⟨target.admissible, targetFinite⟩
  let times : Finset ℝ≥0 := insert 0 (insert query
    (sourceRegular.collisionTimeFinset ∪ targetRegular.collisionTimeFinset))
  have memTimes (time : ℝ≥0) : time ∈ times ↔
      time = 0 ∨ time = query ∨
        (Boltzmann.HardSphere.CollisionAt epsilon source.trajectory time ∧ time ≤ query) ∨
        (Boltzmann.HardSphere.CollisionAt epsilon target.trajectory time ∧ time ≤ query) := by
    simp only [times, Finset.mem_insert, Finset.mem_union,
      sourceRegular.mem_collisionTimeFinset, targetRegular.mem_collisionTimeFinset]
  have timeBound {time : ℝ≥0} (member : time ∈ times) : time ≤ query := by
    rcases (memTimes time).mp member with atZero | atQuery | fromSource | fromTarget
    · rw [atZero]
      exact zero_le
    · exact atQuery.le
    · exact fromSource.2
    · exact fromTarget.2
  let schedule : Fin times.card ↪o ℝ≥0 := times.orderEmbOfFin rfl
  have covered {time : ℝ≥0} (member : time ∈ times) :
      ∃ index : Fin times.card, schedule index = time := by
    have rangeEq : Set.range schedule = (times : Set ℝ≥0) :=
      times.range_orderEmbOfFin rfl
    have inRange : time ∈ Set.range schedule := by
      rw [rangeEq]
      exact member
    exact inRange
  have noTimeBetween (first second : Fin times.card)
      (adjacent : first.val + 1 = second.val) {time : ℝ≥0}
      (between : time ∈ Set.Ioo (schedule first) (schedule second)) : time ∉ times := by
    intro member
    obtain ⟨index, rfl⟩ := covered member
    have afterFirst := schedule.strictMono.lt_iff_lt.mp between.1
    have beforeSecond := schedule.strictMono.lt_iff_lt.mp between.2
    change first.val < index.val at afterFirst
    change index.val < second.val at beforeSecond
    omega
  have gaps (first second : Fin times.card) (adjacent : first.val + 1 = second.val) :
      CollisionFreeInterval epsilon source.trajectory (schedule first) (schedule second) ∧
        CollisionFreeInterval epsilon target.trajectory (schedule first) (schedule second) := by
    have increasing : schedule first < schedule second := by
      apply schedule.strictMono
      change first.val < second.val
      omega
    have secondBound : schedule second ≤ query :=
      timeBound (times.orderEmbOfFin_mem rfl second)
    constructor
    · refine ⟨increasing, Set.disjoint_left.mpr ?_⟩
      intro time between collision
      exact noTimeBetween first second adjacent between
        ((memTimes time).mpr (Or.inr (Or.inr (Or.inl
          ⟨collision, between.2.le.trans secondBound⟩))))
    · refine ⟨increasing, Set.disjoint_left.mpr ?_⟩
      intro time between collision
      exact noTimeBetween first second adjacent between
        ((memTimes time).mpr (Or.inr (Or.inr (Or.inr
          ⟨collision, between.2.le.trans secondBound⟩))))
  obtain ⟨zeroIndex, atZero⟩ := covered ((memTimes 0).mpr (Or.inl rfl))
  have firstTime (bound : 0 < times.card) : schedule ⟨0, bound⟩ = 0 := by
    have firstLe : (⟨0, bound⟩ : Fin times.card) ≤ zeroIndex := by
      change 0 ≤ zeroIndex.val
      omega
    refine le_antisymm ?_ zero_le
    calc
      schedule ⟨0, bound⟩ ≤ schedule zeroIndex := schedule.monotone firstLe
      _ = 0 := atZero
  have initialHistory : TrajectoryPrefixEquivalent 0 source.trajectory target.trajectory := by
    apply trajectoryPrefixEquivalent_iff.mpr
    intro time beforeZero
    have timeZero : time = 0 := le_antisymm beforeZero zero_le
    subst time
    exact source.initial.trans (initialEq.trans target.initial.symm)
  have atIndex : ∀ (index : ℕ) (bound : index < times.card),
      TrajectoryPrefixEquivalent (schedule ⟨index, bound⟩)
        source.trajectory target.trajectory := by
    intro index
    induction index with
    | zero =>
        intro bound
        rw [firstTime bound]
        exact initialHistory
    | succ index ih =>
        intro bound
        have previousBound : index < times.card := by omega
        obtain ⟨sourceGap, targetGap⟩ :=
          gaps ⟨index, previousBound⟩ ⟨index + 1, bound⟩ rfl
        exact source.prefixEquivalent_of_collisionFreeIntervals target
          (ih previousBound) sourceGap targetGap
  obtain ⟨queryIndex, atQuery⟩ := covered ((memTimes query).mpr (Or.inr (Or.inl rfl)))
  have reached : TrajectoryPrefixEquivalent (schedule queryIndex)
      source.trajectory target.trajectory := atIndex queryIndex.val queryIndex.isLt
  rwa [atQuery] at reached

end

end Boltzmann.HardSphere.ModifiedDynamicsCertificate
