module

public import Boltzmann.HardSphere.ExtendedCollisionJointEncoding
public import Boltzmann.HardSphere.ExtendedCollisionEventAEMeasurable
public import Boltzmann.HardSphere.ExtendedCollisionCountMeasurable
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Exact truncation of actual E collision histories

Locked source: arXiv:2408.07818v3, Definitions 3.7 and 4.1 and
Proposition 4.5(1), printed pages 27 and 35, with Appendix A on pages
186--188. The sorted actual history at an earlier observation time is
precisely an initial segment of the same trajectory's later history.
Both the event time and the original unordered physical particle pair
agree at every retained rank. No collision-word selection is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open scoped NNReal

noncomputable section

namespace Boltzmann.HardSphere.RegularTrajectoryOn

open Classical Set

private theorem sorted_rank_eq_lower_card {α : Type*} [LinearOrder α]
    (events : Finset α) (index : Fin events.card) :
    (events.filter (fun time => time < events.orderEmbOfFin rfl index)).card = index.val := by
  have image : (Finset.Iio index).image (events.orderEmbOfFin rfl) =
      events.filter (fun time => time < events.orderEmbOfFin rfl index) := by
    ext time
    constructor
    · intro member
      obtain ⟨other, before, rfl⟩ := Finset.mem_image.mp member
      exact Finset.mem_filter.mpr ⟨events.orderEmbOfFin_mem rfl other,
        (events.orderEmbOfFin rfl).strictMono (Finset.mem_Iio.mp before)⟩
    · intro member
      obtain ⟨belongs, before⟩ := Finset.mem_filter.mp member
      have inRange : time ∈ Set.range (events.orderEmbOfFin rfl) := by
        rw [events.range_orderEmbOfFin rfl]
        exact belongs
      obtain ⟨other, rfl⟩ := inRange
      exact Finset.mem_image.mpr ⟨other,
        Finset.mem_Iio.mpr ((events.orderEmbOfFin rfl).strictMono.lt_iff_lt.mp before), rfl⟩
  rw [← image, Finset.card_image_of_injective _ (events.orderEmbOfFin rfl).injective]
  exact Fin.card_Iio index

variable {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
  {query horizon : ℝ≥0}

/-- Enlarging the horizon can only enlarge the actual strict-past count. -/
theorem strictPastCollisionCount_mono_horizon
    (earlier : RegularTrajectoryOn epsilon gamma query)
    (later : RegularTrajectoryOn epsilon gamma horizon) (ordered : query ≤ horizon) :
    earlier.strictPastCollisionCount ≤ later.strictPastCollisionCount := by
  apply Finset.card_le_card
  intro time member
  apply later.mem_strictPastCollisionTimeFinset.mpr
  obtain ⟨collision, before⟩ := earlier.mem_strictPastCollisionTimeFinset.mp member
  exact ⟨collision, before.trans_le ordered⟩

/-- Each earlier actual sorted time occurs at exactly the same rank in a
later horizon. Endpoint collisions stay excluded from the earlier history. -/
theorem strictPastCollisionTime_eq_of_le_horizon
    (earlier : RegularTrajectoryOn epsilon gamma query)
    (later : RegularTrajectoryOn epsilon gamma horizon) (ordered : query ≤ horizon)
    (index : Fin earlier.strictPastCollisionCount) :
    earlier.strictPastCollisionTime index = later.strictPastCollisionTime
      ⟨index.val, lt_of_lt_of_le index.isLt
        (earlier.strictPastCollisionCount_mono_horizon later ordered)⟩ := by
  obtain ⟨other, sameTime⟩ := later.exists_strictPastCollisionTime_iff.mpr
    ⟨(earlier.strictPastCollisionTime_spec index).1,
      (earlier.strictPastCollisionTime_spec index).2.trans_le ordered⟩
  have lowerSets :
      earlier.strictPastCollisionTimeFinset.filter
        (fun time => time < earlier.strictPastCollisionTime index) =
      later.strictPastCollisionTimeFinset.filter
        (fun time => time < later.strictPastCollisionTime other) := by
    ext time
    simp only [Finset.mem_filter, earlier.mem_strictPastCollisionTimeFinset,
      later.mem_strictPastCollisionTimeFinset, sameTime]
    constructor
    · exact fun member => ⟨⟨member.1.1, member.1.2.trans_le ordered⟩, member.2⟩
    · exact fun member => ⟨⟨member.1.1,
        member.2.trans (earlier.strictPastCollisionTime_spec index).2⟩, member.2⟩
  have sameRank : index.val = other.val := by
    rw [← sorted_rank_eq_lower_card earlier.strictPastCollisionTimeFinset index,
      ← sorted_rank_eq_lower_card later.strictPastCollisionTimeFinset other]
    exact congrArg Finset.card lowerSets
  rw [← sameTime]
  congr 1
  exact Fin.ext sameRank.symm

/-- The physical unordered pair is preserved together with the actual time
at every retained rank; this is stronger than equality of history lengths. -/
theorem strictPastCollisionEvent_eq_of_le_horizon
    (earlier : RegularTrajectoryOn epsilon gamma query)
    (later : RegularTrajectoryOn epsilon gamma horizon) (ordered : query ≤ horizon)
    (index : Fin earlier.strictPastCollisionCount) :
    earlier.strictPastCollisionEvent index = later.strictPastCollisionEvent
      ⟨index.val, lt_of_lt_of_le index.isLt
        (earlier.strictPastCollisionCount_mono_horizon later ordered)⟩ := by
  have sameTime := earlier.strictPastCollisionTime_eq_of_le_horizon later ordered index
  apply Prod.ext
  · exact congrArg (fun time : ℝ≥0 => (time : ℝ)) sameTime
  · apply later.strictPastCollisionPair_eq_of_collision _
    rw [← sameTime]
    exact earlier.strictPastCollisionPair_spec index

/-- A later rank is retained by the earlier query exactly when its actual
collision time is strictly earlier than that query. -/
theorem strictPastCollisionTime_lt_query_iff
    (earlier : RegularTrajectoryOn epsilon gamma query)
    (later : RegularTrajectoryOn epsilon gamma horizon) (ordered : query ≤ horizon)
    (index : Fin later.strictPastCollisionCount) :
    later.strictPastCollisionTime index < query ↔
      index.val < earlier.strictPastCollisionCount := by
  constructor
  · intro before
    obtain ⟨other, sameTime⟩ := earlier.exists_strictPastCollisionTime_iff.mpr
      ⟨(later.strictPastCollisionTime_spec index).1, before⟩
    have extendedTime := earlier.strictPastCollisionTime_eq_of_le_horizon later ordered other
    have sameRank := later.strictPastCollisionTime.injective (sameTime.symm.trans extendedTime)
    have valueEqual := congrArg Fin.val sameRank
    exact valueEqual.symm ▸ other.isLt
  · intro inRange
    have sameTime := earlier.strictPastCollisionTime_eq_of_le_horizon later ordered
      ⟨index.val, inRange⟩
    have before := (earlier.strictPastCollisionTime_spec ⟨index.val, inRange⟩).2
    rw [sameTime] at before
    exact before

end Boltzmann.HardSphere.RegularTrajectoryOn

namespace Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput

open Classical Set

variable {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
  {reading : Definition43ClusterSizeReading}
  {context : Definition43TruncationContext d N epsilon tau Lambda Gamma}

private theorem strictPastCount_eq_regular
    (input : Proposition45AlexanderAERegularityInput reading context)
    (query : ℝ≥0) (initial : Configuration d N) (outside : initial ∉ input.exceptional)
    (regular : RegularTrajectoryOn epsilon
      (input.extendedCertificate initial outside).trajectory query) :
    input.extendedStrictPastCollisionCount query initial = regular.strictPastCollisionCount := by
  have actualTrajectory : (fun time => input.extendedAERealization.flowMap time initial) =
      (input.extendedCertificate initial outside).trajectory := by
    funext time
    exact input.extendedAERealization.flowMapWithFallback_apply_of_not_mem
      (fun _ state => state) time initial outside
  rw [extendedStrictPastCollisionCount, actualTrajectory,
    regular.strictPastCollisionCount_eq_ncard]

/-- On each good initial state, the absent ranks are exactly those beyond
the actual strict-past count. This identifies the count from the genuine
infinite sequence padded by none. -/
theorem extendedActualCollisionEvent_eq_none_iff
    (input : Proposition45AlexanderAERegularityInput reading context)
    (query : ℝ≥0) (rank : ℕ) (initial : Configuration d N)
    (outside : initial ∉ input.exceptional) :
    input.extendedActualCollisionEvent query rank initial = none ↔
      input.extendedStrictPastCollisionCount query initial ≤ rank := by
  let certificate := input.extendedCertificate initial outside
  let regular : RegularTrajectoryOn epsilon certificate.trajectory query :=
    ⟨certificate.admissible,
      input.extended_finiteCollisions_off_exceptional initial outside query⟩
  rw [input.extendedActualCollisionEvent_of_not_mem query rank initial outside regular,
    strictPastCount_eq_regular input query initial outside regular]
  split_ifs with inRange
  · simp only [false_iff]
    exact Nat.not_le.mpr inRange
  · simp only [true_iff]
    exact Nat.le_of_not_lt inRange

/-- The earlier actual history is exactly the strict-time truncation of a
later history, rank by rank, preserving both times and physical pairs.
The equality holds on exceptional initial states too, since both readers
return none there. It includes the zero observation time. -/
theorem extendedActualCollisionEvent_truncate
    (input : Proposition45AlexanderAERegularityInput reading context)
    {query horizon : ℝ≥0} (ordered : query ≤ horizon)
    (rank : ℕ) (initial : Configuration d N) :
    input.extendedActualCollisionEvent query rank initial =
      collisionEventBefore query (input.extendedActualCollisionEvent horizon rank initial) := by
  by_cases outside : initial ∉ input.exceptional
  · let certificate := input.extendedCertificate initial outside
    let earlier : RegularTrajectoryOn epsilon certificate.trajectory query :=
      ⟨certificate.admissible,
        input.extended_finiteCollisions_off_exceptional initial outside query⟩
    let later : RegularTrajectoryOn epsilon certificate.trajectory horizon :=
      ⟨certificate.admissible,
        input.extended_finiteCollisions_off_exceptional initial outside horizon⟩
    rw [input.extendedActualCollisionEvent_of_not_mem query rank initial outside earlier,
      input.extendedActualCollisionEvent_of_not_mem horizon rank initial outside later]
    by_cases laterInRange : rank < later.strictPastCollisionCount
    · rw [dite_eq_left laterInRange]
      by_cases earlierInRange : rank < earlier.strictPastCollisionCount
      · rw [dite_eq_left earlierInRange]
        have sameEvent := earlier.strictPastCollisionEvent_eq_of_le_horizon later ordered
          ⟨rank, earlierInRange⟩
        rw [← sameEvent, collisionEventBefore_some]
        exact (ite_eq_left (show (earlier.strictPastCollisionEvent ⟨rank, earlierInRange⟩).1 <
          (query : ℝ) from (earlier.strictPastCollisionTime_spec ⟨rank, earlierInRange⟩).2)).symm
      · rw [dite_eq_right earlierInRange, collisionEventBefore_some]
        apply (ite_eq_right _).symm
        exact fun before => earlierInRange
          ((earlier.strictPastCollisionTime_lt_query_iff later ordered
            ⟨rank, laterInRange⟩).mp before)
    · have earlierOut : ¬ rank < earlier.strictPastCollisionCount :=
        fun inRange => laterInRange (lt_of_lt_of_le inRange
          (earlier.strictPastCollisionCount_mono_horizon later ordered))
      rw [dite_eq_right earlierOut, dite_eq_right laterInRange, collisionEventBefore_none]
  · rw [input.extendedActualCollisionEvent_of_mem query rank initial (not_not.mp outside),
      input.extendedActualCollisionEvent_of_mem horizon rank initial (not_not.mp outside),
      collisionEventBefore_none]

end Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput

end
