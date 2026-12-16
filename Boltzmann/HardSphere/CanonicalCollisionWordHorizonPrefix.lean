module

public import Boltzmann.HardSphere.ClosedHistoryChronologicalWordAgreement
public import Boltzmann.Molecule.FiniteTouchRank

/-!
# Canonical actual collision words at nested horizons

Locked source: arXiv:2408.07818v3, Definition 3.7 and Appendix A,
printed pages 27 and 186--188. The same actual trajectory, regular on
two ordered horizons, has a literal initial segment of its chronological
collision enumeration at the earlier horizon. The earlier query is a
strict cutoff: a collision there may occur in the later word but is not
included in the earlier word. Zero-time collisions and repeated particle
pairs are retained exactly as in the existing enumeration.

The sorted-index comparison is derived from the actual finite time sets
and their literal earlier-event ranks. No count or event matching is an
assumption. The ordered-pair comparison uses the SAME trajectory and the
SAME proved event time: the canonical choices then have the same
`CollisionAt` proposition, and their proof arguments are irrelevant.
This is not an inference of ordered equality from an unordered pair.

There is no governing rule, associated reduction, oracle, measurability,
collision-count bound, or assertion about a terminal outgoing germ.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open scoped NNReal

noncomputable section

namespace Boltzmann.HardSphere.RegularTrajectoryOn

open Boltzmann.Molecule

private theorem ofFn_eq_take_of_castLE {α : Type*} {m n : ℕ}
    (bound : m ≤ n) (first : Fin m → α) (second : Fin n → α)
    (agree : ∀ index, first index = second (Fin.castLE bound index)) :
    List.ofFn first = (List.ofFn second).take m := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_take, Nat.min_eq_left bound]
  · intro index firstBound _secondBound
    have indexBound : index < m := by simpa only [List.length_ofFn] using firstBound
    simpa only [List.getElem_take, List.getElem_ofFn, Fin.castLE] using agree ⟨index, indexBound⟩

variable {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
  {earlierQuery laterQuery : ℝ≥0}
  (earlier : RegularTrajectoryOn epsilon gamma earlierQuery)
  (later : RegularTrajectoryOn epsilon gamma laterQuery)
  (ordered : earlierQuery ≤ laterQuery)

include ordered

/-- The earlier strict time set is exactly the later actual set filtered
by the earlier strict cutoff, including the zero-horizon case. -/
theorem strictPastCollisionTimeFinset_eq_filter_of_le :
    earlier.strictPastCollisionTimeFinset =
      later.strictPastCollisionTimeFinset.filter (fun time => time < earlierQuery) := by
  ext time
  rw [Finset.mem_filter, earlier.mem_strictPastCollisionTimeFinset,
    later.mem_strictPastCollisionTimeFinset]
  exact ⟨fun h => ⟨⟨h.1, lt_of_lt_of_le h.2 ordered⟩, h.2⟩,
    fun h => ⟨h.1.1, h.2⟩⟩

/-- Count monotonicity comes from the actual time-set inclusion, not an
independent bound or proposed matching of collisions. -/
theorem strictPastCollisionCount_le_of_le :
    earlier.strictPastCollisionCount ≤ later.strictPastCollisionCount := by
  change earlier.strictPastCollisionTimeFinset.card ≤
    later.strictPastCollisionTimeFinset.card
  rw [earlier.strictPastCollisionTimeFinset_eq_filter_of_le later ordered]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- The earlier event retains its exact chronological index in the later
enumeration. Only the upper bound on that SAME natural index changes. -/
theorem strictPastCollisionTime_castLE
    (index : Fin earlier.strictPastCollisionCount) :
    earlier.strictPastCollisionTime index =
      later.strictPastCollisionTime
        (Fin.castLE (earlier.strictPastCollisionCount_le_of_le later ordered) index) := by
  have eventSpec := earlier.strictPastCollisionTime_spec index
  have laterMember : earlier.strictPastCollisionTime index ∈
      later.strictPastCollisionTimeFinset :=
    later.mem_strictPastCollisionTimeFinset.mpr
      ⟨eventSpec.1, lt_of_lt_of_le eventSpec.2 ordered⟩
  have beforeSame :
      later.strictPastCollisionTimeFinset.filter
          (fun time => time < earlier.strictPastCollisionTime index) =
        earlier.strictPastCollisionTimeFinset.filter
          (fun time => time < earlier.strictPastCollisionTime index) := by
    ext time
    rw [Finset.mem_filter, Finset.mem_filter,
      later.mem_strictPastCollisionTimeFinset,
      earlier.mem_strictPastCollisionTimeFinset]
    exact ⟨fun h => ⟨⟨h.1.1, lt_trans h.2 eventSpec.2⟩, h.2⟩,
      fun h => ⟨⟨h.1.1, lt_of_lt_of_le h.1.2 ordered⟩, h.2⟩⟩
  have rank :
      (later.strictPastCollisionTimeFinset.filter
        (fun time => time < earlier.strictPastCollisionTime index)).card = index.val := by
    rw [beforeSame]
    exact finiteTouchRank_orderEmbOfFin earlier.strictPastCollisionTimeFinset index
  have sameIndex :
      (⟨(later.strictPastCollisionTimeFinset.filter
          (fun time => time < earlier.strictPastCollisionTime index)).card,
        finiteTouchRank_lt_card later.strictPastCollisionTimeFinset
          (earlier.strictPastCollisionTime index) laterMember⟩ :
        Fin later.strictPastCollisionCount) =
      Fin.castLE (earlier.strictPastCollisionCount_le_of_le later ordered) index :=
    Fin.ext rank
  have decode := orderEmbOfFin_finiteTouchRank later.strictPastCollisionTimeFinset
    (earlier.strictPastCollisionTime index) laterMember
  exact decode.symm.trans (congrArg later.strictPastCollisionTime sameIndex)

/-- Exact ordered witnesses agree because their underlying actual
collision proposition is identical after the event-time equality. -/
theorem strictPastCollisionOrderedPair_castLE
    (index : Fin earlier.strictPastCollisionCount) :
    earlier.strictPastCollisionOrderedPair index =
      later.strictPastCollisionOrderedPair
        (Fin.castLE (earlier.strictPastCollisionCount_le_of_le later ordered) index) := by
  let pairAt : (time : ℝ≥0) → CollisionAt epsilon gamma time →
      {pair : Fin N × Fin N // pair.1 ≠ pair.2} := fun _ collision =>
    ⟨(Classical.choose collision, Classical.choose (Classical.choose_spec collision)),
      (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec collision))).discontinuities.distinct⟩
  have sameChoice : ∀ (firstTime secondTime : ℝ≥0)
      (firstCollision : CollisionAt epsilon gamma firstTime)
      (secondCollision : CollisionAt epsilon gamma secondTime),
      firstTime = secondTime →
        pairAt firstTime firstCollision = pairAt secondTime secondCollision := by
    intro firstTime secondTime firstCollision secondCollision sameTime
    subst secondTime
    rfl
  exact sameChoice _ _ (earlier.strictPastCollisionTime_spec index).1
    (later.strictPastCollisionTime_spec
      (Fin.castLE (earlier.strictPastCollisionCount_le_of_le later ordered) index)).1
    (earlier.strictPastCollisionTime_castLE later ordered index)

/-- The actual sorted time list is the literal initial segment, not just
some equal-cardinality sublist of the later events. -/
theorem strictPastCollisionTimes_eq_take_of_le :
    List.ofFn earlier.strictPastCollisionTime =
      (List.ofFn later.strictPastCollisionTime).take earlier.strictPastCollisionCount := by
  exact ofFn_eq_take_of_castLE
    (earlier.strictPastCollisionCount_le_of_le later ordered)
    earlier.strictPastCollisionTime later.strictPastCollisionTime
    (earlier.strictPastCollisionTime_castLE later ordered)

/-- The SAME canonical physical-pair word at the earlier horizon is the
literal prefix obtained by taking its actual collision count. -/
theorem strictPastCollisionOrderedPairs_eq_take_of_le :
    earlier.strictPastCollisionOrderedPairs =
      later.strictPastCollisionOrderedPairs.take earlier.strictPastCollisionCount := by
  exact ofFn_eq_take_of_castLE
    (earlier.strictPastCollisionCount_le_of_le later ordered)
    earlier.strictPastCollisionOrderedPair later.strictPastCollisionOrderedPair
    (earlier.strictPastCollisionOrderedPair_castLE later ordered)

/-- Prefix compatibility retains every occurrence of a repeated pair and
does not impose a positive first event or exclude a collision at zero. -/
theorem strictPastCollisionOrderedPairs_isPrefix_of_le :
    earlier.strictPastCollisionOrderedPairs <+: later.strictPastCollisionOrderedPairs := by
  apply List.prefix_iff_eq_take.mpr
  rw [earlier.strictPastCollisionOrderedPairs_length]
  exact earlier.strictPastCollisionOrderedPairs_eq_take_of_le later ordered

end Boltzmann.HardSphere.RegularTrajectoryOn

end
