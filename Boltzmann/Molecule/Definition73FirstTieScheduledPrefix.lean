module

public import Boltzmann.Molecule.Definition73FirstTieStrictPast
public import Boltzmann.Molecule.Definition73WeakChronologicalLinearization

/-!
# The actual first repeated time follows its exact scheduled strict past

Locked source: arXiv:2408.07818v3, Definition 3.5, equation (7.5)
and Remark 7.4(3), printed pages 27 and 64--65. An original real atom
clock with a tie has a first repeated time and injective strict past.
The actual weak chronological schedule retains those same atoms and times.
Its first index at that repeated time is followed immediately by another
index at the same time, and every earlier scheduled atom is precisely in
the literal strict past.

The minimum index and its genuine successor are derived from the finite
time fiber and monotonicity. Both indices live in the original `Fin
M.atomCount` carrier; no predecessor-cardinality cast or nonempty strict
past is assumed. Strict parent order, not real-time injectivity, supplies
the actual precedence-respecting schedule. Negative times and a tie at the
very first schedule position are allowed without changing the time tuple.

These are finite structural witnesses. No actual measure factorization,
prefix-kernel transport, strict sector, physical flow, finite-cover formula
or first-tie nullity is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical Set

noncomputable section

variable {M : RawIncidence}

/-- A genuine first repeated time occurs at two adjacent scheduled atoms
immediately after exactly its injective strict past. -/
theorem exists_definition73FirstTieScheduledPrefix
    (times : Definition73RealAtomTimes M)
    (horder : ∀ parent child, M.Parent parent child → times child < times parent)
    (notInjective : ¬ Function.Injective times) :
    ∃ schedule : M.Definition73AtomLinearization,
      Monotone (fun index ↦ times (schedule.atomAt index)) ∧
      ∃ first second : Fin M.atomCount,
        first.val + 1 = second.val ∧
        times (schedule.atomAt first) = times (schedule.atomAt second) ∧
        (∀ atom, times atom < times (schedule.atomAt first) ↔
          schedule.indexOf atom < first) ∧
        Set.InjOn times {atom | times atom < times (schedule.atomAt first)} := by
  obtain ⟨tiedFirst, tiedSecond, different, equalTime, pastInjective⟩ :=
    exists_definition73FirstRepeatedAtomTime times notInjective
  obtain ⟨schedule, monotone⟩ := exists_definition73WeakChronologicalLinearization times horder
  let tiedIndices : Finset (Fin M.atomCount) := Finset.univ.filter
    (fun index ↦ times (schedule.atomAt index) = times tiedFirst)
  have membership (index : Fin M.atomCount) :
      index ∈ tiedIndices ↔ times (schedule.atomAt index) = times tiedFirst := by
    simp only [tiedIndices, Finset.mem_filter, Finset.mem_univ, true_and]
  have firstMember : schedule.indexOf tiedFirst ∈ tiedIndices := by
    apply (membership _).mpr
    rw [schedule.atomAt_indexOf]
  have secondMember : schedule.indexOf tiedSecond ∈ tiedIndices := by
    apply (membership _).mpr
    rw [schedule.atomAt_indexOf]
    exact equalTime.symm
  obtain ⟨first, firstMem, minimum⟩ := tiedIndices.exists_min_image
    (fun index : Fin M.atomCount ↦ index) ⟨_, firstMember⟩
  have firstTime : times (schedule.atomAt first) = times tiedFirst :=
    (membership first).mp firstMem
  have differentIndices : schedule.indexOf tiedFirst ≠ schedule.indexOf tiedSecond :=
    fun equal ↦ different (schedule.indexOf_injective equal)
  have laterExists : ∃ later : Fin M.atomCount, later ∈ tiedIndices ∧ first < later := by
    by_cases firstEq : first = schedule.indexOf tiedFirst
    · refine ⟨schedule.indexOf tiedSecond, secondMember, ?_⟩
      have distinct : first ≠ schedule.indexOf tiedSecond :=
        fun equal ↦ differentIndices (firstEq.symm.trans equal)
      exact lt_of_le_of_ne (minimum _ secondMember) distinct
    · exact ⟨schedule.indexOf tiedFirst, firstMember,
        lt_of_le_of_ne (minimum _ firstMember) firstEq⟩
  obtain ⟨later, laterMem, beforeLater⟩ := laterExists
  have nextBound : first.val + 1 < M.atomCount :=
    lt_of_le_of_lt (Nat.succ_le_of_lt beforeLater) later.isLt
  let second : Fin M.atomCount := ⟨first.val + 1, nextBound⟩
  have first_le_second : first ≤ second := Nat.le_succ first.val
  have second_le_later : second ≤ later := Nat.succ_le_of_lt beforeLater
  have adjacentEqual : times (schedule.atomAt first) = times (schedule.atomAt second) := by
    apply le_antisymm (monotone first_le_second)
    calc
      _ ≤ times (schedule.atomAt later) := monotone second_le_later
      _ = times (schedule.atomAt first) := ((membership later).mp laterMem).trans firstTime.symm
  refine ⟨schedule, monotone, first, second, rfl, adjacentEqual, ?_, ?_⟩
  · intro atom
    constructor
    · intro strictlyBefore
      by_contra notBefore
      have indexAfter : first ≤ schedule.indexOf atom := le_of_not_gt notBefore
      have timeAfter : times (schedule.atomAt first) ≤ times atom := by
        simpa only [schedule.atomAt_indexOf] using monotone indexAfter
      exact (not_le_of_gt strictlyBefore) timeAfter
    · intro before
      have weak : times atom ≤ times (schedule.atomAt first) := by
        simpa only [schedule.atomAt_indexOf] using monotone before.le
      have notEqual : times atom ≠ times (schedule.atomAt first) := by
        intro equal
        have atomMember : schedule.indexOf atom ∈ tiedIndices := by
          apply (membership _).mpr
          rw [schedule.atomAt_indexOf]
          exact equal.trans firstTime
        exact (not_le_of_gt before) (minimum _ atomMember)
      exact lt_of_le_of_ne weak notEqual
  · simpa only [firstTime] using pastInjective

/-- The same exact adjacent-first-tie witnesses apply to the whole original
real domain, with no added no-tie, strict-sector or nonnegative-time premise. -/
theorem exists_definition73FirstTieScheduledPrefix_of_mem_realAssociatedTimeDomain
    {layers : LayerData M} {tau : PositiveLayerWidth}
    {times : Definition73RealAtomTimes M}
    (hD : times ∈ definition73RealAssociatedTimeDomain layers tau)
    (notInjective : ¬ Function.Injective times) :
    ∃ schedule : M.Definition73AtomLinearization,
      Monotone (fun index ↦ times (schedule.atomAt index)) ∧
      ∃ first second : Fin M.atomCount,
        first.val + 1 = second.val ∧
        times (schedule.atomAt first) = times (schedule.atomAt second) ∧
        (∀ atom, times atom < times (schedule.atomAt first) ↔
          schedule.indexOf atom < first) ∧
        Set.InjOn times {atom | times atom < times (schedule.atomAt first)} :=
  exists_definition73FirstTieScheduledPrefix times hD.2 notInjective

end

end Boltzmann.Molecule.RawIncidence
