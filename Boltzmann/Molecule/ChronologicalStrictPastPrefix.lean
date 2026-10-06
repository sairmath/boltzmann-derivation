module

public import Boltzmann.Molecule.Definition73WeakChronologicalLinearization

/-!
# An exact scheduled prefix for the strict past of an arbitrary real query

Locked source: arXiv:2408.07818v3, Definition 3.5 and equation (7.5),
with Remark 7.4(3), printed pages 27 and 64--65. The original parent-time
order is strict, but unrelated atoms may have equal real event times.
The existing weak chronological linearization retains that original clock
and the actual finite atom carrier. This file cuts that genuine schedule
immediately before the first atom whose time is not strictly below the query.

The count is an actual natural number bounded by the original atom count;
its index predicate is proved equivalent to the original strict time test.
Every atom at the query time is excluded, including simultaneous atoms.
Negative queries, the empty atom carrier, and the full-prefix case are kept.
No time injectivity, regular state, dimension, radius, physical trajectory,
strict-domain membership, or exceptional-set hypothesis is required.

This is only a finite ordering statement. In particular, identifying a
physical query-time phase still requires the actual frontier time-cell
reader; this file does not replace a left-continuous endpoint by an outgoing
top-edge phase.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical

noncomputable section

/-- A nondecreasing real clock on the literal finite index carrier has an
exact initial segment consisting of the values strictly below a real query. -/
theorem exists_definition73MonotoneRealStrictPastCut
    {count : ℕ} (times : Fin count → ℝ) (hmonotone : Monotone times)
    (query : ℝ) :
    ∃ cut : ℕ, cut ≤ count ∧
      ∀ index : Fin count, index.val < cut ↔ times index < query := by
  let excluded : Finset (Fin count) :=
    Finset.univ.filter (fun index ↦ ¬ times index < query)
  have membership (index : Fin count) :
      index ∈ excluded ↔ ¬ times index < query := by
    simp only [excluded, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases nonempty : excluded.Nonempty
  · obtain ⟨first, firstMem, minimum⟩ := excluded.exists_min_image
      (fun index : Fin count ↦ index) nonempty
    refine ⟨first.val, first.isLt.le, ?_⟩
    intro index
    constructor
    · intro before
      by_contra notBeforeTime
      have indexMem : index ∈ excluded := (membership index).mpr notBeforeTime
      exact (not_le_of_gt before) (minimum index indexMem)
    · intro beforeTime
      by_contra notBefore
      have indexAfter : first ≤ index := Nat.le_of_not_gt notBefore
      exact ((membership first).mp firstMem)
        (lt_of_le_of_lt (hmonotone indexAfter) beforeTime)
  · refine ⟨count, le_rfl, ?_⟩
    intro index
    constructor
    · intro _
      by_contra notBeforeTime
      exact nonempty ⟨index, (membership index).mpr notBeforeTime⟩
    · intro _
      exact index.isLt

variable {M : RawIncidence}

/-- Strict original parent-time order supplies a genuine atom schedule and
an exact bounded prefix containing precisely the atoms strictly before the
query. The returned schedule is chronological without breaking time ties. -/
theorem exists_definition73ChronologicalStrictPastPrefix
    (times : Definition73RealAtomTimes M)
    (horder : ∀ parent child, M.Parent parent child → times child < times parent)
    (query : ℝ) :
    ∃ schedule : M.Definition73AtomLinearization,
      Monotone (fun index ↦ times (schedule.atomAt index)) ∧
      ∃ count : ℕ, count ≤ M.atomCount ∧
        ∀ atom, (schedule.indexOf atom).val < count ↔ times atom < query := by
  obtain ⟨schedule, monotone⟩ :=
    exists_definition73WeakChronologicalLinearization times horder
  obtain ⟨count, bounded, cut⟩ := exists_definition73MonotoneRealStrictPastCut
    (fun index ↦ times (schedule.atomAt index)) monotone query
  refine ⟨schedule, monotone, count, bounded, ?_⟩
  intro atom
  simpa only [schedule.atomAt_indexOf] using cut (schedule.indexOf atom)

end

end Boltzmann.Molecule.RawIncidence
