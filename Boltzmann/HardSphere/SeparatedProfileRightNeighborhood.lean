module

public import Boltzmann.HardSphere.FixedSeparatedPairProfileCells
public import Mathlib.Topology.Order.LeftRightNhds

/-!
# Genuine right neighborhoods of actual separated-pair profiles

Locked source: arXiv:2408.07818v3, Remark 4.2 and the COMPLETE
Appendix A proof of Proposition 4.5, item (6), printed pages 187--188.
An actual E trajectory with separation persistence has the SAME physical
pair profile on a nonempty right interval at EVERY nonnegative time.
Selected pairs stay separated. Each unselected pair has a strictly
sub-radius distance, which persists locally by position continuity.
The original pair carrier is finite, so these neighborhoods have a common
right neighborhood. No proposed time-cell shape is an input.

This includes zero, first-separation cuts, empty profiles and the final
unbounded time region. Every actual cell member has a strictly later
member of the SAME cell; therefore no cell has a greatest member. If
the actual cell is bounded above, its supremum is not a member. The
left endpoint and a complete half-open interval representation are not
redefined here. No collision at a cut is excluded, and no finite collision
history, measurability, billiard realization or BFK bound is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ExtendedDynamicsCertificate

open Filter Set
open scoped NNReal Topology

noncomputable section

variable {d N : ℕ} {epsilon : ℝ} {initial : Configuration d N}

/-- Every actual profile is constant on a genuine right neighborhood,
including its initial time. No positive time or absent collision is required. -/
theorem separatedPairProfile_eventuallyEq_right
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (preserved : ExtendedSeparationPreserved certificate) (start : ℝ≥0) :
    ∀ᶠ time in 𝓝[Ici start] start,
      certificate.separatedPairProfile time = certificate.separatedPairProfile start := by
  classical
  letI : Fintype (DistinctParticlePair N) :=
    inferInstanceAs (Fintype {pair : Sym2 (Fin N) // ¬pair.IsDiag})
  have after : ∀ᶠ time in 𝓝[Ici start] start, start ≤ time := self_mem_nhdsWithin
  have eachPair : ∀ pair : DistinctParticlePair N,
      ∀ᶠ time in 𝓝[Ici start] start,
        (pair ∈ certificate.separatedPairProfile time ↔
          pair ∈ certificate.separatedPairProfile start) := by
    intro pair
    by_cases selected : pair ∈ certificate.separatedPairProfile start
    · filter_upwards [after] with time ordered
      exact iff_of_true (certificate.separatedPairProfile_mono preserved ordered selected)
        selected
    · have overlap : certificate.unorderedPairDistance pair start < epsilon := by
        apply lt_of_not_ge
        intro separated
        exact selected ((certificate.mem_separatedPairProfile start pair).mpr separated)
      have nearby : ∀ᶠ time in 𝓝 start,
          certificate.unorderedPairDistance pair time < epsilon :=
        (certificate.continuous_unorderedPairDistance pair).continuousAt.eventually
          (eventually_lt_nhds overlap)
      filter_upwards [nearby.filter_mono nhdsWithin_le_nhds] with time stillOverlap
      exact iff_of_false
        (fun member => (not_le_of_gt stillOverlap)
          ((certificate.mem_separatedPairProfile time pair).mp member)) selected
  filter_upwards [Filter.eventually_all.mpr eachPair] with time samePairs
  exact Finset.ext samePairs

/-- A literal nonempty half-open right interval is derived from the
neighborhood theorem on the original nonnegative time axis. -/
theorem exists_Ico_separatedPairProfile_eq
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (preserved : ExtendedSeparationPreserved certificate) (start : ℝ≥0) :
    ∃ upper : ℝ≥0, start < upper ∧
      ∀ time ∈ Ico start upper,
        certificate.separatedPairProfile time = certificate.separatedPairProfile start := by
  exact mem_nhdsGE_iff_exists_Ico_subset.mp
    (certificate.separatedPairProfile_eventuallyEq_right preserved start)

/-- There is always a strictly later time in the SAME actual profile,
even when the starting time is zero or is a transition cut. -/
theorem exists_gt_separatedPairProfile_eq
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (preserved : ExtendedSeparationPreserved certificate) (start : ℝ≥0) :
    ∃ time : ℝ≥0, start < time ∧
      certificate.separatedPairProfile time = certificate.separatedPairProfile start := by
  obtain ⟨upper, ordered, constant⟩ :=
    certificate.exists_Ico_separatedPairProfile_eq preserved start
  obtain ⟨time, after, before⟩ := exists_between ordered
  exact ⟨time, after, constant time ⟨after.le, before⟩⟩

/-- The actual time fiber has no greatest member. No realization or
nonempty-profile assumption hides a singleton or zero-time exception. -/
theorem separatedPairProfileTimeCell_not_isGreatest
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (preserved : ExtendedSeparationPreserved certificate)
    (profile : Finset (DistinctParticlePair N)) (time : ℝ≥0) :
    ¬IsGreatest (certificate.separatedPairProfileTimeCell profile) time := by
  intro greatest
  obtain ⟨later, after, same⟩ :=
    certificate.exists_gt_separatedPairProfile_eq preserved time
  have member : later ∈ certificate.separatedPairProfileTimeCell profile :=
    same.trans greatest.1
  exact (not_le_of_gt after) (greatest.2 member)

/-- If an actual profile cell has a finite upper bound, its supremum is
excluded. This proves the open upper-boundary direction without supplying
a cell interval or invoking a hypothetical collision-free cut. -/
theorem separatedPairProfileTimeCell_csSup_not_mem
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (preserved : ExtendedSeparationPreserved certificate)
    (profile : Finset (DistinctParticlePair N))
    (bounded : BddAbove (certificate.separatedPairProfileTimeCell profile)) :
    sSup (certificate.separatedPairProfileTimeCell profile) ∉
      certificate.separatedPairProfileTimeCell profile := by
  intro member
  apply certificate.separatedPairProfileTimeCell_not_isGreatest preserved profile _
  exact ⟨member, fun _ belongs => le_csSup bounded belongs⟩

end

end Boltzmann.HardSphere.ExtendedDynamicsCertificate
