module

public import Boltzmann.HardSphere.ExtendedDynamics
public import Mathlib.Data.Sym.Card
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Actual unordered-pair transition times for E dynamics

Locked source: arXiv:2408.07818v3, Remark 4.2 and the COMPLETE proof of
Proposition 4.5(6), Appendix A, printed pages 187--188. This file proves
the first, finite-transition partition step of that proof, not its subsequent
subcollection-billiard identification or BFK collision bound.

The input is an actual E certificate and its already proved one-way
separation property. Continuous actual positions give an attained first
separation time whenever the pair ever separates. Before a positive first
time the distance is strictly less than epsilon; at that time it equals
epsilon; afterwards it is at least epsilon. An initially separated pair has
first time zero, whereas a never-separated pair stays overlapping forever.

Only genuine POSITIVE transitions enter the finite set below. It is an
image of the original unordered distinct physical-pair carrier, not an
ordered-pair count or a collision-event carrier. Its cardinal is at most
N.choose 2. The no-transition statement uses (start,time], so it includes
the initial and final unbounded cells without losing the change at a cut.
No collision-finiteness assumption, genericity, or collision-count conclusion
is added here. Separation persistence itself is an explicit proved-input
interface, not a hypothesis asserting the transition classification.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Set
open scoped NNReal

noncomputable section

variable {d N : ℕ} {epsilon : ℝ} {initial : Configuration d N}

namespace ExtendedDynamicsCertificate

/-- The literal distance of an unordered distinct physical pair. -/
def unorderedPairDistance (certificate : ExtendedDynamicsCertificate epsilon initial)
    (pair : DistinctParticlePair N) (time : ℝ≥0) : ℝ :=
  Sym2.lift
    ⟨fun first second => dist (position (certificate.trajectory time first))
        (position (certificate.trajectory time second)),
      fun _ _ => dist_comm _ _⟩ pair.1

@[simp]
theorem unorderedPairDistance_distinctParticlePair
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (first second : Fin N) (different : first ≠ second) (time : ℝ≥0) :
    certificate.unorderedPairDistance (distinctParticlePair first second different) time =
      dist (position (certificate.trajectory time first))
        (position (certificate.trajectory time second)) := rfl

private theorem pair_has_ordered_representative (pair : DistinctParticlePair N) :
    ∃ first second : Fin N, ∃ different : first ≠ second,
      pair = distinctParticlePair first second different := by
  obtain ⟨⟨first, second⟩, represented⟩ := Sym2.mk_surjective pair.1
  have different : first ≠ second := by
    have notDiag := pair.2
    rw [← represented] at notDiag
    simpa only [Function.uncurry, Sym2.mk_isDiag_iff] using notDiag
  exact ⟨first, second, different, Subtype.ext represented.symm⟩

/-- The pair-distance path is continuous on the original nonnegative clock. -/
theorem continuous_unorderedPairDistance
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (pair : DistinctParticlePair N) :
    Continuous (certificate.unorderedPairDistance pair) := by
  obtain ⟨first, second, different, rfl⟩ := pair_has_ordered_representative pair
  exact (certificate.admissible.positionContinuous first).dist
    (certificate.admissible.positionContinuous second)

/-- Separation persistence expressed on the genuine unordered carrier. -/
theorem unorderedPairDistance_separation
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (preserved : ExtendedSeparationPreserved certificate)
    (pair : DistinctParticlePair N) {start time : ℝ≥0} (ordered : start ≤ time)
    (separated : epsilon ≤ certificate.unorderedPairDistance pair start) :
    epsilon ≤ certificate.unorderedPairDistance pair time := by
  obtain ⟨first, second, different, rfl⟩ := pair_has_ordered_representative pair
  exact preserved first second different start time ordered separated

/-- Actual overlap times are downward closed, including the zero endpoint. -/
theorem unorderedPairOverlap_downward
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (preserved : ExtendedSeparationPreserved certificate)
    (pair : DistinctParticlePair N) {start time : ℝ≥0} (ordered : start ≤ time)
    (overlap : certificate.unorderedPairDistance pair time < epsilon) :
    certificate.unorderedPairDistance pair start < epsilon := by
  by_contra notOverlap
  exact (not_le_of_gt overlap)
    (certificate.unorderedPairDistance_separation preserved pair ordered
      (le_of_not_gt notOverlap))

/-- The infimum of actual separation times. Its interpretation as a FIRST
time is asserted only when the separation set is nonempty; the empty-set
infimum is never treated as a transition. -/
def pairFirstSeparationTime (certificate : ExtendedDynamicsCertificate epsilon initial)
    (pair : DistinctParticlePair N) : ℝ≥0 :=
  sInf {time | epsilon ≤ certificate.unorderedPairDistance pair time}

/-- Whenever separation occurs, the canonical first time is attained and
is least among ALL actual separation times. -/
theorem pairFirstSeparationTime_isLeast
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (pair : DistinctParticlePair N)
    (ever : ∃ time, epsilon ≤ certificate.unorderedPairDistance pair time) :
    IsLeast {time | epsilon ≤ certificate.unorderedPairDistance pair time}
      (certificate.pairFirstSeparationTime pair) := by
  exact (isClosed_le continuous_const
    (certificate.continuous_unorderedPairDistance pair)).isLeast_csInf ever
      ⟨0, fun _ _ => bot_le⟩

/-- Exact original non-strict separation, with the first time included. -/
theorem unorderedPairSeparated_iff_first_le
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (preserved : ExtendedSeparationPreserved certificate)
    (pair : DistinctParticlePair N)
    (ever : ∃ time, epsilon ≤ certificate.unorderedPairDistance pair time)
    (time : ℝ≥0) :
    epsilon ≤ certificate.unorderedPairDistance pair time ↔
      certificate.pairFirstSeparationTime pair ≤ time := by
  have least := certificate.pairFirstSeparationTime_isLeast pair ever
  exact ⟨fun separated => least.2 separated,
    fun ordered => certificate.unorderedPairDistance_separation preserved pair ordered least.1⟩

/-- Exact overlap is the strict initial segment, not a closed segment. -/
theorem unorderedPairOverlap_iff_lt_first
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (preserved : ExtendedSeparationPreserved certificate)
    (pair : DistinctParticlePair N)
    (ever : ∃ time, epsilon ≤ certificate.unorderedPairDistance pair time)
    (time : ℝ≥0) :
    certificate.unorderedPairDistance pair time < epsilon ↔
      time < certificate.pairFirstSeparationTime pair := by
  simpa only [not_le] using
    not_congr (certificate.unorderedPairSeparated_iff_first_le preserved pair ever time)

/-- A first time of zero means initially separated; it need not mean an
initial contact. This preserves initially strictly separated configurations. -/
theorem pairFirstSeparationTime_eq_zero_iff
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (preserved : ExtendedSeparationPreserved certificate)
    (pair : DistinctParticlePair N)
    (ever : ∃ time, epsilon ≤ certificate.unorderedPairDistance pair time) :
    certificate.pairFirstSeparationTime pair = 0 ↔
      epsilon ≤ certificate.unorderedPairDistance pair 0 := by
  simpa only [nonpos_iff_eq_zero] using
    (certificate.unorderedPairSeparated_iff_first_le preserved pair ever 0).symm

/-- Every positive first time is a genuine radius contact, derived from
continuity and minimality, with no extra collision/contact hypothesis. -/
theorem unorderedPairDistance_first_eq
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (preserved : ExtendedSeparationPreserved certificate)
    (pair : DistinctParticlePair N)
    (ever : ∃ time, epsilon ≤ certificate.unorderedPairDistance pair time)
    (positive : 0 < certificate.pairFirstSeparationTime pair) :
    certificate.unorderedPairDistance pair
      (certificate.pairFirstSeparationTime pair) = epsilon := by
  have least := certificate.pairFirstSeparationTime_isLeast pair ever
  have initialOverlap :=
    (certificate.unorderedPairOverlap_iff_lt_first preserved pair ever 0).2 positive
  apply le_antisymm _ least.1
  by_contra notUpper
  have strict : epsilon < certificate.unorderedPairDistance pair
      (certificate.pairFirstSeparationTime pair) := lt_of_not_ge notUpper
  obtain ⟨time, inInterval, contact⟩ :=
    intermediate_value_Icc (show (0 : ℝ≥0) ≤ certificate.pairFirstSeparationTime pair
      from bot_le) (certificate.continuous_unorderedPairDistance pair).continuousOn
        ⟨initialOverlap.le, strict.le⟩
  have earlier : time < certificate.pairFirstSeparationTime pair := by
    rcases lt_or_eq_of_le inInterval.2 with earlier | equal
    · exact earlier
    · rw [equal] at contact
      exact False.elim ((ne_of_gt strict) contact)
  exact (not_le_of_gt earlier) (least.2 contact.symm.le)

/-- Exhaustive pair classification: no separation ever, or an attained
first cut with exact overlap/separation sides and all zero/contact cases. -/
theorem unorderedPairOverlap_classification
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (preserved : ExtendedSeparationPreserved certificate)
    (pair : DistinctParticlePair N) :
    (∀ time, certificate.unorderedPairDistance pair time < epsilon) ∨
      ((∀ time, epsilon ≤ certificate.unorderedPairDistance pair time ↔
          certificate.pairFirstSeparationTime pair ≤ time) ∧
       (∀ time, certificate.unorderedPairDistance pair time < epsilon ↔
          time < certificate.pairFirstSeparationTime pair) ∧
       (certificate.pairFirstSeparationTime pair = 0 ↔
          epsilon ≤ certificate.unorderedPairDistance pair 0) ∧
       (0 < certificate.pairFirstSeparationTime pair →
          certificate.unorderedPairDistance pair
            (certificate.pairFirstSeparationTime pair) = epsilon)) := by
  by_cases ever : ∃ time, epsilon ≤ certificate.unorderedPairDistance pair time
  · exact Or.inr ⟨certificate.unorderedPairSeparated_iff_first_le preserved pair ever,
      certificate.unorderedPairOverlap_iff_lt_first preserved pair ever,
      certificate.pairFirstSeparationTime_eq_zero_iff preserved pair ever,
      certificate.unorderedPairDistance_first_eq preserved pair ever⟩
  · exact Or.inl (fun time => lt_of_not_ge (fun separated => ever ⟨time, separated⟩))

private instance distinctParticlePairFintype : Fintype (DistinctParticlePair N) :=
  inferInstanceAs (Fintype {pair : Sym2 (Fin N) // ¬pair.IsDiag})

/-- Genuine positive transition times, indexed only by the original
unordered DISTINCT pairs which initially overlap and eventually separate. -/
def positivePairTransitionTimes
    (certificate : ExtendedDynamicsCertificate epsilon initial) : Finset ℝ≥0 := by
  classical
  exact (Finset.univ.filter (fun pair : DistinctParticlePair N =>
    certificate.unorderedPairDistance pair 0 < epsilon ∧
      ∃ time, epsilon ≤ certificate.unorderedPairDistance pair time)).image
        certificate.pairFirstSeparationTime

/-- Exact membership retains the original unordered pair and its actual
initial overlap, eventual separation, and literal canonical first time. -/
theorem mem_positivePairTransitionTimes
    (certificate : ExtendedDynamicsCertificate epsilon initial) {cut : ℝ≥0} :
    cut ∈ certificate.positivePairTransitionTimes ↔
      ∃ pair : DistinctParticlePair N,
        certificate.unorderedPairDistance pair 0 < epsilon ∧
        (∃ time, epsilon ≤ certificate.unorderedPairDistance pair time) ∧
        certificate.pairFirstSeparationTime pair = cut := by
  classical
  constructor
  · intro member
    obtain ⟨pair, selected, equal⟩ := Finset.mem_image.mp member
    obtain ⟨initialOverlap, ever⟩ := (Finset.mem_filter.mp selected).2
    exact ⟨pair, initialOverlap, ever, equal⟩
  · rintro ⟨pair, initialOverlap, ever, equal⟩
    exact Finset.mem_image.mpr
      ⟨pair, Finset.mem_filter.mpr ⟨Finset.mem_univ _, initialOverlap, ever⟩, equal⟩

/-- Only initially overlapping unordered pairs can contribute positive cuts. -/
theorem card_positivePairTransitionTimes_le_initiallyOverlapping
    (certificate : ExtendedDynamicsCertificate epsilon initial) :
    certificate.positivePairTransitionTimes.card ≤
      (Finset.univ.filter (fun pair : DistinctParticlePair N =>
        certificate.unorderedPairDistance pair 0 < epsilon)).card := by
  classical
  unfold positivePairTransitionTimes
  apply Finset.card_image_le.trans
  apply Finset.card_le_card
  intro pair member
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Finset.mem_filter.mp member).2.1⟩

/-- At most one positive transition per unordered distinct physical pair. -/
theorem card_positivePairTransitionTimes_le
    (certificate : ExtendedDynamicsCertificate epsilon initial) :
    certificate.positivePairTransitionTimes.card ≤ N.choose 2 := by
  classical
  unfold positivePairTransitionTimes
  calc
    _ ≤ (Finset.univ : Finset (DistinctParticlePair N)).card :=
      Finset.card_image_le.trans (Finset.card_filter_le _ _)
    _ = N.choose 2 := by
      rw [Finset.card_univ]
      exact (Sym2.card_subtype_not_diag (α := Fin N)).trans
        (congrArg (fun count => count.choose 2) (Fintype.card_fin N))

/-- Every recorded cut is positive and attained at radius epsilon by an
actual initially overlapping pair. Never-separated pairs create no cut. -/
theorem positivePairTransitionTimes_spec
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (preserved : ExtendedSeparationPreserved certificate)
    {cut : ℝ≥0} (member : cut ∈ certificate.positivePairTransitionTimes) :
    0 < cut ∧ ∃ pair : DistinctParticlePair N,
      certificate.unorderedPairDistance pair 0 < epsilon ∧
      certificate.unorderedPairDistance pair cut = epsilon ∧
      certificate.pairFirstSeparationTime pair = cut := by
  obtain ⟨pair, initialOverlap, ever, rfl⟩ :=
    certificate.mem_positivePairTransitionTimes.mp member
  have positive :=
    (certificate.unorderedPairOverlap_iff_lt_first preserved pair ever 0).1 initialOverlap
  exact ⟨positive, pair, initialOverlap,
    certificate.unorderedPairDistance_first_eq preserved pair ever positive, rfl⟩

/-- No transition in (start,time] means exactly the SAME overlap status.
The start may be zero or itself a cut, and there need be no later cut. -/
theorem unorderedPairOverlap_iff_of_noTransition
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (preserved : ExtendedSeparationPreserved certificate)
    {start time : ℝ≥0} (ordered : start ≤ time)
    (noTransition : Disjoint (certificate.positivePairTransitionTimes : Set ℝ≥0)
      (Ioc start time)) (pair : DistinctParticlePair N) :
    certificate.unorderedPairDistance pair start < epsilon ↔
      certificate.unorderedPairDistance pair time < epsilon := by
  constructor
  · intro overlap
    by_contra notOverlap
    have ever : ∃ time, epsilon ≤ certificate.unorderedPairDistance pair time :=
      ⟨time, le_of_not_gt notOverlap⟩
    have member : certificate.pairFirstSeparationTime pair ∈
        certificate.positivePairTransitionTimes := by
      exact certificate.mem_positivePairTransitionTimes.mpr
        ⟨pair, certificate.unorderedPairOverlap_downward preserved pair bot_le overlap,
          ever, rfl⟩
    exact Set.disjoint_left.mp noTransition member
      ⟨(certificate.unorderedPairOverlap_iff_lt_first preserved pair ever start).1 overlap,
        (certificate.unorderedPairSeparated_iff_first_le preserved pair ever time).1
          (le_of_not_gt notOverlap)⟩
  · exact certificate.unorderedPairOverlap_downward preserved pair ordered

/-- The literal set K of overlapping unordered pairs is constant across
any cut-free interval, including both outer intervals of the finite partition. -/
theorem overlappingPairs_eq_of_noTransition
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (preserved : ExtendedSeparationPreserved certificate)
    {start time : ℝ≥0} (ordered : start ≤ time)
    (noTransition : Disjoint (certificate.positivePairTransitionTimes : Set ℝ≥0)
      (Ioc start time)) :
    {pair : DistinctParticlePair N | certificate.unorderedPairDistance pair start < epsilon} =
      {pair : DistinctParticlePair N | certificate.unorderedPairDistance pair time < epsilon} := by
  exact Set.ext (fun pair =>
    certificate.unorderedPairOverlap_iff_of_noTransition preserved ordered noTransition pair)

end ExtendedDynamicsCertificate

end

end Boltzmann.HardSphere
