module

public import Boltzmann.HardSphere.AlexanderMatchingPositionContinuity

/-!
# The actual open geometric chronology domain for a matching

The domain retains positive diameter, a positive real horizon, every
selected pair's genuine smaller-root domain, and strict separation of
every distinct unselected pair over the whole normalized compact interval.
Its physical observation time is exactly `u * T`. No ordering or inequality
between different selected hit times is imposed.

Openness uses joint continuity of positions, not of the discontinuous
phase path. Compactness makes each strict other-pair separation uniform
in nearby initial phases. The geometric contact carrier and nonoverlap
conclusions are then derived on the actual closed horizon. No original
trajectory certificate or local-law realization is assumed or concluded.
For an empty matching the tests still include every distinct pair.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open scoped Topology

/-- Genuine matching chronology: roots for each selected edge, and actual
whole-window strict separation for all other unordered distinct pairs. -/
def matchingChronologyDomain {d N m : ℕ} (ε T : ℝ)
    (M : CollisionLabelMatching N m) : Set (Boltzmann.Configuration d N) :=
  {Z | 0 < ε ∧ 0 < T ∧
    (∀ e, Z ∈ oneCollisionDomain ε T (M.left e) (M.right e)) ∧
    ∀ i j : Fin N, i ≠ j → ¬ M.Selected i j →
      ∀ u ∈ Icc (0 : ℝ) 1,
        ε < dist (matchingRealCandidate ε M Z (u * T) i).1
          (matchingRealCandidate ε M Z (u * T) j).1}

/-- Membership exposes precisely the literal geometric tests, including
both normalized compact endpoints and every selected edge root domain. -/
theorem mem_matchingChronologyDomain_iff {d N m : ℕ} {ε T : ℝ}
    {M : CollisionLabelMatching N m} {Z : Boltzmann.Configuration d N} :
    Z ∈ matchingChronologyDomain ε T M ↔
      0 < ε ∧ 0 < T ∧
      (∀ e, Z ∈ oneCollisionDomain ε T (M.left e) (M.right e)) ∧
      ∀ i j : Fin N, i ≠ j → ¬ M.Selected i j →
        ∀ u ∈ Icc (0 : ℝ) 1,
          ε < dist (matchingRealCandidate ε M Z (u * T) i).1
            (matchingRealCandidate ε M Z (u * T) j).1 := Iff.rfl

private theorem isOpen_matchingPairRootSet {d N m : ℕ} (ε T : ℝ)
    (M : CollisionLabelMatching N m) :
    IsOpen ({Z | ∀ e, Z ∈ oneCollisionDomain ε T (M.left e) (M.right e)} :
      Set (Boltzmann.Configuration d N)) := by
  have equal : ({Z | ∀ e, Z ∈ oneCollisionDomain ε T (M.left e) (M.right e)} :
      Set (Boltzmann.Configuration d N)) =
      ⋂ e, oneCollisionDomain ε T (M.left e) (M.right e) := by
    ext Z
    simp only [mem_ofPred_eq, mem_iInter]
  rw [equal]
  exact isOpen_iInter_of_finite fun e =>
    isOpen_oneCollisionDomain ε T (M.left e) (M.right e)

private theorem continuousAt_matchingNormalized_position
    {d N m : ℕ} {ε T : ℝ} (M : CollisionLabelMatching N m)
    (Z : Boltzmann.Configuration d N)
    (roots : ∀ e, Z ∈ oneCollisionDomain ε T (M.left e) (M.right e))
    (k : Fin N) (u : ℝ) :
    ContinuousAt (fun p : Boltzmann.Configuration d N × ℝ =>
      (matchingRealCandidate ε M p.1 (p.2 * T) k).1) (Z, u) := by
  have neighborhood :
      ({W | ∀ e, W ∈ oneCollisionDomain ε T (M.left e) (M.right e)} ×ˢ
        (Set.univ : Set ℝ)) ∈ 𝓝 (Z, u * T) :=
    ((isOpen_matchingPairRootSet ε T M).prod isOpen_univ).mem_nhds
      ⟨roots, Set.mem_univ _⟩
  have positions := (continuousOn_matchingRealCandidate_position ε T M k).continuousAt
    neighborhood
  have clock : ContinuousAt (fun p : Boltzmann.Configuration d N × ℝ =>
      (p.1, p.2 * T)) (Z, u) := by fun_prop
  exact positions.comp (x := (Z, u))
    (f := fun p : Boltzmann.Configuration d N × ℝ => (p.1, p.2 * T)) clock

/-- The actual matching chronology domain is open in the ambient finite
Euclidean phase space. Uniformity is over the entire compact physical
window; tied selected roots remain allowed throughout the neighborhood. -/
theorem isOpen_matchingChronologyDomain {d N m : ℕ} (ε T : ℝ)
    (M : CollisionLabelMatching N m) :
    IsOpen (matchingChronologyDomain (d := d) ε T M) := by
  apply isOpen_iff_mem_nhds.mpr
  intro Z member
  obtain ⟨hε, hT, roots, separated⟩ := member
  have pairNeighborhood : ∀ i j : Fin N, ∀ᶠ W in 𝓝 Z,
      i ≠ j → ¬ M.Selected i j → ∀ u ∈ Icc (0 : ℝ) 1,
        ε < dist (matchingRealCandidate ε M W (u * T) i).1
          (matchingRealCandidate ε M W (u * T) j).1 := by
    intro i j
    by_cases same : i = j
    · exact Filter.Eventually.of_forall fun _ distinct _ => (distinct same).elim
    by_cases selected : M.Selected i j
    · exact Filter.Eventually.of_forall fun _ _ other => (other selected).elim
    have uniform : ∀ᶠ W in 𝓝 Z, ∀ u ∈ Icc (0 : ℝ) 1,
        ε < dist (matchingRealCandidate ε M W (u * T) i).1
          (matchingRealCandidate ε M W (u * T) j).1 := by
      apply isCompact_Icc.eventually_forall_of_forall_eventually
      intro u hu
      have distance : ContinuousAt (fun p : Boltzmann.Configuration d N × ℝ =>
          dist (matchingRealCandidate ε M p.1 (p.2 * T) i).1
            (matchingRealCandidate ε M p.1 (p.2 * T) j).1) (Z, u) :=
        (continuousAt_matchingNormalized_position M Z roots i u).dist
          (continuousAt_matchingNormalized_position M Z roots j u)
      exact distance.eventually_const_lt (separated i j same selected u hu)
    exact uniform.mono fun _ h _ _ => h
  have allPairs : ∀ᶠ W in 𝓝 Z, ∀ i j : Fin N,
      i ≠ j → ¬ M.Selected i j → ∀ u ∈ Icc (0 : ℝ) 1,
        ε < dist (matchingRealCandidate ε M W (u * T) i).1
          (matchingRealCandidate ε M W (u * T) j).1 :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (pairNeighborhood i)
  filter_upwards [(isOpen_matchingPairRootSet ε T M).mem_nhds roots, allPairs]
    with W rootsW otherW
  exact ⟨hε, hT, rootsW, otherW⟩

/-- Every unselected unordered pair is strictly separated at every
literal real time in the closed physical horizon, not just sampled times. -/
theorem matchingChronologyDomain_other_strictSeparation
    {d N m : ℕ} {ε T t : ℝ} {M : CollisionLabelMatching N m}
    {Z : Boltzmann.Configuration d N}
    (member : Z ∈ matchingChronologyDomain ε T M)
    (ht : t ∈ Icc (0 : ℝ) T) (i j : Fin N)
    (distinct : i ≠ j) (other : ¬ M.Selected i j) :
    ε < dist (matchingRealCandidate ε M Z t i).1
      (matchingRealCandidate ε M Z t j).1 := by
  have normalized : t / T ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht.1 member.2.1.le, (div_le_one member.2.1).mpr ht.2⟩
  have separated := member.2.2.2 i j distinct other (t / T) normalized
  simpa only [div_mul_cancel₀ t member.2.1.ne'] using separated

/-- A selected pair's actual geometric contact is exactly its own root.
This pair-local conclusion is valid on the full real clock; unrelated
pair separation is claimed only on the domain's closed horizon. -/
theorem matchingChronologyDomain_selected_dist_eq_iff
    {d N m : ℕ} {ε T t : ℝ} {M : CollisionLabelMatching N m}
    {Z : Boltzmann.Configuration d N}
    (member : Z ∈ matchingChronologyDomain ε T M) (e : Fin m) :
    dist (matchingRealCandidate ε M Z t (M.left e)).1
      (matchingRealCandidate ε M Z t (M.right e)).1 = ε ↔
      t = oneCollisionTime ε (M.left e) (M.right e) Z := by
  rw [matchingRealCandidate_apply_left, matchingRealCandidate_apply_right]
  exact oneCollisionRealCandidate_selected_dist_eq_iff_of_pairDomain
    member.1 (M.left_ne_right e) (member.2.2.1 e)

/-- On the closed physical horizon, the whole actual geometric contact
carrier is exactly the selected unordered edges at their genuine roots.
Equal root times do not identify or discard distinct disjoint edges. -/
theorem matchingChronologyDomain_contact_iff
    {d N m : ℕ} {ε T t : ℝ} {M : CollisionLabelMatching N m}
    {Z : Boltzmann.Configuration d N}
    (member : Z ∈ matchingChronologyDomain ε T M)
    (ht : t ∈ Icc (0 : ℝ) T) (i j : Fin N) (distinct : i ≠ j) :
    dist (matchingRealCandidate ε M Z t i).1
      (matchingRealCandidate ε M Z t j).1 = ε ↔
      ∃ e, ((i = M.left e ∧ j = M.right e) ∨
        (i = M.right e ∧ j = M.left e)) ∧
        t = oneCollisionTime ε (M.left e) (M.right e) Z := by
  constructor
  · intro contact
    by_cases selected : M.Selected i j
    · obtain ⟨e, pair⟩ := (M.selected_iff_exists_edge i j).mp selected
      refine ⟨e, pair, ?_⟩
      apply (matchingChronologyDomain_selected_dist_eq_iff member e).mp
      rcases pair with ⟨first, second⟩ | ⟨first, second⟩
      · simpa only [first, second] using contact
      · simpa only [first, second, dist_comm] using contact
    · exact False.elim ((ne_of_gt
        (matchingChronologyDomain_other_strictSeparation member ht i j distinct selected)) contact)
  · rintro ⟨e, pair, atRoot⟩
    have contact := (matchingChronologyDomain_selected_dist_eq_iff member e).mpr atRoot
    rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact contact
    · simpa only [dist_comm] using contact

/-- Actual all-particle nonoverlap throughout the closed physical horizon
follows from the selected-pair geometry and the strict other-pair tests.
This is not yet a certificate of the remaining local trajectory laws. -/
theorem matchingChronologyDomain_nonoverlap
    {d N m : ℕ} {ε T t : ℝ} {M : CollisionLabelMatching N m}
    {Z : Boltzmann.Configuration d N}
    (member : Z ∈ matchingChronologyDomain ε T M)
    (ht : t ∈ Icc (0 : ℝ) T) : Boltzmann.Nonoverlap ε (matchingRealCandidate ε M Z t) := by
  have edgeNonoverlap (e : Fin m) :
      ε ≤ dist (matchingRealCandidate ε M Z t (M.left e)).1
        (matchingRealCandidate ε M Z t (M.right e)).1 := by
    by_cases atRoot : t = oneCollisionTime ε (M.left e) (M.right e) Z
    · exact ((matchingChronologyDomain_selected_dist_eq_iff member e).mpr atRoot).ge
    · rw [matchingRealCandidate_apply_left, matchingRealCandidate_apply_right]
      exact (oneCollisionRealCandidate_selected_strictSeparation_of_pairDomain
        member.1 (M.left_ne_right e) (member.2.2.1 e) atRoot).le
  intro i j distinct
  change ε ≤ dist (matchingRealCandidate ε M Z t i).1
    (matchingRealCandidate ε M Z t j).1
  by_cases selected : M.Selected i j
  · obtain ⟨e, pair⟩ := (M.selected_iff_exists_edge i j).mp selected
    rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact edgeNonoverlap e
    · simpa only [dist_comm] using edgeNonoverlap e
  · exact (matchingChronologyDomain_other_strictSeparation member ht i j distinct selected).le

/-- Empty matching retains the complete free-window geometric condition,
along with positive diameter and positive horizon. It never turns the
physical domain into the unrestricted configuration space. -/
theorem mem_matchingChronologyDomain_empty_iff
    {d N : ℕ} {ε T : ℝ} (M : CollisionLabelMatching N 0)
    {Z : Boltzmann.Configuration d N} :
    Z ∈ matchingChronologyDomain ε T M ↔
      0 < ε ∧ 0 < T ∧ Z ∈ originalZeroCollisionRealWindowDomain d N ε 0 T := by
  constructor
  · intro member
    refine ⟨member.1, member.2.1, ?_⟩
    intro t ht i j distinct
    have noSelected : ¬ M.Selected i j := by
      rintro ⟨_, e, _⟩
      exact Fin.elim0 e
    simpa only [matchingRealCandidate_empty] using
      matchingChronologyDomain_other_strictSeparation member ht i j distinct noSelected
  · rintro ⟨hε, hT, separated⟩
    refine ⟨hε, hT, ?_, ?_⟩
    · intro e
      exact Fin.elim0 e
    · intro i j distinct _other u hu
      have time : u * T ∈ Icc (0 : ℝ) T := by
        refine ⟨mul_nonneg hu.1 hT.le, ?_⟩
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hu.2 hT.le
      simpa only [matchingRealCandidate_empty] using separated (u * T) time i j distinct

end Boltzmann.HardSphere
