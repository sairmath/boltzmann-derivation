module

public import Boltzmann.HardSphere.AlexanderExtendedChronologyWord
public import Boltzmann.HardSphere.AlexanderExtendedChronologyRecognition

/-!
# Finite E chronology coverage from actual collision carriers

Genuine time translation preserves the actual E event predicate. Passing
strictly beyond an actual collision strictly reduces the proved finite
collision carrier. Strong induction then covers each finite observation
window with free endpoints and unique geometric contact pairs by actual
zero/one chronology blocks. Neither a finite-word witness nor a collision
bound is a premise. Endpoint freeness and geometric pair uniqueness are
explicit; their almost-everywhere discharge is a separate step.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set
open scoped NNReal

/-- Actual E collision times translate exactly, including the incoming
value at the new zero endpoint. -/
theorem ExtendedDynamicsCertificate.collisionAt_timeShift_iff
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (certificate : ExtendedDynamicsCertificate ε Z) (b s : ℝ≥0) :
    CollisionAt ε (certificate.timeShift b).trajectory s ↔
      CollisionAt ε certificate.trajectory (b + s) := by
  rw [(certificate.timeShift b).collisionAt_iff_mem_enabledContactLocus s,
    certificate.collisionAt_iff_mem_enabledContactLocus (b + s)]
  rfl

/-- Moving strictly beyond a genuine collision strictly decreases the
finite actual event count. The comparison uses the injective clock
translation, not an inferred equality of physical event data from counts. -/
theorem ExtendedDynamicsCertificate.collisionCount_timeShift_lt
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (certificate : ExtendedDynamicsCertificate ε Z) {a b : ℝ≥0}
    (after : a < b) (event : CollisionAt ε certificate.trajectory a) :
    (collisionTimes ε (certificate.timeShift b).trajectory).ncard <
      (collisionTimes ε certificate.trajectory).ncard := by
  let times := collisionTimes ε (certificate.timeShift b).trajectory
  have subset : (fun s : ℝ≥0 => b + s) '' times ⊆ collisionTimes ε certificate.trajectory := by
    rintro _ ⟨s, actual, rfl⟩
    exact (certificate.collisionAt_timeShift_iff b s).mp actual
  have strict : (fun s : ℝ≥0 => b + s) '' times ⊂ collisionTimes ε certificate.trajectory := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨subset, ?_⟩
    intro same
    have member : a ∈ (fun s : ℝ≥0 => b + s) '' times := same.symm ▸ event
    obtain ⟨s, _, clock⟩ := member
    have before : b ≤ a := clock ▸ (show b ≤ b + s from le_self_add)
    exact (not_le_of_gt after) before
  have cardinal : ((fun s : ℝ≥0 => b + s) '' times).ncard = times.ncard :=
    Set.InjOn.ncard_image (fun _ _ _ _ same => add_left_cancel same)
  rw [← cardinal]
  exact Set.ncard_lt_ncard strict certificate.satisfiesBFKCollisionBound.collisionTimesFinite

/-- Every actual finite E observation with free endpoints and unique
geometric contact pairs belongs to a finite genuine chronology word of
exactly that duration. Its finiteness is derived from the proved BFK bound;
each selected event is strictly interior and keeps its ordered labels. -/
theorem ExtendedDynamicsCertificate.exists_chronologyWord_of_free_endpoints
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (certificate : ExtendedDynamicsCertificate ε Z) (T : ℝ≥0)
    (initialFree : ¬ CollisionAt ε certificate.trajectory 0)
    (terminalFree : ¬ CollisionAt ε certificate.trajectory T)
    (unique : ∀ s : ℝ≥0, HasUniqueContactPair ε (certificate.trajectory s)) :
    ∃ word : List (ExtendedChronologyBlock N), extendedChronologyWordDuration word = T ∧
      Z ∈ extendedChronologyWordDomain ε word := by
  classical
  suffices construction : ∀ n : ℕ, ∀ W : Boltzmann.Configuration d N,
      ∀ path : ExtendedDynamicsCertificate ε W, ∀ horizon : ℝ≥0,
      (collisionTimes ε path.trajectory).ncard ≤ n →
      (¬ CollisionAt ε path.trajectory 0) → (¬ CollisionAt ε path.trajectory horizon) →
      (∀ s : ℝ≥0, HasUniqueContactPair ε (path.trajectory s)) →
      ∃ word : List (ExtendedChronologyBlock N), extendedChronologyWordDuration word = horizon ∧
        W ∈ extendedChronologyWordDomain ε word by
    exact construction _ Z certificate T le_rfl initialFree terminalFree unique
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro W path horizon bound noZero noEnd pairs
      by_cases none : ∀ s ≤ horizon, ¬ CollisionAt ε path.trajectory s
      · refine ⟨[.freeFlight horizon], by simp [extendedChronologyWordDuration,
          ExtendedChronologyBlock.duration], ?_⟩
        exact ⟨path.mem_freeFlightDomain_of_noCollision horizon none, Set.mem_univ _⟩
      · push Not at none
        obtain ⟨t, beforeT, collisionT⟩ := none
        have finite := path.satisfiesBFKCollisionBound.collisionTimesFinite
        let events := finite.toFinset
        have nonempty : events.Nonempty := ⟨t, finite.mem_toFinset.mpr collisionT⟩
        let c := events.min' nonempty
        have actual : CollisionAt ε path.trajectory c :=
          finite.mem_toFinset.mp (events.min'_mem nonempty)
        have least (s : ℝ≥0) (event : CollisionAt ε path.trajectory s) : c ≤ s :=
          events.min'_le s (finite.mem_toFinset.mpr event)
        have cPositive : 0 < c := lt_of_le_of_ne zero_le (fun equality => noZero (equality ▸ actual))
        have cBefore : c < horizon := lt_of_le_of_ne ((least t collisionT).trans beforeT)
          (fun equality => noEnd (equality ▸ actual))
        obtain ⟨r, cR, rightGap⟩ := path.admissible.exists_collisionFree_right_interval actual
        obtain ⟨b, cB, bUpper⟩ := exists_between (lt_min cR cBefore)
        have bR : b < r := bUpper.trans_le (min_le_left r horizon)
        have bHorizon : b < horizon := bUpper.trans_le (min_le_right r horizon)
        have onlyEvent (s : ℝ≥0) (before : s ≤ b) (event : CollisionAt ε path.trajectory s) :
            s = c := by
          apply le_antisymm _ (least s event)
          by_contra later
          exact rightGap s ⟨lt_of_not_ge later, before.trans bR.le⟩ event
        obtain ⟨i, j, ω, selected⟩ := actual
        have headDomain := path.mem_oneCollisionChronology_of_unique_event
          cPositive cB selected onlyEvent (pairs c)
        have decreased := path.collisionCount_timeShift_lt cB (show CollisionAt ε path.trajectory c from
          ⟨i, j, ω, selected⟩)
        have restartNoZero : ¬ CollisionAt ε (path.timeShift b).trajectory 0 := by
          rw [path.collisionAt_timeShift_iff, add_zero]
          exact rightGap b ⟨cB, bR.le⟩
        have restartNoEnd : ¬ CollisionAt ε (path.timeShift b).trajectory (horizon - b) := by
          rw [path.collisionAt_timeShift_iff, add_tsub_cancel_of_le bHorizon.le]
          exact noEnd
        obtain ⟨word, duration, domain⟩ := ih _ (decreased.trans_le bound) (path.trajectory b)
          (path.timeShift b) (horizon - b) le_rfl restartNoZero restartNoEnd
          (fun s => pairs (b + s))
        refine ⟨.oneCollision b i j :: word, ?_, headDomain, ?_⟩
        · simp only [extendedChronologyWordDuration, ExtendedChronologyBlock.duration,
            duration, add_tsub_cancel_of_le bHorizon.le]
        · change (ExtendedChronologyBlock.oneCollision b i j).endpoint ε W ∈
            extendedChronologyWordDomain ε word
          rw [ExtendedChronologyBlock.endpoint_eq_trajectory (.oneCollision b i j) path headDomain]
          exact domain

end Boltzmann.HardSphere
