module

public import Boltzmann.HardSphere.AlexanderTruncatedChronologyWord

/-!
# Finite physical chronology coverage for the history-dependent rule

Induction reduces the actual finite event set after an absolute starting
clock. The same certificate and its earlier word are retained, rather than
restarting a truncated trajectory. Cardinalities are used only for termination
of this induction, never to identify physical events or graphs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set
open scoped NNReal

/-- Every actual window with free endpoints and unique geometric contact
pairs has a finite history-sensitive chronology of exactly its duration.
Collision finiteness comes from the proved concrete truncation theorem. -/
theorem ModifiedDynamicsCertificate.exists_truncatedChronology_of_free_endpoints
    {d N Λ Γ : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (certificate : ModifiedDynamicsCertificate ε (alexanderTruncatedHistoryGoverningProperty Λ Γ) Z)
    (hΛ : 1 ≤ Λ) {a b : ℝ≥0} {word : List (AlexanderBackwardPair N)}
    (actual : ActualBackwardCollisionWord ε certificate.trajectory a word) (order : a ≤ b)
    (leftFree : ¬ Boltzmann.HardSphere.CollisionAt ε certificate.trajectory a)
    (rightFree : ¬ Boltzmann.HardSphere.CollisionAt ε certificate.trajectory b)
    (unique : ∀ s : ℝ≥0, HasUniqueContactPair ε (certificate.trajectory s)) :
    ∃ blocks : List (AlexanderTruncatedChronologyBlock N),
      alexanderTruncatedChronologyDuration blocks = b - a ∧
        certificate.trajectory a ∈ alexanderTruncatedChronologyDomain ε Λ Γ blocks word := by
  classical
  have finite := (certificate.truncatedCollisionCount_le_without_exceptionalPremise hΛ).1
  let times := finite.toFinset
  suffices construction : ∀ n : ℕ, ∀ a : ℝ≥0, ∀ word : List (AlexanderBackwardPair N),
      (times.filter (fun s => a ≤ s)).card ≤ n → a ≤ b →
      ActualBackwardCollisionWord ε certificate.trajectory a word →
      (¬ Boltzmann.HardSphere.CollisionAt ε certificate.trajectory a) →
      ∃ blocks : List (AlexanderTruncatedChronologyBlock N),
        alexanderTruncatedChronologyDuration blocks = b - a ∧
          certificate.trajectory a ∈ alexanderTruncatedChronologyDomain ε Λ Γ blocks word by
    exact construction _ a word le_rfl order actual leftFree
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro a word bound order actual noStart
      by_cases none : ∀ s : ℝ≥0, a ≤ s → s ≤ b →
          ¬ Boltzmann.HardSphere.CollisionAt ε certificate.trajectory s
      · refine ⟨[.freeFlight (b - a)], by simp [alexanderTruncatedChronologyDuration,
          AlexanderTruncatedChronologyBlock.duration], ?_⟩
        exact ⟨certificate.truncated_mem_freeFlightDomain_of_noCollision actual order none, Set.mem_univ _⟩
      · push Not at none
        obtain ⟨t, lowerT, upperT, eventT⟩ := none
        let events := times.filter (fun s => a ≤ s)
        have memberT : t ∈ events := Finset.mem_filter.mpr ⟨finite.mem_toFinset.mpr eventT, lowerT⟩
        have nonempty : events.Nonempty := ⟨t, memberT⟩
        let c := events.min' nonempty
        have member := Finset.mem_filter.mp (events.min'_mem nonempty)
        have event : Boltzmann.HardSphere.CollisionAt ε certificate.trajectory c :=
          finite.mem_toFinset.mp member.1
        have least (s : ℝ≥0) (lower : a ≤ s)
            (collision : Boltzmann.HardSphere.CollisionAt ε certificate.trajectory s) : c ≤ s :=
          events.min'_le s (Finset.mem_filter.mpr ⟨finite.mem_toFinset.mpr collision, lower⟩)
        have ac : a < c := lt_of_le_of_ne member.2 (fun equal => noStart (equal ▸ event))
        have cb : c < b := lt_of_le_of_ne ((events.min'_le t memberT).trans upperT)
          (fun equal => rightFree (equal ▸ event))
        obtain ⟨r, cr, rightGap⟩ := certificate.admissible.exists_collisionFree_right_interval event
        obtain ⟨s, cs, upperS⟩ := exists_between (lt_min cr cb)
        have sr : s < r := upperS.trans_le (min_le_left r b)
        have sb : s < b := upperS.trans_le (min_le_right r b)
        have as : a ≤ s := (ac.trans cs).le
        have noBefore (u : ℝ≥0) (lower : a ≤ u) (upper : u < c) :
            ¬ Boltzmann.HardSphere.CollisionAt ε certificate.trajectory u :=
          fun collision => (not_lt_of_ge (least u lower collision)) upper
        have leftGap : CollisionFreeInterval ε certificate.trajectory a c :=
          ⟨ac, Set.disjoint_left.mpr (fun u hu collision => noBefore u hu.1.le hu.2 collision)⟩
        have gap : CollisionFreeInterval ε certificate.trajectory c s :=
          ⟨cs, Set.disjoint_left.mpr (fun u hu collision =>
            rightGap u ⟨hu.1, hu.2.le.trans sr.le⟩ collision)⟩
        have noS : ¬ Boltzmann.HardSphere.CollisionAt ε certificate.trajectory s :=
          rightGap s ⟨cs, sr.le⟩
        obtain ⟨p, ω, selected⟩ := event.exists_alexanderBackwardPair
        have past := actual.extendObservation ac.le noBefore
        have updated : ActualBackwardCollisionWord ε certificate.trajectory s (p :: word) :=
          .cons p ω gap selected past
        have headDomain := certificate.truncated_mem_oneCollisionDomain_of_isolated_collision actual
          leftGap gap noStart noS p selected (unique c)
        have subset : times.filter (fun u => s ≤ u) ⊆ events := by
          intro u hu
          obtain ⟨inTimes, lower⟩ := Finset.mem_filter.mp hu
          exact Finset.mem_filter.mpr ⟨inTimes, as.trans lower⟩
        have strict : times.filter (fun u => s ≤ u) ⊂ events := by
          apply Finset.ssubset_iff_subset_ne.mpr
          refine ⟨subset, ?_⟩
          intro same
          have later : c ∈ times.filter (fun u => s ≤ u) := same.symm ▸ events.min'_mem nonempty
          exact (not_le_of_gt cs) (Finset.mem_filter.mp later).2
        have decreased := Finset.card_lt_card strict
        obtain ⟨blocks, duration, domain⟩ := ih _ (decreased.trans_le bound) s (p :: word)
          le_rfl sb.le updated noS
        refine ⟨.oneCollision (s - a) p :: blocks, ?_, ?_, ?_⟩
        · simp only [alexanderTruncatedChronologyDuration, AlexanderTruncatedChronologyBlock.duration, duration]
          rw [add_comm]
          exact tsub_add_tsub_cancel sb.le as
        · simpa only [AlexanderTruncatedChronologyBlock.domain, NNReal.coe_sub as] using headDomain
        · change oneCollisionBranch ε ((s - a : ℝ≥0) : ℝ) p.1.1 p.1.2 (certificate.trajectory a) ∈
            alexanderTruncatedChronologyDomain ε Λ Γ blocks (p :: word)
          rw [NNReal.coe_sub as, oneCollisionBranch_eq_actual_of_isolated_collision certificate.diameter_positive
            certificate.admissible certificate.freeFlightTrajectory leftGap gap noStart selected]
          exact domain

end Boltzmann.HardSphere
