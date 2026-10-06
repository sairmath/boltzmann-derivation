module

public import Boltzmann.HardSphere.AlexanderTruncatedChronologyRecognition
public import Boltzmann.HardSphere.AlexanderTruncatedUnconditionalBound

/-!
# Geometric truncated flight tests recognize the same physical trajectory

The least-event argument starts at an arbitrary absolute clock and keeps
its actual earlier word. Global finiteness is the theorem for the concrete
rule, not a caller-supplied premise. No history-erasing restart is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set
open scoped NNReal

/-- Exclusion along the candidate flight rules out actual events before
the terminal observation. The finite event carrier is proved from the
truncation rule, and the alleged earliest event retains the earlier word. -/
theorem ModifiedDynamicsCertificate.truncated_noCollision_before_of_noEnabled_before
    {d N Λ Γ : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (certificate : ModifiedDynamicsCertificate ε (alexanderTruncatedHistoryGoverningProperty Λ Γ) Z)
    (hΛ : 1 ≤ Λ) {a b : ℝ≥0} {word : List (AlexanderBackwardPair N)}
    (actual : ActualBackwardCollisionWord ε certificate.trajectory a word)
    (excluded : ∀ t : ℝ≥0, a ≤ t → t < b →
      configurationFreeTransport ((t : ℝ) - (a : ℝ)) (certificate.trajectory a) ∉
        alexanderTruncatedEnabledContactLocus ε Λ Γ word) :
    ∀ t : ℝ≥0, a ≤ t → t < b → ¬ Boltzmann.HardSphere.CollisionAt ε certificate.trajectory t := by
  classical
  intro t lower before collision
  have finite := (certificate.truncatedCollisionCount_le_without_exceptionalPremise hΛ).1
  let events := finite.toFinset.filter (fun u => a ≤ u)
  have memberT : t ∈ events := Finset.mem_filter.mpr ⟨finite.mem_toFinset.mpr collision, lower⟩
  have nonempty : events.Nonempty := ⟨t, memberT⟩
  let c := events.min' nonempty
  have member := Finset.mem_filter.mp (events.min'_mem nonempty)
  have event : Boltzmann.HardSphere.CollisionAt ε certificate.trajectory c :=
    finite.mem_toFinset.mp member.1
  have earliest : ∀ u, a ≤ u → u < c →
      ¬ Boltzmann.HardSphere.CollisionAt ε certificate.trajectory u := by
    intro u ha hc eventU
    exact (not_lt_of_ge (events.min'_le u
      (Finset.mem_filter.mpr ⟨finite.mem_toFinset.mpr eventU, ha⟩))) hc
  have phase := forwardFreeTransport_eq_of_noCollisionWindow certificate.admissible
    certificate.freeFlightTrajectory member.2 earliest
  have past := actual.extendObservation member.2 earliest
  have enabled := (certificate.truncatedCollisionAt_iff_mem_enabledContactLocus past).mp event
  rw [phase] at enabled
  exact excluded c member.2 ((events.min'_le t memberT).trans_lt before) enabled

/-- The candidate flight is the actual incoming state through the entire
window, including a possible collision at its right endpoint. -/
theorem ModifiedDynamicsCertificate.truncated_eq_freeTransport_of_noEnabled_before
    {d N Λ Γ : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (certificate : ModifiedDynamicsCertificate ε (alexanderTruncatedHistoryGoverningProperty Λ Γ) Z)
    (hΛ : 1 ≤ Λ) {a b : ℝ≥0} {word : List (AlexanderBackwardPair N)}
    (actual : ActualBackwardCollisionWord ε certificate.trajectory a word)
    (excluded : ∀ t : ℝ≥0, a ≤ t → t < b →
      configurationFreeTransport ((t : ℝ) - (a : ℝ)) (certificate.trajectory a) ∉
        alexanderTruncatedEnabledContactLocus ε Λ Γ word) :
    ∀ t : ℝ≥0, a ≤ t → t ≤ b → certificate.trajectory t =
      configurationFreeTransport ((t : ℝ) - (a : ℝ)) (certificate.trajectory a) := by
  intro t lower upper
  exact forwardFreeTransport_eq_of_noCollisionWindow certificate.admissible
    certificate.freeFlightTrajectory lower (fun u ha ht =>
      certificate.truncated_noCollision_before_of_noEnabled_before hΛ actual excluded
        u ha (ht.trans_le upper))

/-- Membership of the open compact flight source derives absence of
actual events, the unchanged full history word and the actual endpoint
formula. None of these conclusions is supplied as a branch premise. -/
theorem ModifiedDynamicsCertificate.truncated_freeFlightDomain_recognizes_window
    {d N Λ Γ : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (certificate : ModifiedDynamicsCertificate ε (alexanderTruncatedHistoryGoverningProperty Λ Γ) Z)
    (hΛ : 1 ≤ Λ) {a b : ℝ≥0} {word : List (AlexanderBackwardPair N)}
    (actual : ActualBackwardCollisionWord ε certificate.trajectory a word) (order : a ≤ b)
    (domain : certificate.trajectory a ∈ alexanderTruncatedFreeFlightDomain ε Λ Γ word (b - a)) :
    (∀ t : ℝ≥0, a ≤ t → t ≤ b → ¬ Boltzmann.HardSphere.CollisionAt ε certificate.trajectory t) ∧
      ActualBackwardCollisionWord ε certificate.trajectory b word ∧
        certificate.trajectory b =
          configurationFreeTransport ((b : ℝ) - (a : ℝ)) (certificate.trajectory a) := by
  have excluded (t : ℝ≥0) (lower : a ≤ t) (upper : t ≤ b) :
      configurationFreeTransport ((t : ℝ) - (a : ℝ)) (certificate.trajectory a) ∉
        alexanderTruncatedEnabledContactLocus ε Λ Γ word := by
    apply domain
    refine ⟨sub_nonneg.mpr (show (a : ℝ) ≤ (t : ℝ) from lower), ?_⟩
    rw [NNReal.coe_sub order]
    exact sub_le_sub_right (show (t : ℝ) ≤ (b : ℝ) from upper) _
  have before := certificate.truncated_noCollision_before_of_noEnabled_before hΛ actual
    (fun t ha hb => excluded t ha hb.le)
  have past := actual.extendObservation order before
  have phase := forwardFreeTransport_eq_of_noCollisionWindow certificate.admissible
    certificate.freeFlightTrajectory order before
  refine ⟨?_, past, phase⟩
  intro t lower upper event
  rcases lt_or_eq_of_le upper with strictlyBefore | rfl
  · exact before t lower strictlyBefore event
  · have enabled := (certificate.truncatedCollisionAt_iff_mem_enabledContactLocus past).mp event
    rw [phase] at enabled
    exact excluded t order le_rfl enabled

end Boltzmann.HardSphere
