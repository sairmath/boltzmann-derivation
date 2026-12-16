module

public import Boltzmann.HardSphere.AlexanderTruncatedHistoryGate

/-!
# The computed truncation rule is constant on a free-flight history window

The past word is retained when the observation advances. The no-event test
includes the old observation and excludes the new one, exactly matching
incoming values. This is not a restart that erases the past, and does not
assert a semigroup for truncated dynamics.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set
open scoped NNReal

/-- Advancing the incoming observation through an event-free half-open
window preserves the same exact word and all earlier physical witnesses. -/
theorem ActualBackwardCollisionWord.extendObservation {d N : ℕ} {ε : ℝ}
    {γ : RawTrajectory d N} {T S : ℝ≥0} {word : List (AlexanderBackwardPair N)}
    (actual : ActualBackwardCollisionWord ε γ T word) (order : T ≤ S)
    (none : ∀ t, T ≤ t → t < S → ¬ CollisionAt ε γ t) :
    ActualBackwardCollisionWord ε γ S word := by
  cases actual with
  | nil before =>
      apply ActualBackwardCollisionWord.nil
      intro t ht collision
      by_cases earlier : t < T
      · exact before t earlier collision
      · exact none t (le_of_not_gt earlier) ht collision
  | @cons T a word p ω gap collision earlier =>
      refine .cons p ω ⟨gap.1.trans_le order, ?_⟩ collision earlier
      apply Set.disjoint_left.mpr
      intro t ht event
      by_cases prior : t < T
      · exact Set.disjoint_left.mp gap.2 ⟨ht.1, prior⟩ event
      · exact none t (le_of_not_gt prior) ht.2 event

/-- The history gate stays fixed along a flight while retaining the full
earlier collision history. Both endpoint conventions remain explicit. -/
theorem alexanderTruncatedHistoryGoverningProperty_on_noCollisionWindow
    {d N Λ Γ : ℕ} {ε : ℝ} {γ : RawTrajectory d N} {T S : ℝ≥0}
    (admissible : AdmissibleTrajectory ε γ) {word : List (AlexanderBackwardPair N)}
    (actual : ActualBackwardCollisionWord ε γ T word) (order : T ≤ S)
    (none : ∀ t, T ≤ t → t < S → ¬ CollisionAt ε γ t)
    (a b : Fin N) (different : a ≠ b) :
    alexanderTruncatedHistoryGoverningProperty Λ Γ S
        (admissibleHistoryOfTrajectory γ admissible S) (distinctParticlePair a b different) = true ↔
      alexanderTruncatedHistoryGoverningProperty Λ Γ T
        (admissibleHistoryOfTrajectory γ admissible T) (distinctParticlePair a b different) = true :=
  (alexanderTruncatedHistoryGoverningProperty_eq_true_iff admissible
    (actual.extendObservation order none) a b different).trans
    (alexanderTruncatedHistoryGoverningProperty_eq_true_iff admissible actual a b different).symm

end Boltzmann.HardSphere
