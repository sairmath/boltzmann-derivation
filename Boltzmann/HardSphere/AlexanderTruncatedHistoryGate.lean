module

public import Boltzmann.HardSphere.AlexanderHistoryCollisionWord

/-!
# A history-local truncation gate constructed from actual collisions

There is no molecule-reduction oracle in this construction. A history admits
a finite word when an admissible extension realizes that word strictly before
the incoming terminal time. Germ transport and chronological uniqueness prove
that the choice of extension and word has no effect. Infinite-event histories
have no such word and the total Boolean gate is false there; finite regular
physical histories satisfy the exact two computed component inequalities.

The size is explicitly the particle count in Proposition 4.5(5). Identifying
these computed components with a layered C-molecule remains a separate
geometric theorem. In particular this definition does not inhabit the refuted
zero-layer oracle or assert equality with the printed atom-count variant.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Classical

namespace Boltzmann.HardSphere

open scoped NNReal

/-- The history, not a chosen future, realizes the exact finite incoming word. -/
def AlexanderHistoryRealizesWord {d N : ℕ} {ε : ℝ} {T : ℝ≥0}
    (history : AdmissibleHistory d N ε T) (word : List (AlexanderBackwardPair N)) : Prop :=
  ∃ γ : RawTrajectory d N, AdmissibleTrajectory ε γ ∧
    restrictTrajectory γ T = history.1 ∧ ActualBackwardCollisionWord ε γ T word

/-- At a given physical prefix the existential definition is exactly actual
word realization for that trajectory, with no future-extension premise. -/
theorem alexanderHistoryRealizesWord_iff {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N}
    (admissible : AdmissibleTrajectory ε γ) (T : ℝ≥0) (word : List (AlexanderBackwardPair N)) :
    AlexanderHistoryRealizesWord (admissibleHistoryOfTrajectory γ admissible T) word ↔
      ActualBackwardCollisionWord ε γ T word := by
  constructor
  · rintro ⟨δ, _admissible, same, actual⟩
    exact actual.of_prefixEquivalent same
  · intro actual
    exact ⟨γ, admissible, rfl, actual⟩

/-- One closed incoming history has at most one canonical collision word. -/
theorem AlexanderHistoryRealizesWord.unique {d N : ℕ} {ε : ℝ} {T : ℝ≥0}
    {history : AdmissibleHistory d N ε T} {word other : List (AlexanderBackwardPair N)}
    (first : AlexanderHistoryRealizesWord history word)
    (second : AlexanderHistoryRealizesWord history other) : word = other := by
  obtain ⟨γ, _hγ, firstHistory, firstActual⟩ := first
  obtain ⟨δ, _hδ, secondHistory, secondActual⟩ := second
  exact firstActual.unique (secondActual.of_prefixEquivalent (secondHistory.trans firstHistory.symm))

/-- Ordered presentation of the computed physical-history truncation gate. -/
def AlexanderTruncatedOrderedHistoryGate {d N : ℕ} {ε : ℝ} {T : ℝ≥0}
    (Λ Γ : ℕ) (history : AdmissibleHistory d N ε T) (a b : Fin N) : Prop :=
  ∃ word : List (AlexanderBackwardPair N), AlexanderHistoryRealizesWord history word ∧
    AlexanderTruncatedGraphGate (alexanderCollisionWordGraph word) Λ Γ a b

/-- Exchanging the two physical labels leaves the history gate unchanged. -/
theorem alexanderTruncatedOrderedHistoryGate_comm {d N : ℕ} {ε : ℝ} {T : ℝ≥0}
    (Λ Γ : ℕ) (history : AdmissibleHistory d N ε T) (a b : Fin N) :
    AlexanderTruncatedOrderedHistoryGate Λ Γ history a b ↔
      AlexanderTruncatedOrderedHistoryGate Λ Γ history b a := by
  unfold AlexanderTruncatedOrderedHistoryGate
  exact exists_congr fun word => and_congr_right fun _ =>
    alexanderTruncatedGraphGate_comm _ Λ Γ a b

/-- An unordered-pair governing Boolean derived from actual prefix events.
It is defined for all admissible histories and contains no external oracle. -/
def alexanderTruncatedHistoryGoverningProperty {d N : ℕ} {ε : ℝ} (Λ Γ : ℕ) :
    ModifiedGoverningProperty d N ε :=
  fun _ history pair => decide (Sym2.lift
    ⟨fun a b => AlexanderTruncatedOrderedHistoryGate Λ Γ history a b,
      fun a b => propext (alexanderTruncatedOrderedHistoryGate_comm Λ Γ history a b)⟩ pair.1)

/-- On a realized physical word the new Boolean is exactly the source's
two numerical branches, without an extra soundness assumption. -/
theorem alexanderTruncatedHistoryGoverningProperty_eq_true_iff
    {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N} {T : ℝ≥0} {Λ Γ : ℕ}
    (admissible : AdmissibleTrajectory ε γ) {word : List (AlexanderBackwardPair N)}
    (actual : ActualBackwardCollisionWord ε γ T word) (a b : Fin N) (different : a ≠ b) :
    alexanderTruncatedHistoryGoverningProperty Λ Γ T
        (admissibleHistoryOfTrajectory γ admissible T) (distinctParticlePair a b different) = true ↔
      AlexanderTruncatedGraphGate (alexanderCollisionWordGraph word) Λ Γ a b := by
  change decide (AlexanderTruncatedOrderedHistoryGate Λ Γ
    (admissibleHistoryOfTrajectory γ admissible T) a b) = true ↔ _
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨other, history, gate⟩
    have equal := actual.unique ((alexanderHistoryRealizesWord_iff admissible T other).mp history)
    rwa [← equal] at gate
  · intro gate
    exact ⟨word, (alexanderHistoryRealizesWord_iff admissible T word).mpr actual, gate⟩

/-- Every actual finite word of a certificate for the constructed gate
passes all of the truncation tests. No cluster invariant is a premise. -/
theorem ModifiedDynamicsCertificate.truncatedCollisionWord
    {d N Λ Γ : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (certificate : ModifiedDynamicsCertificate ε (alexanderTruncatedHistoryGoverningProperty Λ Γ) Z)
    {T : ℝ≥0} {word : List (AlexanderBackwardPair N)}
    (actual : ActualBackwardCollisionWord ε certificate.trajectory T word) :
    AlexanderTruncatedCollisionWord Λ Γ word := by
  induction actual with
  | nil => trivial
  | @cons T a word p ω gap collision earlier ih =>
      refine ⟨ih, ?_⟩
      have enabled := ((certificate.exists_collisionAtPair_iff a (ne_of_lt p.2)).mp ⟨ω, collision⟩).2
      exact (alexanderTruncatedHistoryGoverningProperty_eq_true_iff
        certificate.admissible earlier p.1.1 p.1.2 (ne_of_lt p.2)).mp enabled

end Boltzmann.HardSphere
