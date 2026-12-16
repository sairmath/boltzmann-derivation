module

public import Boltzmann.HardSphere.AlexanderIncomingClosedCut

/-!
# Exact incoming words and governing predicates at an earlier closed cut

Observation time may change only after proving equality of the ACTUAL strict
event carriers. The same physical chronological word then works, preserving
all pair/normal witnesses. Both concrete governing Booleans consequently
agree for every unordered particle pair. No comparison identifies an incoming
history with a later history which has already included its terminal event.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set Boltzmann.Molecule
open scoped NNReal

/-- The same literal event word works at another observation when
the actual strict incoming event carriers agree. Physical event witnesses
and their chronological order are unchanged; no count comparison is used. -/
theorem ActualBackwardCollisionWord.of_incomingEvent_iff
    {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N} {T S : ℝ≥0}
    {word : List (AlexanderBackwardPair N)}
    (actual : ActualBackwardCollisionWord ε γ T word)
    (same : ∀ t : ℝ≥0, CollisionAt ε γ t → (t < T ↔ t < S)) :
    ActualBackwardCollisionWord ε γ S word := by
  cases actual with
  | nil none =>
      exact .nil (fun t before collision => none t ((same t collision).mpr before) collision)
  | @cons T a word pair normal gap collision earlier =>
      have event : CollisionAt ε γ a := ⟨_, _, _, collision⟩
      refine .cons pair normal ⟨(same a event).mp gap.1, ?_⟩ collision earlier
      apply Set.disjoint_left.mpr
      intro t between actualEvent
      exact Set.disjoint_left.mp gap.2 ⟨between.1, (same t actualEvent).mpr between.2⟩ actualEvent

/-- At a collision-free earlier closed cut, the same incoming word
works at the cut itself. A terminal collision at the ORIGINAL observation
remains excluded; the cut's closed and strict carriers agree by proof. -/
theorem ActualBackwardCollisionWord.at_incomingClosedCut
    {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N} {T U : ℝ≥0}
    {word : List (AlexanderBackwardPair N)}
    (actual : ActualBackwardCollisionWord ε γ T word)
    (free : ¬ CollisionAt ε γ U)
    (exactLaw : ∀ t : ℝ≥0, CollisionAt ε γ t → (t < T ↔ t ≤ U)) :
    ActualBackwardCollisionWord ε γ U word := by
  apply actual.of_incomingEvent_iff
  intro t collision
  exact (exactLaw t collision).trans
    ⟨fun within => lt_of_le_of_ne within (fun equal => free (equal ▸ collision)), le_of_lt⟩

/-- All unordered-pair truncation decisions agree at the earlier
cut and the original incoming observation, using the SAME physical word.
This is equality of the actual total Boolean gates, not just component sizes. -/
theorem alexanderTruncatedHistoryGoverningProperty_eq_at_incomingClosedCut
    {d N Λ Γ : ℕ} {ε : ℝ} {γ : RawTrajectory d N} {T U : ℝ≥0}
    (admissible : AdmissibleTrajectory ε γ) {word : List (AlexanderBackwardPair N)}
    (actual : ActualBackwardCollisionWord ε γ T word)
    (free : ¬ CollisionAt ε γ U)
    (exactLaw : ∀ t : ℝ≥0, CollisionAt ε γ t → (t < T ↔ t ≤ U))
    (pair : DistinctParticlePair N) :
    alexanderTruncatedHistoryGoverningProperty Λ Γ U (admissibleHistoryOfTrajectory γ admissible U) pair =
      alexanderTruncatedHistoryGoverningProperty Λ Γ T (admissibleHistoryOfTrajectory γ admissible T) pair := by
  rcases pair with ⟨rawPair, distinct⟩
  induction rawPair using Sym2.inductionOn with
  | _ first second =>
      have different : first ≠ second := by simpa only [Sym2.mk_isDiag_iff] using distinct
      apply Bool.eq_iff_iff.mpr
      exact (alexanderTruncatedHistoryGoverningProperty_eq_true_iff admissible
        (actual.at_incomingClosedCut free exactLaw) first second different).trans
        (alexanderTruncatedHistoryGoverningProperty_eq_true_iff admissible actual first second different).symm

/-- The prescribed fresh-atom gate also agrees for every unordered
pair. The same literal word is parsed, so neither atom labels nor its
completed subset are replaced by an equinumerous surrogate. -/
theorem alexanderPrescribedHistoryGoverningProperty_eq_at_incomingClosedCut
    {d : ℕ} {ε : ℝ} (data : MoleculeData) (labels : NormalizedLineLabeling data.incidence)
    {γ : RawTrajectory d data.incidence.lineCount} {T U : ℝ≥0}
    (admissible : AdmissibleTrajectory ε γ)
    {word : List (AlexanderBackwardPair data.incidence.lineCount)}
    (actual : ActualBackwardCollisionWord ε γ T word)
    (free : ¬ CollisionAt ε γ U)
    (exactLaw : ∀ t : ℝ≥0, CollisionAt ε γ t → (t < T ↔ t ≤ U))
    (pair : DistinctParticlePair data.incidence.lineCount) :
    alexanderPrescribedHistoryGoverningProperty data labels U (admissibleHistoryOfTrajectory γ admissible U) pair =
      alexanderPrescribedHistoryGoverningProperty data labels T (admissibleHistoryOfTrajectory γ admissible T) pair := by
  apply Bool.eq_iff_iff.mpr
  exact (alexanderPrescribedHistoryGoverningProperty_eq_true_iff data labels admissible
    (actual.at_incomingClosedCut free exactLaw) pair).trans
    (alexanderPrescribedHistoryGoverningProperty_eq_true_iff data labels admissible actual pair).symm

/-- Every concrete truncated certificate constructs a collision-free
earlier cut with exactly the same strict history decisions, uniformly in the
unordered queried pair. No finite carrier or event-law premise is needed. -/
theorem ModifiedDynamicsCertificate.truncated_exists_incomingGateClosedCut
    {d N Λ Γ : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (certificate : ModifiedDynamicsCertificate ε (alexanderTruncatedHistoryGoverningProperty Λ Γ) Z)
    (particleCap : 1 ≤ Λ) {T lower : ℝ≥0} (before : lower < T) :
    ∃ U : ℝ≥0, lower < U ∧ U < T ∧ ¬ Boltzmann.HardSphere.CollisionAt ε certificate.trajectory U ∧
      (∀ t : ℝ≥0, Boltzmann.HardSphere.CollisionAt ε certificate.trajectory t → (t < T ↔ t ≤ U)) ∧
      ∀ pair : DistinctParticlePair N,
        alexanderTruncatedHistoryGoverningProperty Λ Γ U (certificate.history U) pair =
          alexanderTruncatedHistoryGoverningProperty Λ Γ T (certificate.history T) pair := by
  obtain ⟨U, after, earlier, free, exactLaw⟩ :=
    certificate.truncated_exists_incomingClosedCut particleCap before
  obtain ⟨word, actual, _invariant, _bound⟩ := certificate.exists_truncatedWord_with_cluster_bounds particleCap T
  exact ⟨U, after, earlier, free, exactLaw,
    fun pair => alexanderTruncatedHistoryGoverningProperty_eq_at_incomingClosedCut
      certificate.admissible actual free exactLaw pair⟩

end Boltzmann.HardSphere
