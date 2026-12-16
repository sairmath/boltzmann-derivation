module

public import Boltzmann.HardSphere.AlexanderPrescribedWordParse
public import Boltzmann.HardSphere.AlexanderTruncatedHistoryGate
public import Boltzmann.HardSphere.AlexanderBackwardWordExistence
public import Boltzmann.HardSphere.AlexanderModifiedCollisionCrossing

/-!
# Prescribed parsing on actual incoming histories

The complete strictly incoming collision word is realized by the history
itself; changing its admissible future cannot change that word. Parsing it
from the empty atom subset and testing the next fresh atom defines a total
unordered-pair governing rule without a reduction oracle.

For every actual physical certificate for THIS constructed rule, every
finite subset of collision times injects into a parsed event word. Thus
global finiteness and the source atom bound follow without an exceptional
initial-state, collision-finiteness or reduction-soundness premise.

Identifying this rule with the printed layered C-reduction definition is
still separate. In particular this module neither asserts equality with
the current zero-layer oracle nor silently repairs that oracle.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Classical

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Set
open scoped NNReal

/-- Accept exactly a completely parsed incoming history followed by a
fresh source atom incident to the actual unordered physical pair. -/
def AlexanderPrescribedHistoryGate {d : ℕ} {ε : ℝ} {T : ℝ≥0}
    (data : MoleculeData) (labels : NormalizedLineLabeling data.incidence)
    (history : AdmissibleHistory d data.incidence.lineCount ε T)
    (pair : DistinctParticlePair data.incidence.lineCount) : Prop :=
  ∃ word completed,
    AlexanderHistoryRealizesWord history word ∧
    AlexanderPrescribedWordParse data labels word completed ∧
    MoleculePrescribedGate data labels completed pair

/-- The total incoming-history Boolean has no chosen future, layered
prefix oracle or supplied atom-count certificate. -/
def alexanderPrescribedHistoryGoverningProperty {d : ℕ} {ε : ℝ}
    (data : MoleculeData) (labels : NormalizedLineLabeling data.incidence) :
    ModifiedGoverningProperty d data.incidence.lineCount ε :=
  fun _ history pair => decide (AlexanderPrescribedHistoryGate data labels history pair)

/-- On a realized incoming word the Boolean is exactly its recursive
source-atom parse followed by the literal next-atom test. -/
theorem alexanderPrescribedHistoryGoverningProperty_eq_true_iff
    {d : ℕ} {ε : ℝ} {T : ℝ≥0}
    (data : MoleculeData) (labels : NormalizedLineLabeling data.incidence)
    {γ : RawTrajectory d data.incidence.lineCount}
    (admissible : AdmissibleTrajectory ε γ)
    {word : List (AlexanderBackwardPair data.incidence.lineCount)}
    (actual : ActualBackwardCollisionWord ε γ T word)
    (pair : DistinctParticlePair data.incidence.lineCount) :
    alexanderPrescribedHistoryGoverningProperty data labels T
        (admissibleHistoryOfTrajectory γ admissible T) pair = true ↔
      ∃ completed, AlexanderPrescribedWordParse data labels word completed ∧
        MoleculePrescribedGate data labels completed pair := by
  change decide (AlexanderPrescribedHistoryGate data labels
    (admissibleHistoryOfTrajectory γ admissible T) pair) = true ↔ _
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨other, completed, history, parsed, enabled⟩
    have same := actual.unique ((alexanderHistoryRealizesWord_iff admissible T other).mp history)
    exact ⟨completed, same.symm ▸ parsed, enabled⟩
  · rintro ⟨completed, parsed, enabled⟩
    exact ⟨word, completed, (alexanderHistoryRealizesWord_iff admissible T word).mpr actual,
      parsed, enabled⟩

/-- Every finite subset of actual collision times injects into positions
of a genuinely realized parsed word, hence is bounded by ambient atoms. -/
theorem ModifiedDynamicsCertificate.parsedPrescribedFiniteSubset_collisionCount_le
    {d : ℕ} {ε : ℝ} {data : MoleculeData}
    {labels : NormalizedLineLabeling data.incidence}
    {Z : Boltzmann.Configuration d data.incidence.lineCount}
    (certificate : ModifiedDynamicsCertificate ε
      (alexanderPrescribedHistoryGoverningProperty data labels) Z)
    (s : Finset ℝ≥0)
    (subset : (s : Set ℝ≥0) ⊆ collisionTimes ε certificate.trajectory) :
    s.card ≤ data.incidence.atomNumber := by
  by_cases nonempty : s.Nonempty
  · let a := s.max' nonempty
    have event : Boltzmann.HardSphere.CollisionAt ε certificate.trajectory a :=
      subset (s.max'_mem nonempty)
    obtain ⟨pair, normal, collision⟩ := event.exists_alexanderBackwardPair
    have allowed := ((certificate.exists_collisionAtPair_iff a (ne_of_lt pair.2)).mp
      ⟨normal, collision⟩).2
    change decide (AlexanderPrescribedHistoryGate data labels (certificate.history a)
      (distinctParticlePair pair.1.1 pair.1.2 (ne_of_lt pair.2))) = true at allowed
    obtain ⟨word, completed, history, parsed, atom, enabled, incident⟩ :=
      of_decide_eq_true allowed
    have actual := (alexanderHistoryRealizesWord_iff certificate.admissible a word).mp history
    have wholeParse : AlexanderPrescribedWordParse data labels (pair :: word)
        (insert atom completed) := ⟨completed, atom, parsed, enabled, incident, rfl⟩
    obtain ⟨b, order, after⟩ := certificate.admissible.exists_collisionFree_right_interval event
    have whole : ActualBackwardCollisionWord ε certificate.trajectory b (pair :: word) :=
      .cons pair normal
        ⟨order, Set.disjoint_left.mpr (fun t ht hit => after t ⟨ht.1, ht.2.le⟩ hit)⟩
        collision actual
    obtain ⟨events, _physical⟩ := whole.exists_eventEquiv
    let embed : s → AlexanderCollisionWordEdge (pair :: word) := fun t =>
      events.symm ⟨t.1, subset t.2, (s.le_max' t.1 t.2).trans_lt order⟩
    have injective : Function.Injective embed := by
      intro t u same
      have equalEvents := events.symm.injective same
      have equalTimes := congrArg Subtype.val equalEvents
      exact Subtype.ext equalTimes
    calc
      s.card = Fintype.card s := (Fintype.card_coe s).symm
      _ ≤ Fintype.card (AlexanderCollisionWordEdge (pair :: word)) :=
        Fintype.card_le_of_injective embed injective
      _ = (pair :: word).length := card_alexanderCollisionWordEdge _
      _ ≤ data.incidence.atomNumber := wholeParse.length_le_atomNumber
  · simp only [Finset.not_nonempty_iff_eq_empty.mp nonempty, Finset.card_empty, Nat.zero_le]

/-- The actual global collision carrier for the constructed parse rule is
finite and bounded by source atoms. Existence of a physical certificate on
singular initial states is not claimed. -/
theorem ModifiedDynamicsCertificate.parsedPrescribedCollisionCount_le_without_exceptionalPremise
    {d : ℕ} {ε : ℝ} {data : MoleculeData}
    {labels : NormalizedLineLabeling data.incidence}
    {Z : Boltzmann.Configuration d data.incidence.lineCount}
    (certificate : ModifiedDynamicsCertificate ε
      (alexanderPrescribedHistoryGoverningProperty data labels) Z) :
    (collisionTimes ε certificate.trajectory).Finite ∧
      (collisionTimes ε certificate.trajectory).ncard ≤ data.incidence.atomNumber := by
  have finite : (collisionTimes ε certificate.trajectory).Finite := by
    by_contra infinite
    obtain ⟨s, subset, card⟩ :=
      Set.Infinite.exists_subset_card_eq infinite (data.incidence.atomNumber + 1)
    have bound := certificate.parsedPrescribedFiniteSubset_collisionCount_le s subset
    omega
  refine ⟨finite, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ finite]
  exact certificate.parsedPrescribedFiniteSubset_collisionCount_le finite.toFinset
    (fun _ ht => finite.mem_toFinset.mp ht)

end Boltzmann.HardSphere
