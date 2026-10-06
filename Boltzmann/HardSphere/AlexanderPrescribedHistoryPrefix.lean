module

public import Boltzmann.HardSphere.AlexanderPrescribedHistoryGate

/-!
# Constructing every actual prefix parse for the concrete history rule

The latest actual collision was enabled by the exact history-dependent
rule, so its complete older source parse and fresh source atom are actual
governing-law consequences. Physical word uniqueness identifies that older
word with the real tail. No arbitrary-history parse is assumed.

The proved global finite collision carrier then supplies a completely
parsed actual word at EVERY incoming observation, including zero. This
is for the concrete oracle-free parse rule; equality with the printed
layered reduction rule remains a distinct, unproved semantic comparison.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Set
open scoped NNReal

/-- Every actual word of the concrete prescribed history dynamics has
a complete literal source parse, by its actual last enabled collision. -/
theorem ModifiedDynamicsCertificate.parsedPrescribed_exists_parse_of_actualWord
    {d : ℕ} {ε : ℝ} {data : MoleculeData}
    {labels : NormalizedLineLabeling data.incidence}
    {Z : Boltzmann.Configuration d data.incidence.lineCount}
    (certificate : ModifiedDynamicsCertificate ε
      (alexanderPrescribedHistoryGoverningProperty data labels) Z)
    {T : ℝ≥0} {word : List (AlexanderBackwardPair data.incidence.lineCount)}
    (actual : ActualBackwardCollisionWord ε certificate.trajectory T word) :
    ∃ completed, AlexanderPrescribedWordParse data labels word completed := by
  cases actual with
  | nil => exact ⟨∅, rfl⟩
  | @cons T a word pair normal gap collision earlier =>
      have allowed := ((certificate.exists_collisionAtPair_iff a (ne_of_lt pair.2)).mp
        ⟨normal, collision⟩).2
      change decide (AlexanderPrescribedHistoryGate data labels (certificate.history a)
        (distinctParticlePair pair.1.1 pair.1.2 (ne_of_lt pair.2))) = true at allowed
      obtain ⟨olderWord, completed, history, parsed, atom, enabled, incident⟩ :=
        of_decide_eq_true allowed
      have same := earlier.unique
        ((alexanderHistoryRealizesWord_iff certificate.admissible a olderWord).mp history)
      exact ⟨insert atom completed, completed, atom, same.symm ▸ parsed, enabled, incident, rfl⟩

/-- At every observation, the genuine certificate itself supplies both
the actual finite collision word and its complete retained-atom parse.
Neither word finiteness nor parse existence is an additional premise. -/
theorem ModifiedDynamicsCertificate.parsedPrescribed_exists_actualPrefix
    {d : ℕ} {ε : ℝ} {data : MoleculeData}
    {labels : NormalizedLineLabeling data.incidence}
    {Z : Boltzmann.Configuration d data.incidence.lineCount}
    (certificate : ModifiedDynamicsCertificate ε
      (alexanderPrescribedHistoryGoverningProperty data labels) Z) (T : ℝ≥0) :
    ∃ (word : List (AlexanderBackwardPair data.incidence.lineCount)) (completed : AtomSubmolecule data),
      ActualBackwardCollisionWord ε certificate.trajectory T word ∧
      AlexanderPrescribedWordParse data labels word completed := by
  have finite := certificate.parsedPrescribedCollisionCount_le_without_exceptionalPremise.1
  obtain ⟨word, actual, _length⟩ :=
    exists_actualBackwardCollisionWord_of_finite T (finite.inter_of_left (Iio T))
  obtain ⟨completed, parsed⟩ := certificate.parsedPrescribed_exists_parse_of_actualWord actual
  exact ⟨word, completed, actual, parsed⟩

end Boltzmann.HardSphere
