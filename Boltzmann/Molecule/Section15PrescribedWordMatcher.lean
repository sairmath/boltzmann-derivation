module

public import Boltzmann.Molecule.EnabledNextCollisionAtomUnique

/-!
# Deterministic consumption of the original physical collision word

Source: arXiv:2408.07818v3, Definition 3.17, printed page 30.
Each input is the SAME unordered physical pair, with the exact original
descendant gate and normalized line labeling. A step inserts the unique
enabled intersecting C-atom, or fails. The whole word is processed in its
original order; acceptance is proved where used, not assumed globally.

This is the unlayered combinatorial part of the printed rule. It neither
uses nor changes the legacy zeroLayer_empty oracle. The first-band layer
annotation ambiguity in Footnote 6, and identification of a selected
history oracle with this computation, remain separate source obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
noncomputable section
open Classical HardSphere

variable {data : MoleculeData} (labels : NormalizedLineLabeling data.incidence)

/-- The original next-atom test, with an explicit failure branch.
Well-formedness makes the chosen witness unique, as proved below. -/
def section15PrescribedWordStep (completed : AtomSubmolecule data)
    (pair : DistinctParticlePair data.incidence.lineCount) : Option (AtomSubmolecule data) :=
  if enabled : MoleculePrescribedGate data labels completed pair then
    some (insert enabled.choose completed)
  else none

/-- The computed step inserts precisely the genuine enabled atom;
this is independent of the implementation's existential witness. -/
theorem section15PrescribedWordStep_of_enabled (wf : data.WellFormed)
    (completed : AtomSubmolecule data) (pair : DistinctParticlePair data.incidence.lineCount)
    (atom : data.incidence.Atom) (enabled : IsEnabledNextCollisionAtom data completed atom)
    (intersects : NormalizedParticlePairIntersectsAtAtom data labels pair atom) :
    section15PrescribedWordStep labels completed pair = some (insert atom completed) := by
  have gate : MoleculePrescribedGate data labels completed pair := ⟨atom, enabled, intersects⟩
  rw [section15PrescribedWordStep, dite_eq_left gate]
  have equal := wf.eq_of_enabledNextCollisionAtom_same_pair labels completed pair
    gate.choose atom gate.choose_spec.1 enabled gate.choose_spec.2 intersects
  rw [equal]

theorem section15PrescribedWordStep_eq_none_iff
    (completed : AtomSubmolecule data) (pair : DistinctParticlePair data.incidence.lineCount) :
    section15PrescribedWordStep labels completed pair = none ↔
      ¬ MoleculePrescribedGate data labels completed pair := by
  by_cases gate : MoleculePrescribedGate data labels completed pair <;>
    simp only [section15PrescribedWordStep, gate, dite_true, dite_false,
      Option.some_ne_none, not_true_eq_false, not_false_eq_true]

/-- Literal left-to-right finite consumption; a failed prefix remains
outside the ambient molecule. No word is silently reordered. -/
def section15PrescribedWordConsume : AtomSubmolecule data →
    List (DistinctParticlePair data.incidence.lineCount) → Option (AtomSubmolecule data)
  | completed, [] => some completed
  | completed, pair :: rest =>
      (section15PrescribedWordStep labels completed pair).bind
        (fun next => section15PrescribedWordConsume next rest)

theorem section15PrescribedWordConsume_nil (completed : AtomSubmolecule data) :
    section15PrescribedWordConsume labels completed [] = some completed := rfl

theorem section15PrescribedWordConsume_cons (completed : AtomSubmolecule data)
    (pair : DistinctParticlePair data.incidence.lineCount)
    (rest : List (DistinctParticlePair data.incidence.lineCount)) :
    section15PrescribedWordConsume labels completed (pair :: rest) =
      (section15PrescribedWordStep labels completed pair).bind
        (fun next => section15PrescribedWordConsume labels next rest) := rfl

theorem section15PrescribedWordConsume_cons_enabled (wf : data.WellFormed)
    (completed : AtomSubmolecule data) (pair : DistinctParticlePair data.incidence.lineCount)
    (rest : List (DistinctParticlePair data.incidence.lineCount))
    (atom : data.incidence.Atom) (enabled : IsEnabledNextCollisionAtom data completed atom)
    (intersects : NormalizedParticlePairIntersectsAtAtom data labels pair atom) :
    section15PrescribedWordConsume labels completed (pair :: rest) =
      section15PrescribedWordConsume labels (insert atom completed) rest := by
  rw [section15PrescribedWordConsume_cons,
    section15PrescribedWordStep_of_enabled labels wf completed pair atom enabled intersects]
  rfl

theorem section15PrescribedWordConsume_append (completed : AtomSubmolecule data)
    (first second : List (DistinctParticlePair data.incidence.lineCount)) :
    section15PrescribedWordConsume labels completed (first ++ second) =
      (section15PrescribedWordConsume labels completed first).bind
        (fun next => section15PrescribedWordConsume labels next second) := by
  induction first generalizing completed with
  | nil => rfl
  | cons pair rest ih =>
    simp only [List.cons_append, section15PrescribedWordConsume_cons]
    cases step : section15PrescribedWordStep labels completed pair with
    | none => rfl
    | some next => exact ih next

/-- The computed relative view starts with no completed collision atoms.
The failure value is retained rather than replaced with an empty success. -/
def section15PrescribedWordState (word : List (DistinctParticlePair data.incidence.lineCount)) :
    Option (AtomSubmolecule data) := section15PrescribedWordConsume labels ∅ word

theorem section15PrescribedWordState_nil :
    section15PrescribedWordState labels [] = some ∅ := rfl

end
end Boltzmann.Molecule
