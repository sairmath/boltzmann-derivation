module

public import Boltzmann.HardSphere.AlexanderIncomingEventInsertion
public import Boltzmann.HardSphere.AlexanderPrescribedAtomInsertion

/-!
# Chronological physical events of the actual prescribed atom prefix

Joint induction on the actual collision word and its literal source parse
constructs ONE equivalence preserving both physical pairs and strict parent
time order. It does not compose two arbitrary count-based identifications.
Each insertion pairs the actual fresh atom with the actual last collision;
older atoms keep their times. Descendant closure excludes an old parent of
the fresh atom. Explicit source parent acyclicity excludes a self-parent.

The incoming event carrier is strict at the observation and includes time
zero when it is an actual collision before a positive observation. Actual
oriented collision witnesses are retained alongside the unordered pair.
This chronological lemma does not yet construct maximal trajectory pieces
or observation-compatible layers. It uses actual collision witnesses for
the supplied dimension and diameter, not a weakened physical certificate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Classical
open scoped NNReal

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.AlexanderPrescribedPrefix

/-- A joint event-by-event construction preserves the actual physical pair
and strict parent-time order on the SAME retained-atom/event equivalence.
No incoming reduction, cardinality equality or target order is a premise. -/
theorem AlexanderPrescribedWordParse.exists_orderedEventEquiv
    {data : MoleculeData} {labels : NormalizedLineLabeling data.incidence}
    {d : ℕ} {ε : ℝ} {γ : RawTrajectory d data.incidence.lineCount} {T : ℝ≥0}
    {word : List (AlexanderBackwardPair data.incidence.lineCount)}
    {completed : AtomSubmolecule data}
    (actual : ActualBackwardCollisionWord ε γ T word)
    (parsed : AlexanderPrescribedWordParse data labels word completed)
    (acyclic : data.incidence.ParentAcyclic) :
    ∃ equiv : RetainedSubmoleculeAtom data completed ≃
        {t : ℝ≥0 // CollisionAt ε γ t ∧ t < T},
      (∀ atom, ∃ (pair : AlexanderBackwardPair data.incidence.lineCount)
          (normal : Boltzmann.Velocity d),
        NormalizedParticlePairIntersectsAtAtom data labels
          (distinctParticlePair pair.1.1 pair.1.2 (ne_of_lt pair.2)) atom.1 ∧
        CollisionAtPair ε γ (equiv atom).1 pair.1.1 pair.1.2 normal) ∧
      (∀ parent child, data.incidence.Parent parent.1 child.1 →
        (equiv child).1 < (equiv parent).1) := by
  induction actual generalizing completed with
  | nil none =>
      have empty : completed = ∅ := parsed
      subst completed
      letI : IsEmpty (RetainedSubmoleculeAtom data ∅) :=
        ⟨fun atom => Finset.notMem_empty _ atom.2⟩
      letI : IsEmpty {t : ℝ≥0 // CollisionAt ε γ t ∧ t < _} :=
        ⟨fun t => none t.1 t.2.2 t.2.1⟩
      exact ⟨Equiv.equivOfIsEmpty _ _, (fun atom => isEmptyElim atom),
        (fun parent => isEmptyElim parent)⟩
  | @cons T a word pair normal gap collision earlier ih =>
      obtain ⟨oldAtoms, next, oldParse, enabled, incident, rfl⟩ := parsed
      obtain ⟨oldEquiv, oldPhysical, oldOrder⟩ := ih oldParse
      let insertAtoms := insertAtomEquiv next enabled.2.1
      let insertEvents := incomingEventInsertEquiv gap ⟨_, _, _, collision⟩
      let equiv := insertAtoms.symm.trans ((Equiv.optionCongr oldEquiv).trans insertEvents)
      have newTime : (equiv (insertAtoms none)).1 = a := by
        simp [equiv, insertEvents]
      have oldTime (atom : RetainedSubmoleculeAtom data oldAtoms) :
          (equiv (insertAtoms (some atom))).1 = (oldEquiv atom).1 := by
        simp [equiv, insertEvents]
      refine ⟨equiv, ?_, ?_⟩
      · intro atom
        obtain ⟨choice, rfl⟩ := insertAtoms.surjective atom
        cases choice with
        | none =>
            refine ⟨pair, normal, incident, ?_⟩
            rw [newTime]
            exact collision
        | some old =>
            obtain ⟨oldPair, oldNormal, oldIncident, oldCollision⟩ := oldPhysical old
            refine ⟨oldPair, oldNormal, oldIncident, ?_⟩
            rw [oldTime]
            exact oldCollision
      · intro parent child step
        obtain ⟨parentChoice, rfl⟩ := insertAtoms.surjective parent
        obtain ⟨childChoice, rfl⟩ := insertAtoms.surjective child
        cases parentChoice with
        | none =>
            cases childChoice with
            | none => exact (acyclic.parent_ne step rfl).elim
            | some old =>
                rw [oldTime, newTime]
                exact (oldEquiv old).2.2
        | some oldParent =>
            cases childChoice with
            | none =>
                have oldMember : next ∈ oldAtoms :=
                  oldParse.descendant_mem oldParent.2
                    (Relation.ReflTransGen.single step)
                exact (enabled.2.1 oldMember).elim
            | some oldChild =>
                rw [oldTime, oldTime]
                exact oldOrder oldParent oldChild step

end Boltzmann.HardSphere
