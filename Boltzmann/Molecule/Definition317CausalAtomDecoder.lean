module

public import Boltzmann.Molecule.EnabledNextCollisionAtomUnique

/-!
# Causal decoding of intrinsic collision pairs into original atoms

The selector uses exactly the existing Definition 3.17 enabled-atom and
unordered physical-pair predicates. It returns `none` precisely when the
existing gate fails. For a well-formed molecule, uniqueness of the enabled
atom makes the selected original atom independent of the existential choice.

The list decoder starts at the supplied completed atom set and inserts the
literal selected atom before inspecting the next pair. Its correctness is
eventwise: the returned atom list is characterized by a trace checking BOTH
existing predicates at every step, with exactly that updated completed set.
No atom matching, trajectory, history oracle, prefix acceptance, outside-
ambient classification, or Footnote-6 uniqueness premise is supplied. Actual
collision-word correctness is a separate consumer of this finite decoder.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere

noncomputable section

/-- Select the original atom witnessing the existing gate, or fail when the
gate is false. Well-formedness is used in its exact uniqueness theorem, not
as an extra branch condition in this definition. -/
def definition317NextCollisionAtom (data : MoleculeData)
    (labels : NormalizedLineLabeling data.incidence)
    (completed : AtomSubmolecule data)
    (pair : DistinctParticlePair data.incidence.lineCount) :
    Option data.incidence.Atom := by
  classical
  exact if gate : MoleculePrescribedGate data labels completed pair then
    some (Classical.choose gate) else none

/-- The exact eventwise trace. The original atom at each step is enabled for
the current completed set, meets that step's unordered pair, and is inserted
into the completed set used at the next step. Unequal list lengths fail. -/
def Definition317EnabledAtomTrace (data : MoleculeData)
    (labels : NormalizedLineLabeling data.incidence) :
    AtomSubmolecule data →
      List (DistinctParticlePair data.incidence.lineCount) →
      List data.incidence.Atom → Prop
  | _, [], [] => True
  | completed, pair :: pairs, atom :: atoms =>
      IsEnabledNextCollisionAtom data completed atom ∧
        NormalizedParticlePairIntersectsAtAtom data labels pair atom ∧
          Definition317EnabledAtomTrace data labels (insert atom completed) pairs atoms
  | _, _, _ => False

/-- Decode a finite intrinsic pair history, preserving original atom
identities. Each recursive call uses the literal insertion into the supplied
completed atom set. A failed gate at any step fails the whole decode. -/
def definition317DecodeCollisionPairs (data : MoleculeData)
    (labels : NormalizedLineLabeling data.incidence) :
    AtomSubmolecule data →
      List (DistinctParticlePair data.incidence.lineCount) →
      Option (List data.incidence.Atom)
  | _, [] => some []
  | completed, pair :: pairs =>
      match definition317NextCollisionAtom data labels completed pair with
      | none => none
      | some atom =>
          (definition317DecodeCollisionPairs data labels
            (insert atom completed) pairs).map (List.cons atom)

/-- Failure is exactly failure of the existing gate; this direction does not
even require well-formedness. -/
theorem definition317NextCollisionAtom_eq_none_iff (data : MoleculeData)
    (labels : NormalizedLineLabeling data.incidence)
    (completed : AtomSubmolecule data)
    (pair : DistinctParticlePair data.incidence.lineCount) :
    definition317NextCollisionAtom data labels completed pair = none ↔
      ¬ MoleculePrescribedGate data labels completed pair := by
  classical
  by_cases gate : MoleculePrescribedGate data labels completed pair <;>
    simp [definition317NextCollisionAtom, gate]

namespace MoleculeData.WellFormed

variable {data : MoleculeData}

/-- The selector returns a specified original atom exactly when that atom
satisfies the two original step predicates. No matching premise is hidden. -/
theorem definition317NextCollisionAtom_eq_some_iff
    (hWF : data.WellFormed) (labels : NormalizedLineLabeling data.incidence)
    (completed : AtomSubmolecule data)
    (pair : DistinctParticlePair data.incidence.lineCount)
    (atom : data.incidence.Atom) :
    definition317NextCollisionAtom data labels completed pair = some atom ↔
      IsEnabledNextCollisionAtom data completed atom ∧
        NormalizedParticlePairIntersectsAtAtom data labels pair atom := by
  classical
  by_cases gate : MoleculePrescribedGate data labels completed pair
  · rw [definition317NextCollisionAtom, dite_eq_left gate]
    constructor
    · intro selected
      have same : Classical.choose gate = atom := Option.some.inj selected
      exact same ▸ Classical.choose_spec gate
    · intro properties
      apply congrArg some
      exact hWF.eq_of_enabledNextCollisionAtom_same_pair labels completed pair
        (Classical.choose gate) atom (Classical.choose_spec gate).1 properties.1
        (Classical.choose_spec gate).2 properties.2
  · rw [definition317NextCollisionAtom, dite_eq_right gate]
    constructor
    · intro impossible
      cases impossible
    · intro properties
      exact False.elim (gate ⟨atom, properties⟩)

/-- Success with a specified atom list is equivalent to its genuine complete
eventwise enabled-atom trace. In particular, any supplied actual trace is
decoded exactly, at the same original atom and completed set at every step. -/
theorem definition317DecodeCollisionPairs_eq_some_iff
    (hWF : data.WellFormed) (labels : NormalizedLineLabeling data.incidence)
    (completed : AtomSubmolecule data)
    (pairs : List (DistinctParticlePair data.incidence.lineCount))
    (atoms : List data.incidence.Atom) :
    definition317DecodeCollisionPairs data labels completed pairs = some atoms ↔
      Definition317EnabledAtomTrace data labels completed pairs atoms := by
  induction pairs generalizing completed atoms with
  | nil =>
      cases atoms <;>
        simp [definition317DecodeCollisionPairs, Definition317EnabledAtomTrace]
  | cons pair pairs ih =>
      cases atoms with
      | nil =>
          cases selected : definition317NextCollisionAtom data labels completed pair with
          | none =>
              simp [definition317DecodeCollisionPairs, selected,
                Definition317EnabledAtomTrace]
          | some atom =>
              cases suffix : definition317DecodeCollisionPairs data labels
                  (insert atom completed) pairs with
              | none =>
                  simp [definition317DecodeCollisionPairs, selected, suffix,
                    Definition317EnabledAtomTrace]
              | some rest =>
                  simp [definition317DecodeCollisionPairs, selected, suffix,
                    Definition317EnabledAtomTrace]
      | cons atom atoms =>
          constructor
          · intro success
            cases selected : definition317NextCollisionAtom data labels completed pair with
            | none =>
                simp [definition317DecodeCollisionPairs, selected] at success
            | some first =>
                cases suffix : definition317DecodeCollisionPairs data labels
                    (insert first completed) pairs with
                | none =>
                    simp [definition317DecodeCollisionPairs, selected, suffix] at success
                | some rest =>
                    have sameList : first :: rest = atom :: atoms := by
                      simpa [definition317DecodeCollisionPairs, selected, suffix] using success
                    have sameFirst : first = atom := (List.cons.inj sameList).1
                    have sameRest : rest = atoms := (List.cons.inj sameList).2
                    subst first
                    subst rest
                    have properties :=
                      (hWF.definition317NextCollisionAtom_eq_some_iff
                        labels completed pair atom).mp selected
                    exact ⟨properties.1, properties.2, (ih _ _).mp suffix⟩
          · intro trace
            have selected := (hWF.definition317NextCollisionAtom_eq_some_iff
              labels completed pair atom).mpr ⟨trace.1, trace.2.1⟩
            have suffix := (ih (insert atom completed) atoms).mpr trace.2.2
            simp [definition317DecodeCollisionPairs, selected, suffix]

end MoleculeData.WellFormed

end

end Boltzmann.Molecule
