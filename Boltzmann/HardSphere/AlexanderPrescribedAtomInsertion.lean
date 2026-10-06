module

public import Boltzmann.HardSphere.AlexanderPrescribedPrefixOrder

/-!
# Literal fresh-atom insertion

The newly enabled source atom is distinguished from every previously
retained atom. This equivalence records the actual insertion, including
its values, for the joint physical-event and source-parse induction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Classical

namespace Boltzmann.Molecule.AlexanderPrescribedPrefix

/-- Fresh insertion adds the actual source atom, keeping every earlier
retained atom identity unchanged. -/
def insertAtomEquiv {data : MoleculeData} {earlier : AtomSubmolecule data}
    (atom : data.incidence.Atom) (fresh : atom ∉ earlier) :
    Option (RetainedSubmoleculeAtom data earlier) ≃
      RetainedSubmoleculeAtom data (insert atom earlier) := by
  let assign : Option (RetainedSubmoleculeAtom data earlier) →
      RetainedSubmoleculeAtom data (insert atom earlier)
    | none => ⟨atom, Finset.mem_insert_self _ _⟩
    | some old => ⟨old.1, Finset.mem_insert_of_mem old.2⟩
  apply Equiv.ofBijective assign
  constructor
  · intro first second equal
    have values := congrArg Subtype.val equal
    cases first with
    | none =>
        cases second with
        | none => rfl
        | some old =>
            change atom = old.1 at values
            exact (fresh (values.symm ▸ old.2)).elim
    | some old =>
        cases second with
        | none =>
            change old.1 = atom at values
            exact (fresh (values ▸ old.2)).elim
        | some other => exact congrArg some (Subtype.ext values)
  · intro target
    rcases Finset.mem_insert.mp target.2 with equal | member
    · exact ⟨none, Subtype.ext equal.symm⟩
    · exact ⟨some ⟨target.1, member⟩, rfl⟩

/-- The distinguished insertion is the specified actual source atom. -/
@[simp] theorem insertAtomEquiv_none {data : MoleculeData}
    {earlier : AtomSubmolecule data} (atom : data.incidence.Atom) (fresh : atom ∉ earlier) :
    (insertAtomEquiv atom fresh none).1 = atom := rfl

/-- The older carrier is embedded without any relabeling of source atoms. -/
@[simp] theorem insertAtomEquiv_some {data : MoleculeData}
    {earlier : AtomSubmolecule data} (atom : data.incidence.Atom) (fresh : atom ∉ earlier)
    (old : RetainedSubmoleculeAtom data earlier) :
    (insertAtomEquiv atom fresh (some old)).1 = old.1 := rfl

end Boltzmann.Molecule.AlexanderPrescribedPrefix
