module

public import Boltzmann.HardSphere.Equation587OriginalClassSections
public import Boltzmann.Molecule.ODeletionIsoNormalization

/-!
# Actual deletion data on every representative of the original classes

A supplied deletion on the selected member of every ORIGINAL quotient class
constructs a deletion for every representative of that class. The exact
existence condition is independent of the representative section. No claim
that exact-F membership supplies this condition is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Equation587OriginalClassDeletion
open Classical Boltzmann.Molecule Equation587OriginalClassSections
noncomputable section

variable {caps : Definition57Parameters} {layer : ℕ} {roots : Finset ℕ}
variable (selector : RepresentativeSection caps layer roots)

private def representativeIso (M : Definition57ExactFAtRoot caps layer roots) :
    LabeledMoleculeIso
      (selector.choose (definition511FAtRootClass caps layer roots M)).1 M.1 :=
  Classical.choice ((definition511FAtRootClass_eq_iff caps layer roots _ M).mp
    (selector.class_choose (definition511FAtRootClass caps layer roots M)))

/-- A genuine deletion of ANY original representative, constructed from
the supplied deletion on its selected class member and the proved exact
isomorphism-invariant deletion criterion. -/
def representativeDeletion
    (deleted : ∀ c, AllODeletedCMolecule (selector.choose c).1.data)
    (M : Definition57ExactFAtRoot caps layer roots) : AllODeletedCMolecule M.1.data :=
  Classical.choice (allODeletedCMolecule_nonempty_of_noFixedEndIncidentToOAtom _ M.1.wellFormed
    ((representativeIso selector M).dataIso.noFixedEndIncidentToOAtom_iff.mpr
      (deleted (definition511FAtRootClass caps layer roots M)).deletion.source_noFixedEndIncidentToOAtom))

/-- Existence of the classwise family is exactly the local deletion
condition on ALL original representatives, with no carrier restriction. -/
theorem family_nonempty_iff :
    Nonempty (∀ c, AllODeletedCMolecule (selector.choose c).1.data) ↔
      ∀ M : Definition57ExactFAtRoot caps layer roots, NoFixedEndIncidentToOAtom M.1.data := by
  constructor
  · rintro ⟨deleted⟩ M
    exact (representativeDeletion selector deleted M).deletion.source_noFixedEndIncidentToOAtom
  · intro admissible
    exact ⟨fun c => Classical.choice (allODeletedCMolecule_nonempty_of_noFixedEndIncidentToOAtom _
      (selector.choose c).1.wellFormed (admissible (selector.choose c)))⟩

/-- Choosing another section cannot create or remove the global deletion
obligation. Both families range over the SAME original quotient classes. -/
theorem family_nonempty_section_iff (other : RepresentativeSection caps layer roots) :
    Nonempty (∀ c, AllODeletedCMolecule (selector.choose c).1.data) ↔
      Nonempty (∀ c, AllODeletedCMolecule (other.choose c).1.data) :=
  (family_nonempty_iff selector).trans (family_nonempty_iff other).symm

end
end Boltzmann.HardSphere.Equation587OriginalClassDeletion
