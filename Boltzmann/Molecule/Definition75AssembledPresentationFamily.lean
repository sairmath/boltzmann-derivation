module

public import Boltzmann.Molecule.Definition75SmallestAtomRetainedKernelBridge

/-!
# Proposition 7.5: assembling an exact source presentation family

Locked source: arXiv:2408.07818v3, Proposition 7.5, printed pages 65--67,
the head/retained construction preceding (7.14). A supplied original head
presentation and actual target presentation family determine a source
family. Each retained presentation is exactly the original-source pullback,
not an independent choice with an assumed equality. No family-independence
or removed C/O kernel equality is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical

noncomputable section

namespace Definition75SmallestAtomRemovalInput

variable {source : MoleculeData}
  (input : Definition75SmallestAtomRemovalInput source)

/-- The source family uses the actual head presentation at the removed atom
and the exact original-source pullback on every other atom. -/
def assembledPresentationFamily
    (head : source.incidence.Definition73AtomBranchPresentation input.currentAtom)
    (presentations : input.deletionTarget.incidence.Definition73AtomBranchPresentationFamily) :
    source.incidence.Definition73AtomBranchPresentationFamily := by
  intro atom
  by_cases hhead : atom = input.currentAtom
  · exact hhead.symm ▸ head
  · let retained : {atom : source.incidence.Atom // atom ≠ input.currentAtom} :=
      ⟨atom, hhead⟩
    have heq : (input.retainedAtomEquiv.symm
        (input.retainedAtomEquiv retained)).1 = atom :=
      congrArg Subtype.val (input.retainedAtomEquiv.symm_apply_apply retained)
    exact heq ▸ input.pullbackDefinition73AtomBranchPresentation
      (presentations (input.retainedAtomEquiv retained))

/-- The original head presentation is unchanged, including its ordered ports. -/
theorem assembledPresentationFamily_head
    (head : source.incidence.Definition73AtomBranchPresentation input.currentAtom)
    (presentations : input.deletionTarget.incidence.Definition73AtomBranchPresentationFamily) :
    input.assembledPresentationFamily head presentations input.currentAtom = head := by
  simp [assembledPresentationFamily]

/-- Every retained presentation is the exact pullback, with no additional
alignment hypothesis on the source family. -/
theorem assembledPresentationFamily_retained
    (head : source.incidence.Definition73AtomBranchPresentation input.currentAtom)
    (presentations : input.deletionTarget.incidence.Definition73AtomBranchPresentationFamily)
    (atom : input.deletionTarget.incidence.Atom) :
    input.assembledPresentationFamily head presentations
        (input.retainedAtomEquiv.symm atom).1 =
      input.pullbackDefinition73AtomBranchPresentation (presentations atom) := by
  have hne : (input.retainedAtomEquiv.symm atom).1 ≠ input.currentAtom :=
    (input.retainedAtomEquiv.symm atom).2
  simp only [assembledPresentationFamily, dite_eq_right hne]
  apply eq_of_heq
  refine (eqRec_heq _ _).trans ?_
  change HEq
    (input.pullbackDefinition73AtomBranchPresentation
      (presentations (input.retainedAtomEquiv (input.retainedAtomEquiv.symm atom))))
    (input.pullbackDefinition73AtomBranchPresentation (presentations atom))
  rw [input.retainedAtomEquiv.apply_symm_apply atom]

end Definition75SmallestAtomRemovalInput

end

end Boltzmann.Molecule
