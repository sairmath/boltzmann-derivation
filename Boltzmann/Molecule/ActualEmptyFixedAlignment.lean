module

public import Boltzmann.Molecule.ActualEmptyFixedOutputEquiv

/-!
# Literal alignment for the actual empty-cut fixed output

The source is the original incidence and the target is its actual fixed
output for the empty selection.  Both equalities required by the existing
backward-isomorphism contract are derived: original schedule ranks remain
literal, and the actual ordered presentation family equals transport under
the SAME inverse incidence isomorphism.  There is no alignment assumption,
branch swap, newly chosen schedule, source identity or kernel theorem here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualEmptyFixedAlignment

open Classical
open MoleculeData.GeneralCutComponents
open ActualEmptyFixedOutputEquiv

noncomputable section

private theorem presentation_eq_of_ports {M : RawIncidence} {atom : M.Atom}
    (first second : M.Definition73AtomBranchPresentation atom)
    (bottomFirst : first.bottomFirst = second.bottomFirst)
    (bottomSecond : first.bottomSecond = second.bottomSecond)
    (topFirst : first.topFirst = second.topFirst)
    (topSecond : first.topSecond = second.topSecond) : first = second := by
  cases first
  cases second
  dsimp only at bottomFirst bottomSecond topFirst topSecond
  cases bottomFirst
  cases bottomSecond
  cases topFirst
  cases topSecond
  rfl

private theorem decoded_rank
    (data : MoleculeData) (wf : data.WellFormed)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (atom : (generalCutOutputData data wf ∅ false).incidence.Atom) :
    (schedule.indexOf ((emptyFixedIso data wf noEmpty).atomEquiv atom)).val =
      ((emptyFixedSchedule data wf schedule).indexOf atom).val := by
  have read := emptyFixedSchedule_originalAtom data wf schedule
    ((emptyFixedSchedule data wf schedule).indexOf atom)
  rw [(emptyFixedSchedule data wf schedule).atomAt_indexOf] at read
  rw [emptyFixedIso_atom]
  have ranks := congrArg (fun original => (schedule.indexOf original).val) read
  simpa only [schedule.indexOf_atomAt, Fin.val_cast] using ranks

/-- Exact `rankAlign` for source original and target actual empty-cut fixed
output, under `(emptyFixedIso data wf noEmpty).symm`. -/
theorem emptyFixed_rankAlign
    (data : MoleculeData) (wf : data.WellFormed)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (atom : data.incidence.Atom) :
    ((emptyFixedSchedule data wf schedule).indexOf
      ((emptyFixedIso data wf noEmpty).symm.atomEquiv atom)).val =
        (schedule.indexOf atom).val := by
  have read := decoded_rank data wf noEmpty schedule
    ((emptyFixedIso data wf noEmpty).atomEquiv.symm atom)
  rw [Equiv.apply_symm_apply] at read
  exact read.symm

/-- Exact `presentationAlign` for the SAME direction and the EXISTING
actual original-to-whole-to-output family.  All four ordered port equations
come from C2364; proof fields agree by proof irrelevance. -/
theorem emptyFixed_presentationAlign
    (data : MoleculeData) (wf : data.WellFormed)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (atom : data.incidence.Atom) :
    emptyFixedPresentations data wf presentations
        ((emptyFixedIso data wf noEmpty).symm.atomEquiv atom) =
      (emptyFixedIso data wf noEmpty).symm.definition73TransportAtomBranchPresentation
        (presentations atom) := by
  have ports := emptyFixedPresentations_ports data wf noEmpty presentations
    ((emptyFixedIso data wf noEmpty).atomEquiv.symm atom)
  dsimp only at ports
  rw [Equiv.apply_symm_apply] at ports
  apply presentation_eq_of_ports
  · apply (emptyFixedIso data wf noEmpty).portEquiv.injective
    change (emptyFixedIso data wf noEmpty).portEquiv
      (emptyFixedPresentations data wf presentations
        ((emptyFixedIso data wf noEmpty).atomEquiv.symm atom)).bottomFirst =
      (emptyFixedIso data wf noEmpty).portEquiv
        ((emptyFixedIso data wf noEmpty).portEquiv.symm (presentations atom).bottomFirst)
    rw [Equiv.apply_symm_apply]
    exact ports.1
  · apply (emptyFixedIso data wf noEmpty).portEquiv.injective
    change (emptyFixedIso data wf noEmpty).portEquiv
      (emptyFixedPresentations data wf presentations
        ((emptyFixedIso data wf noEmpty).atomEquiv.symm atom)).bottomSecond =
      (emptyFixedIso data wf noEmpty).portEquiv
        ((emptyFixedIso data wf noEmpty).portEquiv.symm (presentations atom).bottomSecond)
    rw [Equiv.apply_symm_apply]
    exact ports.2.1
  · apply (emptyFixedIso data wf noEmpty).portEquiv.injective
    change (emptyFixedIso data wf noEmpty).portEquiv
      (emptyFixedPresentations data wf presentations
        ((emptyFixedIso data wf noEmpty).atomEquiv.symm atom)).topFirst =
      (emptyFixedIso data wf noEmpty).portEquiv
        ((emptyFixedIso data wf noEmpty).portEquiv.symm (presentations atom).topFirst)
    rw [Equiv.apply_symm_apply]
    exact ports.2.2.1
  · apply (emptyFixedIso data wf noEmpty).portEquiv.injective
    change (emptyFixedIso data wf noEmpty).portEquiv
      (emptyFixedPresentations data wf presentations
        ((emptyFixedIso data wf noEmpty).atomEquiv.symm atom)).topSecond =
      (emptyFixedIso data wf noEmpty).portEquiv
        ((emptyFixedIso data wf noEmpty).portEquiv.symm (presentations atom).topSecond)
    rw [Equiv.apply_symm_apply]
    exact ports.2.2.2

end

end Boltzmann.Molecule.ActualEmptyFixedAlignment
