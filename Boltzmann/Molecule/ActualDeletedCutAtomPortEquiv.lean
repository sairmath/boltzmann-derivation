module

public import Boltzmann.Molecule.OSurgery
public import Boltzmann.Molecule.Definition812GeneralCutOutputCarriers

/-!
# Actual atom and port carriers of cutting after original O deletion

Delete on the original certified source and transport the actual selection
by its retained atom equivalence. On EACH side of the actual general cut,
the resulting atom and port carriers are precisely the retained atoms and
ports of the original cut output. Their original decoders commute literally
with the certified deletion maps. No second cut tree or carrier matching is
assumed, and retained O atoms are included.

This supplies the atom/port part of the deletion/cut square required by the
remaining native-word source. It does not identify edge carriers, whose
replacement/empty and changed-affected cases must be handled separately.
In particular it does not assert the existence of a deletion on a fixed-end
output, unchanged first owners, or equality of contact measures.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualDeletedCutAtomPortEquiv

open Classical
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents

noncomputable section

private def exchangePredicates {α : Type*} (p q : α → Prop) :
    {a : {x : α // p x} // q a.val} ≃ {a : {x : α // q x} // p a.val} where
  toFun a := ⟨⟨a.val.val, a.property⟩, a.val.property⟩
  invFun a := ⟨⟨a.val.val, a.property⟩, a.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The target cut uses the original selection restricted to actually
retained atoms, through the certified inverse atom map. -/
def targetSelection {source target : MoleculeData} (deletion : ODeletion source target)
    (selection : Finset source.incidence.Atom) : Finset target.incidence.Atom :=
  Finset.univ.filter fun atom => (deletion.atomEquiv.symm atom).val ∈ selection

private theorem mem_targetSelection {source target : MoleculeData}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (atom : target.incidence.Atom) :
    atom ∈ targetSelection deletion selection ↔
      (deletion.atomEquiv.symm atom).val ∈ selection := by
  simp only [targetSelection, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every actual target-cut atom corresponds to one retained atom of the
same actual original cut output, on either Boolean side. -/
def cutRetainedAtomEquiv {source target : MoleculeData}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (side : Bool) :
    {atom : (generalCutOutputData source deletion.sourceWellFormed selection side).incidence.Atom //
      (generalCutOutputAtomEquiv source deletion.sourceWellFormed selection side atom).val ≠
        deletion.site.atom} ≃
    (generalCutOutputData target deletion.targetWellFormed
      (targetSelection deletion selection) side).incidence.Atom := by
  let original := generalCutOutputAtomEquiv source deletion.sourceWellFormed selection side
  let reduced := generalCutOutputAtomEquiv target deletion.targetWellFormed
    (targetSelection deletion selection) side
  let first := original.subtypeEquiv
    (p := fun atom => (original atom).val ≠ deletion.site.atom)
    (q := fun atom => atom.val ≠ deletion.site.atom) (fun _ => Iff.rfl)
  let middle := exchangePredicates
    (fun atom : source.incidence.Atom => decide (atom ∈ selection) = side)
    (fun atom => atom ≠ deletion.site.atom)
  let last := deletion.atomEquiv.subtypeEquiv
    (p := fun atom => decide (atom.val ∈ selection) = side)
    (q := fun atom => decide (atom ∈ targetSelection deletion selection) = side) (by
      intro atom
      simp only [mem_targetSelection, Equiv.symm_apply_apply])
  exact first.trans (middle.trans (last.trans reduced.symm))

/-- The actual atom decoder commutes with the original certified deletion,
not just with an abstract equivalence of equally sized finite carriers. -/
theorem cutRetainedAtomEquiv_decode {source target : MoleculeData}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (side : Bool)
    (atom : {atom : (generalCutOutputData source deletion.sourceWellFormed selection side).incidence.Atom //
      (generalCutOutputAtomEquiv source deletion.sourceWellFormed selection side atom).val ≠
        deletion.site.atom}) :
    (generalCutOutputAtomEquiv target deletion.targetWellFormed
      (targetSelection deletion selection) side
      (cutRetainedAtomEquiv deletion selection side atom)).val =
    deletion.atomEquiv
      ⟨(generalCutOutputAtomEquiv source deletion.sourceWellFormed selection side atom.val).val,
        atom.property⟩ := by
  change ((generalCutOutputAtomEquiv target deletion.targetWellFormed
    (targetSelection deletion selection) side)
      ((generalCutOutputAtomEquiv target deletion.targetWellFormed
        (targetSelection deletion selection) side).symm _)).val = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- Remote ports of deleted bonds survive and are included. Only ports
based at the removed atom are excluded, on each actual cut-output side. -/
def cutRetainedPortEquiv {source target : MoleculeData}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (side : Bool) :
    {port : (generalCutOutputData source deletion.sourceWellFormed selection side).incidence.Port //
      source.incidence.portAtom
        (generalCutOutputPortEquiv source deletion.sourceWellFormed selection side port).val ≠
        deletion.site.atom} ≃
    (generalCutOutputData target deletion.targetWellFormed
      (targetSelection deletion selection) side).incidence.Port := by
  let original := generalCutOutputPortEquiv source deletion.sourceWellFormed selection side
  let reduced := generalCutOutputPortEquiv target deletion.targetWellFormed
    (targetSelection deletion selection) side
  let first := original.subtypeEquiv
    (p := fun port => source.incidence.portAtom (original port).val ≠ deletion.site.atom)
    (q := fun port => source.incidence.portAtom port.val ≠ deletion.site.atom)
    (fun _ => Iff.rfl)
  let middle := exchangePredicates
    (fun port : source.incidence.Port => decide (source.incidence.portAtom port ∈ selection) = side)
    (fun port => source.incidence.portAtom port ≠ deletion.site.atom)
  let last := deletion.portEquiv.subtypeEquiv
    (p := fun port => decide (source.incidence.portAtom port.val ∈ selection) = side)
    (q := fun port => decide (target.incidence.portAtom port ∈ targetSelection deletion selection) = side)
    (by
      intro port
      simp only [mem_targetSelection, deletion.portAtom_map, Equiv.symm_apply_apply])
  exact first.trans (middle.trans (last.trans reduced.symm))

/-- Full original-port identity is retained through both independently
constructed actual output decoders. Edge/owner correspondence is separate. -/
theorem cutRetainedPortEquiv_decode {source target : MoleculeData}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (side : Bool)
    (port : {port : (generalCutOutputData source deletion.sourceWellFormed selection side).incidence.Port //
      source.incidence.portAtom
        (generalCutOutputPortEquiv source deletion.sourceWellFormed selection side port).val ≠
        deletion.site.atom}) :
    (generalCutOutputPortEquiv target deletion.targetWellFormed
      (targetSelection deletion selection) side
      (cutRetainedPortEquiv deletion selection side port)).val =
    deletion.portEquiv
      ⟨(generalCutOutputPortEquiv source deletion.sourceWellFormed selection side port.val).val,
        port.property⟩ := by
  change ((generalCutOutputPortEquiv target deletion.targetWellFormed
    (targetSelection deletion selection) side)
      ((generalCutOutputPortEquiv target deletion.targetWellFormed
        (targetSelection deletion selection) side).symm _)).val = _
  rw [Equiv.apply_symm_apply]
  rfl

end

end Boltzmann.Molecule.ActualDeletedCutAtomPortEquiv
