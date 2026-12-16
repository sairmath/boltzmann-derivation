module

public import Boltzmann.Molecule.Section14RootClusterDegrees
public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedComponents
public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedLaterGeometry

/-!
# The actual standalone Choice 2 free piece has one degree-three atom

Materialize the literal remaining state using the established fixed cut,
then cut the assigned cluster piece as free. Compose the existing atom
decoders and degree laws for these exact two outputs. The unique joining
O-atom has degree three and every other native atom is C of degree four.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14ClusterPieces
open Classical RawIncidence HardSphere MoleculeData.GeneralCutComponents
noncomputable section

private theorem current_free_one_three (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (joiningKind : AtomKind) (S A : Finset data.incidence.Atom) (inside : A ⊆ S)
    (source : ∃ joining ∈ A, data.incidence.atomKind joining = joiningKind ∧ data.incidence.degreeIn S joining = 3 ∧
      ∀ atom ∈ A, atom ≠ joining → data.incidence.atomKind atom = .C ∧ data.incidence.degreeIn S atom = 4) :
    let fixed := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let B := Finset.univ.filter (fun a => (atoms a).val ∈ A)
    let free := generalCutOutputData fixed (generalCutOutputData_wellFormed data wf Sᶜ false) B true
    ∃ joining : free.incidence.Atom, free.incidence.atomKind joining = joiningKind ∧
      free.incidence.degreeIn Finset.univ joining = 3 ∧
      ∀ atom : free.incidence.Atom, atom ≠ joining →
        free.incidence.atomKind atom = .C ∧ free.incidence.degreeIn Finset.univ atom = 4 := by
  intro fixed atoms B free
  let wfFixed := generalCutOutputData_wellFormed data wf Sᶜ false
  let freeAtoms := generalCutOutputAtomEquiv fixed wfFixed B true
  let freeToFixed : free.incidence.Atom ≃ fixed.incidence.AtomIn B :=
    Equiv.ofBijective (fun a : free.incidence.Atom =>
      (⟨(freeAtoms a).val, of_decide_eq_true (freeAtoms a).property⟩ : fixed.incidence.AtomIn B)) (by
      constructor
      · intro a b equal
        have same : (freeAtoms a).val = (freeAtoms b).val :=
          congrArg (fun x : fixed.incidence.AtomIn B => x.val) equal
        exact freeAtoms.injective (Subtype.ext same)
      · intro a
        refine ⟨freeAtoms.symm ⟨a.val, decide_eq_true a.property⟩, ?_⟩
        apply Subtype.ext
        change (freeAtoms (freeAtoms.symm ⟨a.val, decide_eq_true a.property⟩)).val = a.val
        exact congrArg Subtype.val (freeAtoms.apply_symm_apply _))
  let equiv : free.incidence.Atom ≃ data.incidence.AtomIn A :=
    freeToFixed.trans (p1218_actual_fixed_atomIn_equiv data wf S A inside)
  have degrees (a : free.incidence.Atom) :
      free.incidence.degreeIn Finset.univ a = data.incidence.degreeIn S (equiv a).val := by
    have first := p1218_actual_free_output_degree_sdiff fixed wfFixed B ∅ (Finset.empty_subset _) a
    have last := p1218_actual_fixed_degree_sdiff data wf regular S ∅ (freeAtoms a).val (Finset.notMem_empty _)
    simp only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true, Finset.sdiff_empty] at first last
    exact first.trans last
  have kinds (a : free.incidence.Atom) : free.incidence.atomKind a = data.incidence.atomKind (equiv a).val :=
    ((p1218_actual_output_literal_decoders fixed wfFixed B true).1 a).trans
      ((p1218_actual_output_literal_decoders data wf Sᶜ false).1 (freeAtoms a).val)
  obtain ⟨joining, inPiece, isO, three, others⟩ := source
  let native := equiv.symm ⟨joining, inPiece⟩
  have decode : (equiv native).val = joining := congrArg Subtype.val (equiv.apply_symm_apply _)
  refine ⟨native, ?_, ?_, ?_⟩
  · rw [kinds, decode]; exact isO
  · rw [degrees, decode]; exact three
  · intro atom different
    have originalDifferent : (equiv atom).val ≠ joining := by
      intro same
      exact different (equiv.injective (Subtype.ext (same.trans decode.symm)))
    obtain ⟨isC, four⟩ := others (equiv atom).val (equiv atom).property originalDifferent
    exact ⟨(kinds atom).trans isC, (degrees atom).trans four⟩

variable {p : MoleculeData.Definition320TParameters} (M : LabeledMolecule)
  (member : MoleculeData.ExactIsTRepresentative p M) (hasAtom : Nonempty M.data.incidence.Atom)

/-- The actual native free output of the non-root Choice 2 cut has exactly
one degree-three O-atom and otherwise only degree-four C-atoms. -/
theorem native_nonroot_piece_degrees (cluster : M.data.incidence.DeletedCluster)
    (notRoot : cluster ≠ definition57ExactClusterOfLine M (M.section14RootLine member.2.2.2.1)) :
    let data := M.section14RegularizedData member.2.2.2.1 (section14_exact_T_connected member) hasAtom member.2.2.1
    let wf := M.section14RegularizedData_wellFormed member.2.2.2.1 (section14_exact_T_connected member)
      hasAtom member.2.2.1 (member.1.trans member.2.1.symm)
    let S := remainingAt M member cluster
    let A := piece M member cluster
    let fixed := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let B := Finset.univ.filter (fun a => (atoms a).val ∈ A)
    let free := generalCutOutputData fixed (generalCutOutputData_wellFormed data wf Sᶜ false) B true
    ∃ joining : free.incidence.Atom, free.incidence.atomKind joining = .O ∧
      free.incidence.degreeIn Finset.univ joining = 3 ∧
      ∀ atom : free.incidence.Atom, atom ≠ joining →
        free.incidence.atomKind atom = .C ∧ free.incidence.degreeIn Finset.univ atom = 4 := by
  intro data wf S A fixed atoms B free
  apply current_free_one_three data wf
    (M.section14RegularizedData_isRegular member.2.2.2.1 (section14_exact_T_connected member) hasAtom member.2.2.1)
    .O S A (piece_subset_remaining M member cluster)
  obtain ⟨joining, _, inPiece, three, others⟩ := nonroot_piece_degrees M member hasAtom cluster notRoot
  exact ⟨joining.val, inPiece, joining.property, three, others⟩

/-- The nonempty root cluster's actual native free output has exactly one
degree-three C-atom and otherwise only degree-four C-atoms. -/
theorem native_root_piece_degrees
    (nonempty : (piece M member (definition57ExactClusterOfLine M (M.section14RootLine member.2.2.2.1))).Nonempty) :
    let cluster := definition57ExactClusterOfLine M (M.section14RootLine member.2.2.2.1)
    let data := M.section14RegularizedData member.2.2.2.1 (section14_exact_T_connected member) hasAtom member.2.2.1
    let wf := M.section14RegularizedData_wellFormed member.2.2.2.1 (section14_exact_T_connected member)
      hasAtom member.2.2.1 (member.1.trans member.2.1.symm)
    let S := remainingAt M member cluster
    let A := piece M member cluster
    let fixed := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let B := Finset.univ.filter (fun a => (atoms a).val ∈ A)
    let free := generalCutOutputData fixed (generalCutOutputData_wellFormed data wf Sᶜ false) B true
    ∃ joining : free.incidence.Atom, free.incidence.atomKind joining = .C ∧
      free.incidence.degreeIn Finset.univ joining = 3 ∧
      ∀ atom : free.incidence.Atom, atom ≠ joining →
        free.incidence.atomKind atom = .C ∧ free.incidence.degreeIn Finset.univ atom = 4 := by
  intro cluster data wf S A fixed atoms B free
  apply current_free_one_three data wf
    (M.section14RegularizedData_isRegular member.2.2.2.1 (section14_exact_T_connected member) hasAtom member.2.2.1)
    .C S A (piece_subset_remaining M member cluster)
  obtain ⟨joining, inPiece, three, others⟩ := root_piece_degrees M member hasAtom nonempty
  refine ⟨joining, inPiece, root_piece_all_c M member joining inPiece, three, ?_⟩
  intro atom selected different
  exact ⟨root_piece_all_c M member atom selected, others atom selected different⟩

end
end Boltzmann.Molecule.Section14ClusterPieces
