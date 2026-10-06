module

public import Boltzmann.Molecule.Section14CSkeletonEmbeddingGeometry
public import Boltzmann.Molecule.Section14ClusterNativeNoFour

/-!
# The original selected C-vertices embed in the actual native C-skeleton

Reuse the existing actual atom decoder and BondBetween correspondence.
Each original cluster C-skeleton edge gives intact current ov-adjacency,
then native ov-adjacency and a native C-skeleton bond. The vertex map is
injective and retains its exact literal twice-decoded original atom.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14ClusterPieces
open Classical RawIncidence HardSphere MoleculeData.GeneralCutComponents
noncomputable section

private theorem current_piece_bond (N : RawIncidence) (S A : Finset N.Atom)
    (a b : N.Atom) (ha : a ∈ A) (hb : b ∈ A)
    (adjacent : N.proposition1218OvAdjacentIn S a b) :
    ((CutComponent.remainderOf N S).piece A).BondBetween a b := by
  let C := (CutComponent.remainderOf N S).piece A
  have forward {a b : N.Atom} (ha : a ∈ A) (hb : b ∈ A) (parent : N.OvParentIn S a b) :
      C.BondBetween a b := by
    obtain ⟨q, owner, bottom, intact, different, sees⟩ := parent
    obtain ⟨r, ownerR, _, same, seesBack⟩ := N.exists_top_port_of_seesAtom_bottom bottom sees
    have rIntact := (N.segmentIntact_congr S same).mp intact
    have back : N.SeesAtom r a := by rwa [owner] at seesBack
    refine ⟨q, r, owner, ownerR, ?_, ?_, sees, back⟩
    · exact C.portForm_of_continues (fun broken => broken intact)
        ⟨b, hb, by rw [owner]; exact different, sees⟩
    · exact C.portForm_of_continues (fun broken => broken rIntact)
        ⟨a, ha, by rw [ownerR]; exact Ne.symm different, back⟩
  rcases adjacent with parent | parent
  · exact forward ha hb parent
  · obtain ⟨q, r, owner, ownerR, form, formR, sees, back⟩ := forward hb ha parent
    exact ⟨r, q, ownerR, owner, formR, form, back, sees⟩

private theorem current_free_c_embedding (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (S A : Finset data.incidence.Atom) (inside : A ⊆ S) :
    let fixed := generalCutOutputData data wf Sᶜ false
    let wfFixed := generalCutOutputData_wellFormed data wf Sᶜ false
    let atomsF := generalCutOutputAtomEquiv data wf Sᶜ false
    let B := Finset.univ.filter (fun a => (atomsF a).val ∈ A)
    let free := generalCutOutputData fixed wfFixed B true
    let wfFree := generalCutOutputData_wellFormed fixed wfFixed B true
    let atomsG := generalCutOutputAtomEquiv fixed wfFixed B true
    ∃ vertices : {a : data.incidence.CAtom // a.val ∈ A} ↪ free.incidence.CAtom,
      (∀ a, (atomsF (atomsG (vertices a).val).val).val = a.val.val) ∧
      ∀ a b, data.incidence.proposition1218OvAdjacentIn S a.val.val b.val.val →
        (free.incidence.cSkeletonBondMultigraph wfFree.linePathWellFormed).Adjacent (vertices a) (vertices b) := by
  intro fixed wfFixed atomsF B free wfFree atomsG
  obtain ⟨atoms, _, decoded, kinds, _, _, _, _, _⟩ :=
    p1218_stageFour_second_free_port_correspondence data wf regular S A inside
  let lift (a : {a : data.incidence.CAtom // a.val ∈ A}) : free.incidence.Atom :=
    atoms.symm ⟨a.val.val, a.property⟩
  have liftOwner (a : {a : data.incidence.CAtom // a.val ∈ A}) :
      (atoms (lift a)).val = a.val.val := congrArg Subtype.val (atoms.apply_symm_apply _)
  have liftKind (a : {a : data.incidence.CAtom // a.val ∈ A}) :
      free.incidence.atomKind (lift a) = .C := by
    exact (kinds (lift a)).trans ((congrArg data.incidence.atomKind (liftOwner a)).trans a.val.property)
  let vertices : {a : data.incidence.CAtom // a.val ∈ A} ↪ free.incidence.CAtom := {
    toFun := fun a => ⟨lift a, liftKind a⟩
    inj' := by
      intro a b equal
      have same : lift a = lift b := congrArg Subtype.val equal
      have original : a.val.val = b.val.val :=
        (liftOwner a).symm.trans ((congrArg (fun x => (atoms x).val) same).trans (liftOwner b))
      exact Subtype.ext (Subtype.ext original) }
  have decode (a : {a : data.incidence.CAtom // a.val ∈ A}) :
      (atomsF (atomsG (vertices a).val).val).val = a.val.val :=
    (decoded _).symm.trans (liftOwner a)
  refine ⟨vertices, decode, ?_⟩
  intro a b adjacent
  have nativeBond : (CutComponent.whole free.incidence).BondBetween (vertices a).val (vertices b).val := by
    apply (p1218_stageFour_second_free_bondBetween_iff data wf regular S A inside _ _).mpr
    rw [decode, decode]
    exact current_piece_bond data.incidence S A a.val.val b.val.val a.property b.property adjacent
  obtain ⟨q, _, owner, _, _, _, sees, _⟩ := nativeBond
  have native : free.incidence.OvAdjacent (vertices a).val (vertices b).val := by
    cases side : free.incidence.portSide q with
    | bottom => exact Or.inl (by
        simpa only [owner] using free.incidence.ovParent_of_seesAtom_bottom side sees)
    | top => exact Or.inr (by
        simpa only [owner] using free.incidence.ovParent_of_seesAtom_top side sees)
  exact c_skeleton_adjacent_of_ovAdjacent free.incidence wfFree.linePathWellFormed
    wfFree.parentAcyclic (vertices a) (vertices b) native


variable {p : MoleculeData.Definition320TParameters} (M : LabeledMolecule)
  (member : MoleculeData.ExactIsTRepresentative p M) (hasAtom : Nonempty M.data.incidence.Atom)

/-- The original C-vertices of this selected cluster embed in the literal
native free C-skeleton, with actual C-skeleton adjacency preserved. -/
theorem native_c_vertex_embedding (cluster : M.data.incidence.DeletedCluster) :
    let data := M.section14RegularizedData member.2.2.2.1 (section14_exact_T_connected member) hasAtom member.2.2.1
    let wf := M.section14RegularizedData_wellFormed member.2.2.2.1 (section14_exact_T_connected member)
      hasAtom member.2.2.1 (member.1.trans member.2.1.symm)
    let S := remainingAt M member cluster
    let A := piece M member cluster
    let fixed := generalCutOutputData data wf Sᶜ false
    let wfFixed := generalCutOutputData_wellFormed data wf Sᶜ false
    let atomsF := generalCutOutputAtomEquiv data wf Sᶜ false
    let B := Finset.univ.filter (fun a => (atomsF a).val ∈ A)
    let free := generalCutOutputData fixed wfFixed B true
    let wfFree := generalCutOutputData_wellFormed fixed wfFixed B true
    let atomsG := generalCutOutputAtomEquiv fixed wfFixed B true
    ∃ vertices : {a : M.data.incidence.CAtom // a.val ∈ A} ↪ free.incidence.CAtom,
      (∀ a, (atomsF (atomsG (vertices a).val).val).val = a.val.val) ∧
      ∀ a b, M.data.incidence.CSkeletonAdjacent M.wellFormed.linePathWellFormed a.val b.val →
        (free.incidence.cSkeletonBondMultigraph wfFree.linePathWellFormed).Adjacent (vertices a) (vertices b) := by
  intro data wf S A fixed wfFixed atomsF B free wfFree atomsG
  have regular := M.section14RegularizedData_isRegular member.2.2.2.1
    (section14_exact_T_connected member) hasAtom member.2.2.1
  obtain ⟨vertices, decode, adjacent⟩ := current_free_c_embedding data wf regular S A
    (piece_subset_remaining M member cluster)
  refine ⟨vertices, decode, ?_⟩
  intro a b edge
  exact adjacent a b (cluster_c_current_adjacent M member hasAtom cluster a.val b.val a.property edge)

end
end Boltzmann.Molecule.Section14ClusterPieces
