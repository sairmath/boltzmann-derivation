module

public import Boltzmann.Molecule.Cutting.Prop1218ActualFreeOutputVisibility
public import Boltzmann.Molecule.Cutting.Prop1218StageFourSecondFreePorts

/-!
# BondBetween on the second actual standalone free output

The native whole-component BondBetween predicate is equivalent to the
original retained-piece predicate on the same decoded atoms. Witness
ports are read and lifted through both literal output decoders. Native
visibility forces the first fixed output's port to be a bond, hence its
original segment intact; the fixed-state port exchange is then the identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open MoleculeData.GeneralCutComponents

private theorem actual_output_owner (data : MoleculeData) (wf : data.WellFormed)
    (A : Finset data.incidence.Atom) (side : Bool) :
    let F := generalCutOutputData data wf A side
    let atoms := generalCutOutputAtomEquiv data wf A side
    let ports := generalCutOutputPortEquiv data wf A side
    ∀ p : F.incidence.Port,
      data.incidence.portAtom (ports p).val = (atoms (F.incidence.portAtom p)).val := by
  let R := generalCutOutputRealization data wf A side
  change ∀ p : (generalCutOutputData data wf A side).incidence.Port,
    (R.portEquiv.symm p).atom.val =
      (R.atomEquiv.symm ((generalCutOutputData data wf A side).incidence.portAtom p)).val
  intro p
  apply congrArg Subtype.val
  apply R.atomEquiv.injective
  rw [← R.portAtom_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private theorem visible_atom_ne {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    {p : M.Port} {a : M.Atom} (sees : M.SeesAtom p a) : a ≠ M.portAtom p := by
  intro equal
  cases side : M.portSide p with
  | bottom =>
      have order := M.precedes_of_seesAtom_bottom hpath side sees
      rw [equal] at order
      exact hacyclic.precedes_irrefl _ order
  | top =>
      have order := M.precedes_of_seesAtom_top hpath side sees
      rw [equal] at order
      exact hacyclic.precedes_irrefl _ order

/-- Exact native BondBetween for the second actual free output, on the
original atoms specified by its two literal atom decoders. -/
theorem p1218_stageFour_second_free_bondBetween_iff
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular)
    (S A : Finset data.incidence.Atom) (inside : A ⊆ S) :
    let M := data.incidence
    let F := generalCutOutputData data wf Sᶜ false
    let wfF := generalCutOutputData_wellFormed data wf Sᶜ false
    let atomsF := generalCutOutputAtomEquiv data wf Sᶜ false
    let T := Finset.univ.filter (fun a : F.incidence.Atom => (atomsF a).val ∈ A)
    let G := generalCutOutputData F wfF T true
    let atomsG := generalCutOutputAtomEquiv F wfF T true
    ∀ m n : G.incidence.Atom,
      (CutComponent.whole G.incidence).BondBetween m n ↔
        ((CutComponent.remainderOf M S).piece A).BondBetween
          (atomsF (atomsG m).val).val (atomsF (atomsG n).val).val := by
  classical
  let M := data.incidence
  let F := generalCutOutputData data wf Sᶜ false
  let wfF := generalCutOutputData_wellFormed data wf Sᶜ false
  let atomsF := generalCutOutputAtomEquiv data wf Sᶜ false
  let portsF := generalCutOutputPortEquiv data wf Sᶜ false
  let T := Finset.univ.filter (fun a : F.incidence.Atom => (atomsF a).val ∈ A)
  let G := generalCutOutputData F wfF T true
  let wfG := generalCutOutputData_wellFormed F wfF T true
  let atomsG := generalCutOutputAtomEquiv F wfF T true
  let portsG := generalCutOutputPortEquiv F wfF T true
  let decodeAtom (a : G.incidence.Atom) : M.Atom := (atomsF (atomsG a).val).val
  let decodePort (p : G.incidence.Port) : M.Port := (portsF (portsG p).val).val
  let C := (CutComponent.remainderOf M S).piece A
  have ownerF := actual_output_owner data wf Sᶜ false
  have ownerG := actual_output_owner F wfF T true
  have owner (p : G.incidence.Port) :
      M.portAtom (decodePort p) = decodeAtom (G.incidence.portAtom p) :=
    (ownerF (portsG p).val).trans (congrArg (fun a => (atomsF a).val) (ownerG p))
  have atomInjective : Function.Injective decodeAtom := by
    intro a b equal
    apply atomsG.injective
    apply Subtype.ext
    apply atomsF.injective
    exact Subtype.ext equal
  have selected (a : G.incidence.Atom) : decodeAtom a ∈ A := by
    have member : (atomsG a).val ∈ T := by simpa using (atomsG a).property
    exact (Finset.mem_filter.mp member).2
  have liftPort (p : M.Port) (chosen : M.portAtom p ∈ A) :
      ∃ q : G.incidence.Port, decodePort q = p := by
    have retained : decide (M.portAtom p ∈ Sᶜ) = false := by simpa using inside chosen
    let pF := portsF.symm ⟨p, retained⟩
    have decodedF : (portsF pF).val = p :=
      congrArg Subtype.val (portsF.apply_symm_apply ⟨p, retained⟩)
    have chosenF : F.incidence.portAtom pF ∈ T := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      have same : M.portAtom p = (atomsF (F.incidence.portAtom pF)).val := by
        have h := ownerF pF
        rwa [decodedF] at h
      rw [← same]
      exact chosen
    let q := portsG.symm ⟨pF, by simpa using chosenF⟩
    have decodedG : (portsG q).val = pF :=
      congrArg Subtype.val (portsG.apply_symm_apply ⟨pF, by simpa using chosenF⟩)
    refine ⟨q, ?_⟩
    change (portsF (portsG q).val).val = p
    rw [decodedG, decodedF]
  have visible (p : G.incidence.Port) (a : G.incidence.Atom)
      (intact : M.SegmentIntact S (M.portEdge (decodePort p))) :
      G.incidence.SeesAtom p a ↔ M.SeesAtom (decodePort p) (decodeAtom a) :=
    (p1218_actual_free_output_seesAtom_iff F wfF T p a).trans
      (p1218_stageFour_fixed_state_intact_sees_iff data wf S
        (portsG p).val (atomsG a).val intact)
  obtain ⟨corrF, _, formF, _, _, sameBond, _, _⟩ :=
    p1218_stageFour_fixed_state_port_correspondence data wf regular S
  have nativeIntact {p : G.incidence.Port} {a : G.incidence.Atom}
      (sees : G.incidence.SeesAtom p a) :
      M.SegmentIntact S (M.portEdge (decodePort p)) := by
    have seesF := (p1218_actual_free_output_seesAtom_iff F wfF T p a).mp sees
    have bondF := F.incidence.edgeForm_eq_bond_of_seesAtom wfF.linePathWellFormed seesF
    have same := sameBond (portsG p).val bondF
    have originalForm : M.portForm S (decodePort p) = .bond := by
      have h := (formF (portsG p).val).symm.trans bondF
      rwa [same] at h
    exact ((M.portForm_eq_bond_iff S (decodePort p)).mp originalForm).1
  have originalIntact {p : M.Port} (bond : C.portForm p = .bond) :
      M.SegmentIntact S (M.portEdge p) := by
    by_contra broken
    have impossible := (C.portForm_of_dead broken).symm.trans bond
    unfold CutComponent.brokenForm at impossible
    split_ifs at impossible
  have originalForm {p : G.incidence.Port} {a : G.incidence.Atom}
      (sees : G.incidence.SeesAtom p a) : C.portForm (decodePort p) = .bond := by
    have intact := nativeIntact sees
    have oldSees := (visible p a intact).mp sees
    exact C.portForm_of_continues (fun broken => broken intact)
      ⟨decodeAtom a, selected a, visible_atom_ne wf.linePathWellFormed wf.parentAcyclic oldSees,
        oldSees⟩
  have nativeForm {p : G.incidence.Port} {a : G.incidence.Atom}
      (sees : G.incidence.SeesAtom p a) :
      (CutComponent.whole G.incidence).portForm p = .bond := by
    change (CutComponent.remainderOf G.incidence Finset.univ).portForm p = .bond
    rw [CutComponent.remainderOf_portForm G.incidence wfG.linePathWellFormed
      wfG.parentAcyclic, G.incidence.portForm_univ]
    exact G.incidence.edgeForm_eq_bond_of_seesAtom wfG.linePathWellFormed sees
  change ∀ m n : G.incidence.Atom,
    (CutComponent.whole G.incidence).BondBetween m n ↔ C.BondBetween (decodeAtom m) (decodeAtom n)
  intro m n
  constructor
  · rintro ⟨p, q, pOwner, qOwner, _, _, pSees, qSees⟩
    refine ⟨decodePort p, decodePort q, ?_, ?_, originalForm pSees, originalForm qSees,
      (visible p n (nativeIntact pSees)).mp pSees,
      (visible q m (nativeIntact qSees)).mp qSees⟩
    · exact (owner p).trans (congrArg decodeAtom pOwner)
    · exact (owner q).trans (congrArg decodeAtom qOwner)
  · rintro ⟨p, q, pOwner, qOwner, pBond, qBond, pSees, qSees⟩
    obtain ⟨pG, pDecoded⟩ := liftPort p (pOwner ▸ selected m)
    obtain ⟨qG, qDecoded⟩ := liftPort q (qOwner ▸ selected n)
    have nativeP : G.incidence.SeesAtom pG n := by
      apply (visible pG n ?_).mpr
      · rw [pDecoded]
        exact pSees
      · rw [pDecoded]
        exact originalIntact pBond
    have nativeQ : G.incidence.SeesAtom qG m := by
      apply (visible qG m ?_).mpr
      · rw [qDecoded]
        exact qSees
      · rw [qDecoded]
        exact originalIntact qBond
    refine ⟨pG, qG, ?_, ?_, nativeForm nativeP, nativeForm nativeQ, nativeP, nativeQ⟩
    · apply atomInjective
      exact (owner pG).symm.trans ((congrArg M.portAtom pDecoded).trans pOwner)
    · apply atomInjective
      exact (owner qG).symm.trans ((congrArg M.portAtom qDecoded).trans qOwner)

end Boltzmann.Molecule.RawIncidence
