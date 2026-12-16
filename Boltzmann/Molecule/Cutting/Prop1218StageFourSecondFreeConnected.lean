module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourSecondFreeBonds
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoOvComponents

/-!
# Connectivity of the actual second standalone free output

An original path restricted to the selected part lifts atom by atom to
the actual output. Each current-state ov-adjacency supplies a retained
piece bond; the proved actual BondBetween correspondence then supplies
native visibility and ov-adjacency. No native connectivity is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open MoleculeData.GeneralCutComponents

/-- Original restricted connectivity of the selected part produces
ov-connectivity of the entire actual second standalone free output. -/
theorem p1218_stageFour_second_free_ovConnected
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular)
    (S A : Finset data.incidence.Atom) (inside : A ⊆ S)
    (connected : ∀ a b : data.incidence.AtomIn A,
      data.incidence.proposition1218SameOvComponentWithin S A a b) :
    let F := generalCutOutputData data wf Sᶜ false
    let wfF := generalCutOutputData_wellFormed data wf Sᶜ false
    let atomsF := generalCutOutputAtomEquiv data wf Sᶜ false
    let T := Finset.univ.filter (fun a : F.incidence.Atom => (atomsF a).val ∈ A)
    let G := generalCutOutputData F wfF T true
    G.incidence.IsOvConnected Finset.univ := by
  classical
  intro F wfF atomsF T G
  let M := data.incidence
  let atomsG := generalCutOutputAtomEquiv F wfF T true
  let C := (CutComponent.remainderOf M S).piece A
  obtain ⟨atoms, _, decode, _, _, _, _, _, _⟩ :=
    p1218_stageFour_second_free_port_correspondence data wf regular S A inside
  have forward {m n : M.Atom} (hm : m ∈ A) (hn : n ∈ A)
      (parent : M.OvParentIn S m n) : C.BondBetween m n := by
    obtain ⟨p, pOwner, bottom, intact, different, sees⟩ := parent
    obtain ⟨q, qOwner, _, same, seesBack⟩ := M.exists_top_port_of_seesAtom_bottom bottom sees
    have qIntact := (M.segmentIntact_congr S same).mp intact
    have back : M.SeesAtom q m := by rwa [pOwner] at seesBack
    refine ⟨p, q, pOwner, qOwner, ?_, ?_, sees, back⟩
    · exact C.portForm_of_continues (fun broken => broken intact)
        ⟨n, hn, by rw [pOwner]; exact different, sees⟩
    · exact C.portForm_of_continues (fun broken => broken qIntact)
        ⟨m, hm, by rw [qOwner]; exact Ne.symm different, back⟩
  have originalBond (a b : M.AtomIn A)
      (adjacent : M.proposition1218OvAdjacentIn S a.val b.val) : C.BondBetween a.val b.val := by
    rcases adjacent with parent | parent
    · exact forward a.property b.property parent
    · obtain ⟨p, q, pOwner, qOwner, pForm, qForm, pSees, qSees⟩ :=
        forward b.property a.property parent
      exact ⟨q, p, qOwner, pOwner, qForm, pForm, qSees, pSees⟩
  have liftDecode (a : M.AtomIn A) :
      (atomsF (atomsG (atoms.symm a)).val).val = a.val :=
    (decode _).symm.trans (congrArg Subtype.val (atoms.apply_symm_apply a))
  have adjacent (a b : M.AtomIn A)
      (edge : M.proposition1218OvAdjacentIn S a.val b.val) :
      G.incidence.OvAdjacent (atoms.symm a) (atoms.symm b) := by
    have native : (CutComponent.whole G.incidence).BondBetween
        (atoms.symm a) (atoms.symm b) := by
      apply (p1218_stageFour_second_free_bondBetween_iff
        data wf regular S A inside (atoms.symm a) (atoms.symm b)).mpr
      rw [liftDecode a, liftDecode b]
      exact originalBond a b edge
    obtain ⟨p, _, owner, _, _, _, sees, _⟩ := native
    cases side : G.incidence.portSide p with
    | bottom => exact Or.inl (by
        simpa only [owner] using G.incidence.ovParent_of_seesAtom_bottom side sees)
    | top => exact Or.inr (by
        simpa only [owner] using G.incidence.ovParent_of_seesAtom_top side sees)
  have liftPath (a b : M.AtomIn A)
      (path : M.proposition1218SameOvComponentWithin S A a b) :
      G.incidence.OvConnected (atoms.symm a) (atoms.symm b) := by
    induction path with
    | rel x y edge => exact G.incidence.ovConnected_of_ovAdjacent (adjacent x y edge)
    | refl _ => exact G.incidence.ovConnected_refl _
    | symm _ _ _ ih => exact G.incidence.ovConnected_symm ih
    | trans _ _ _ _ _ first second => exact G.incidence.ovConnected_trans first second
  intro a _ b _
  have mapped := liftPath (atoms a) (atoms b) (connected (atoms a) (atoms b))
  simpa only [Equiv.symm_apply_apply] using mapped

end Boltzmann.Molecule.RawIncidence
