module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourIntactVisibility
public import Boltzmann.Molecule.Cutting.Prop1218ActualFreeCutPortForm

/-!
# Port forms of the second actual free output

Compose the literal standalone output decoders with the proved fixed-state
port correspondence. Original intact segments use their actual visibility;
broken segments retain the actual inherited ends. The second cut acts only
on the first standalone fixed output.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open OvSegment OvSegment.GeneralCutRaw OvSegment.GeneralCutLinePath
open MoleculeData.GeneralCutComponents

/-- Literal atom and port decoding laws of either constructed standalone output. -/
theorem p1218_actual_output_literal_decoders (data : MoleculeData)
    (wf : data.WellFormed) (selection : Finset data.incidence.Atom) (side : Bool) :
    let M := data.incidence
    let N0 := OvSegment.GeneralCutLinePath.generalCutIncidence
      wf.linePathWellFormed wf.parentAcyclic selection
    let F := MoleculeData.GeneralCutComponents.generalCutOutputData data wf selection side
    let atoms := MoleculeData.GeneralCutComponents.generalCutOutputAtomEquiv
      data wf selection side
    let ports := MoleculeData.GeneralCutComponents.generalCutOutputPortEquiv
      data wf selection side
    (∀ a, F.incidence.atomKind a = M.atomKind (atoms a).val) ∧
    (∀ p, M.portAtom (ports p).1 = (atoms (F.incidence.portAtom p)).1) ∧
    (∀ p, F.incidence.edgeForm (F.incidence.portEdge p) =
      N0.edgeForm (N0.portEdge (ports p).1)) ∧
    (∀ p, F.incidence.portSide p = M.portSide (ports p).1) ∧
    (∀ p q, F.incidence.SerialPortsAt p q ↔
      M.SerialPortsAt (ports p).1 (ports q).1) := by
  classical
  let M := data.incidence
  let N0 := OvSegment.GeneralCutLinePath.generalCutIncidence
    wf.linePathWellFormed wf.parentAcyclic selection
  let F := MoleculeData.GeneralCutComponents.generalCutOutputData data wf selection side
  let atoms := MoleculeData.GeneralCutComponents.generalCutOutputAtomEquiv
    data wf selection side
  let ports := MoleculeData.GeneralCutComponents.generalCutOutputPortEquiv
    data wf selection side
  let R := MoleculeData.GeneralCutComponents.generalCutOutputRealization
    data wf selection side
  change (∀ a : F.incidence.Atom, F.incidence.atomKind a = M.atomKind (atoms a).val) ∧
    (∀ p : F.incidence.Port,
      M.portAtom (ports p).1 = (atoms (F.incidence.portAtom p)).1) ∧
    (∀ p : F.incidence.Port, F.incidence.edgeForm (F.incidence.portEdge p) =
      N0.edgeForm (N0.portEdge (ports p).1)) ∧
    (∀ p : F.incidence.Port, F.incidence.portSide p = M.portSide (ports p).1) ∧
    (∀ p q : F.incidence.Port, F.incidence.SerialPortsAt p q ↔
      M.SerialPortsAt (ports p).1 (ports q).1)
  have kinds (a : F.incidence.Atom) :
      F.incidence.atomKind a = M.atomKind (atoms a).val := by
    have mapped := R.atomKind_map (R.atomEquiv.symm a)
    change F.incidence.atomKind (R.atomEquiv (R.atomEquiv.symm a)) =
      M.atomKind (atoms a).val at mapped
    rwa [Equiv.apply_symm_apply] at mapped
  have owner (p : F.incidence.Port) :
      M.portAtom (ports p).1 = (atoms (F.incidence.portAtom p)).1 := by
    change (R.portEquiv.symm p).atom.1 =
      (R.atomEquiv.symm (F.incidence.portAtom p)).1
    have same : (R.portEquiv.symm p).atom =
        R.atomEquiv.symm (F.incidence.portAtom p) := by
      apply R.atomEquiv.injective
      rw [← R.portAtom_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact congrArg Subtype.val same
  have port_edge (p : F.incidence.Port) :
      F.incidence.portEdge p = R.edgeEquiv (R.portEquiv.symm p).edge := by
    simpa only [Equiv.apply_symm_apply] using R.portEdge_map (R.portEquiv.symm p)
  have form (p : F.incidence.Port) :
      F.incidence.edgeForm (F.incidence.portEdge p) =
        N0.edgeForm (N0.portEdge (ports p).1) := by
    rw [port_edge p]
    exact R.edgeForm_map (R.portEquiv.symm p).edge
  have sides (p : F.incidence.Port) :
      F.incidence.portSide p = M.portSide (ports p).1 := by
    have mapped := R.portSide_map (R.portEquiv.symm p)
    change F.incidence.portSide (R.portEquiv (R.portEquiv.symm p)) =
      M.portSide (ports p).1 at mapped
    rwa [Equiv.apply_symm_apply] at mapped
  have port_line (p : F.incidence.Port) :
      F.incidence.lineOfEdge (F.incidence.portEdge p) =
        R.lineEquiv ((R.portEquiv.symm p).edge.line R.sourceWellFormed) := by
    rw [port_edge p]
    exact R.lineOfEdge_map (R.portEquiv.symm p).edge
  have whole_serial (p q : M.Port) :
      N0.SerialPortsAt p q ↔ M.SerialPortsAt p q := by
    constructor
    · rintro ⟨same, opposite, line⟩
      refine ⟨same, opposite, ?_⟩
      have oldLine := congrArg
        (OvSegment.GeneralCutRaw.generalCutRaw
          wf.linePathWellFormed wf.parentAcyclic selection).toyCutRelineOldLine line
      let raw := generalCutRaw wf.linePathWellFormed wf.parentAcyclic selection
      change raw.toyCutRelineOldLine
          (raw.toyCutReline.lineOfEdge (raw.portEdge p)) =
        raw.toyCutRelineOldLine
          (raw.toyCutReline.lineOfEdge (raw.portEdge q)) at oldLine
      rw [toyCutRelineOldLine_lineOfEdge, toyCutRelineOldLine_lineOfEdge] at oldLine
      exact (generalCutRaw_port_oldLine wf.linePathWellFormed wf.parentAcyclic selection p).symm.trans
        (oldLine.trans (generalCutRaw_port_oldLine wf.linePathWellFormed wf.parentAcyclic selection q))
    · intro serial
      refine ⟨serial.1, serial.2.1, ?_⟩
      rcases OvSegment.GeneralCutRegular.generalCutIncidence_serialPair_of_original_ports
        wf.linePathWellFormed wf.parentAcyclic selection p q serial with forward | backward
      · exact forward.2.2
      · exact backward.2.2.symm
  refine ⟨kinds, owner, form, sides, ?_⟩
  intro p q
  have owner_iff :
      F.incidence.portAtom p = F.incidence.portAtom q ↔
        M.portAtom (ports p).1 = M.portAtom (ports q).1 := by
    constructor
    · intro same
      exact (owner p).trans
        ((congrArg (fun atom => (atoms atom).1) same).trans (owner q).symm)
    · intro same
      apply atoms.injective
      apply Subtype.ext
      exact (owner p).symm.trans (same.trans (owner q))
  have line_iff :
      F.incidence.lineOfEdge (F.incidence.portEdge p) =
          F.incidence.lineOfEdge (F.incidence.portEdge q) ↔
        N0.lineOfEdge (N0.portEdge (ports p).1) =
          N0.lineOfEdge (N0.portEdge (ports q).1) := by
    rw [port_line p, port_line q]
    constructor
    · intro same
      exact congrArg Subtype.val (R.lineEquiv.injective same)
    · intro same
      apply congrArg R.lineEquiv
      exact Subtype.ext same
  calc
    F.incidence.SerialPortsAt p q ↔
        N0.SerialPortsAt (ports p).1 (ports q).1 := by
      change (F.incidence.portAtom p = F.incidence.portAtom q ∧
          F.incidence.portSide p ≠ F.incidence.portSide q ∧
          F.incidence.lineOfEdge (F.incidence.portEdge p) =
            F.incidence.lineOfEdge (F.incidence.portEdge q)) ↔
        (M.portAtom (ports p).1 = M.portAtom (ports q).1 ∧
          M.portSide (ports p).1 ≠ M.portSide (ports q).1 ∧
          N0.lineOfEdge (N0.portEdge (ports p).1) =
            N0.lineOfEdge (N0.portEdge (ports q).1))
      rw [owner_iff, sides p, sides q, line_iff]
    _ ↔ M.SerialPortsAt (ports p).1 (ports q).1 :=
      whole_serial (ports p).1 (ports q).1


/-- The second free cut of the actual standalone fixed output has exactly
its original selected atoms and owned ports. Its forms agree with the
original retained piece, with the necessary serial-pair exchanges at old
broken O segments. C ports and intact-segment ports retain literal identity. -/
theorem p1218_stageFour_second_free_port_correspondence
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular)
    (S A : Finset data.incidence.Atom) (inside : A ⊆ S) :
    let M := data.incidence
    let F := generalCutOutputData data wf Sᶜ false
    let wfF := generalCutOutputData_wellFormed data wf Sᶜ false
    let atomsF := generalCutOutputAtomEquiv data wf Sᶜ false
    let portsF := generalCutOutputPortEquiv data wf Sᶜ false
    let T := Finset.univ.filter (fun a : F.incidence.Atom => (atomsF a).val ∈ A)
    let G := generalCutOutputData F wfF T true
    let atomsG := generalCutOutputAtomEquiv F wfF T true
    let portsG := generalCutOutputPortEquiv F wfF T true
    ∃ (atoms : G.incidence.Atom ≃ {a : M.Atom // a ∈ A})
      (ports : G.incidence.Port ≃ {p : M.Port // M.portAtom p ∈ A}),
      (∀ a, (atoms a).val = (atomsF (atomsG a).val).val) ∧
      (∀ a, G.incidence.atomKind a = M.atomKind (atoms a).val) ∧
      (∀ p, M.portAtom (ports p).val = (atoms (G.incidence.portAtom p)).val) ∧
      (∀ p, G.incidence.edgeForm (G.incidence.portEdge p) =
        ((CutComponent.remainderOf M S).piece A).portForm (ports p).val) ∧
      (∀ p, M.atomKind (M.portAtom (portsF (portsG p).val).val) = .C →
        (ports p).val = (portsF (portsG p).val).val ∧
        G.incidence.portSide p = M.portSide (ports p).val) ∧
      (∀ p, M.SegmentIntact S (M.portEdge (portsF (portsG p).val).val) →
        (ports p).val = (portsF (portsG p).val).val) ∧
      (∀ p q, G.incidence.SerialPortsAt p q ↔
        M.SerialPortsAt (ports p).val (ports q).val) := by
  classical
  let M := data.incidence
  let F := generalCutOutputData data wf Sᶜ false
  let wfF := generalCutOutputData_wellFormed data wf Sᶜ false
  let atomsF := generalCutOutputAtomEquiv data wf Sᶜ false
  let portsF := generalCutOutputPortEquiv data wf Sᶜ false
  let T := Finset.univ.filter (fun a : F.incidence.Atom => (atomsF a).val ∈ A)
  let G := generalCutOutputData F wfF T true
  let atomsG := generalCutOutputAtomEquiv F wfF T true
  let portsG := generalCutOutputPortEquiv F wfF T true
  obtain ⟨corr, owner, form, sameC, sameIntact, _, paired, samePair⟩ :=
    p1218_stageFour_fixed_state_port_correspondence data wf regular S
  obtain ⟨kindF, _, _, _, _⟩ := p1218_actual_output_literal_decoders data wf Sᶜ false
  obtain ⟨kindG, ownerG, formG, sideG, pairG⟩ := p1218_actual_output_literal_decoders F wfF T true
  have decodedInjective : Function.Injective (fun a : F.incidence.Atom =>
      (atomsF a).val) := fun _ _ equal => atomsF.injective (Subtype.ext equal)
  have pieceForm (p : F.incidence.Port) :
      ((CutComponent.whole F.incidence).piece T).portForm p =
        ((CutComponent.remainderOf M S).piece A).portForm (corr p).val := by
    let current := (CutComponent.whole F.incidence).piece T
    let original := (CutComponent.remainderOf M S).piece A
    have currentPreserved : ¬ current.dead (F.incidence.portEdge p) := by
      exact fun broken => broken (F.incidence.segmentIntact_univ _)
    by_cases intact : M.SegmentIntact S (M.portEdge (portsF p).val)
    · have literal : (corr p).val = (portsF p).val := sameIntact p intact
      have oldIntact : M.SegmentIntact S (M.portEdge (corr p).val) := by
        rw [literal]
        exact intact
      have originalPreserved : ¬ original.dead (M.portEdge (corr p).val) :=
        fun broken => broken oldIntact
      have sees (a : F.incidence.Atom) :
          F.incidence.SeesAtom p a ↔ M.SeesAtom (corr p).val (atomsF a).val := by
        rw [literal]
        exact p1218_stageFour_fixed_state_intact_sees_iff data wf S p a intact
      have continuation : current.Continues p ↔ original.Continues (corr p).val := by
        constructor
        · rintro ⟨a, selected, different, visible⟩
          have member : (atomsF a).val ∈ A := (Finset.mem_filter.mp selected).2
          refine ⟨(atomsF a).val, member, ?_, (sees a).mp visible⟩
          intro equal
          apply different
          apply decodedInjective
          exact equal.trans (owner p)
        · rintro ⟨a, selected, different, visible⟩
          have retained : decide (a ∈ Sᶜ) = false := by simpa using inside selected
          let lifted := atomsF.symm ⟨a, retained⟩
          have decoded : (atomsF lifted).val = a :=
            congrArg Subtype.val (atomsF.apply_symm_apply ⟨a, retained⟩)
          refine ⟨lifted, ?_, ?_, (sees lifted).mpr ?_⟩
          · apply Finset.mem_filter.mpr
            exact ⟨Finset.mem_univ _, by rw [decoded]; exact selected⟩
          · intro equal
            apply different
            calc
              a = (atomsF lifted).val := decoded.symm
              _ = (atomsF (F.incidence.portAtom p)).val :=
                congrArg (fun b => (atomsF b).val) equal
              _ = M.portAtom (corr p).val := (owner p).symm
          · rwa [decoded]
      have inherited : F.incidence.edgeForm (F.incidence.portEdge p) =
          M.edgeForm (M.portEdge (corr p).val) :=
        (form p).trans (M.portForm_of_intact oldIntact)
      by_cases continues : current.Continues p
      · exact (current.portForm_of_continues currentPreserved continues).trans
          (original.portForm_of_continues originalPreserved
            (continuation.mp continues)).symm
      · rw [current.portForm_of_outer currentPreserved continues,
          original.portForm_of_outer originalPreserved
            (fun h => continues (continuation.mpr h))]
        unfold CutComponent.outerForm
        rw [inherited]
    · have broken : ¬ M.SegmentIntact S (M.portEdge (corr p).val) := by
        rcases samePair p with literal | serial
        · rwa [literal]
        · cases kind : M.atomKind (M.portAtom (portsF p).val) with
          | C =>
              rw [(sameC p kind).1]
              exact intact
          | O =>
              exact fun h => intact ((M.segmentIntact_congr S
                (M.sameMaximalOvSegment_of_serialPortsAt kind serial)).mpr h)
      have inherited : F.incidence.edgeForm (F.incidence.portEdge p) =
          CutComponent.brokenForm M (corr p).val := by
        rw [form p]
        change M.portForm S (corr p).val = CutComponent.brokenForm M (corr p).val
        simp only [RawIncidence.portForm, broken, ite_false, CutComponent.brokenForm]
      obtain ⟨status, endForm⟩ : ∃ status,
          F.incidence.edgeForm (F.incidence.portEdge p) = .nonemptyEnd status := by
        rw [inherited]
        unfold CutComponent.brokenForm
        split_ifs <;> exact ⟨_, rfl⟩
      have noContinuation : ¬ current.Continues p := by
        rintro ⟨a, _, _, visible⟩
        exact F.incidence.not_seesAtom_of_nonemptyEnd wfF.linePathWellFormed
          endForm a visible
      rw [current.portForm_of_outer currentPreserved noContinuation,
        original.portForm_of_dead broken]
      unfold CutComponent.outerForm
      rw [endForm]
      exact endForm.symm.trans inherited
  let restrictedAtoms : {a : F.incidence.Atom // decide (a ∈ T) = true} ≃
      {a : {a : M.Atom // decide (a ∈ Sᶜ) = false} // a.val ∈ A} :=
    atomsF.subtypeEquiv (fun a => by simp [T])
  let atoms : G.incidence.Atom ≃ {a : M.Atom // a ∈ A} :=
    atomsG.trans (restrictedAtoms.trans
      (Equiv.subtypeSubtypeEquivSubtype (fun selected => by simpa using inside selected)))
  let restrictedPorts :
      {p : F.incidence.Port // decide (F.incidence.portAtom p ∈ T) = true} ≃
      {p : {p : M.Port // M.portAtom p ∈ S} // M.portAtom p.val ∈ A} :=
    corr.subtypeEquiv (fun p => by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
      rw [show M.portAtom (corr p).val = (atomsF (F.incidence.portAtom p)).val from owner p])
  let ports : G.incidence.Port ≃ {p : M.Port // M.portAtom p ∈ A} :=
    portsG.trans (restrictedPorts.trans
      (Equiv.subtypeSubtypeEquivSubtype (fun selected => inside selected)))
  have atomsValue (a : G.incidence.Atom) :
      (atoms a).val = (atomsF (atomsG a).val).val := rfl
  have portsValue (p : G.incidence.Port) : (ports p).val = (corr (portsG p).val).val := rfl
  refine ⟨atoms, ports, atomsValue, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    exact (kindG a).trans (kindF (atomsG a).val)
  · intro p
    rw [portsValue, owner, atomsValue, ← ownerG]
  · intro p
    rw [portsValue]
    have selected : F.incidence.portAtom (portsG p).val ∈ T := by
      have property := (portsG p).property
      simpa using property
    exact (formG p).trans
      ((p1218_selectedCut_actual_port_form F.incidence wfF.linePathWellFormed
        wfF.parentAcyclic T selected).trans (pieceForm (portsG p).val))
  · intro p kind
    rw [portsValue]
    exact ⟨(sameC (portsG p).val kind).1,
      (sideG p).trans (sameC (portsG p).val kind).2⟩
  · intro p intact
    rw [portsValue]
    exact sameIntact (portsG p).val intact
  · intro p q
    rw [portsValue, portsValue]
    exact (pairG p q).trans (paired (portsG p).val (portsG q).val)

end Boltzmann.Molecule.RawIncidence
