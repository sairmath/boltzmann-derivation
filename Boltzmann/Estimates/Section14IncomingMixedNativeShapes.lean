module

public import Boltzmann.Molecule.Definition93OrientedTwoAtomBondFixed

/-!
# Actual native carriers for the incoming mixed33A source

The literal F.bottom(slot)=G.top0 cut has free fixed top0 and fixed-tail
TOP0/BOTTOM1. These are complete actual-output carrier classifications,
proved from the existing port transport and unique original bond. No fixed
flag, atom, edge or clock is reversed or retagged.
Consumer: EACH-input incoming33A native source word in14.28/P6.1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.Molecule.Section14IncomingMixedNativeShapes
open Classical
open RawIncidence.OvSegment GeneralCutRaw GeneralCutOriginalFactors
open GeneralCutFixedData GeneralCutArity
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open OrientedTwoAtomBondFixed TerminalFreeFixedEndsAreTop
noncomputable section

private theorem target_slot_edge_decode
    {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (restriction : ComponentRestrictionRealization source target components)
    {atom : target.incidence.Atom}
    (original : source.incidence.Definition73AtomBranchPresentation
      (restriction.atomEquiv.symm atom).val) :
    (∀ slot : Fin 2,
      (restriction.edgeEquiv.symm
        ((restriction.targetAtomBranchPresentation original).bottomEdgeAtSlot slot)).val =
          source.incidence.portEdge (original.bottomPortAtSlot slot)) ∧
    (∀ slot : Fin 2,
      (restriction.edgeEquiv.symm
        ((restriction.targetAtomBranchPresentation original).topEdgeAtSlot slot)).val =
          source.incidence.portEdge (original.topPortAtSlot slot)) := by
  let presentation := restriction.targetAtomBranchPresentation original
  have inverseEdge (port : target.incidence.Port) :
      (restriction.edgeEquiv.symm (target.incidence.portEdge port)).val =
        source.incidence.portEdge (restriction.portEquiv.symm port).val := by
    have mapped := restriction.portEdge_map (restriction.portEquiv.symm port)
    have inverse := congrArg (fun edge => (restriction.edgeEquiv.symm edge).val) mapped
    simpa only [Equiv.apply_symm_apply, Equiv.symm_apply_apply,
      ComponentRestrictionPort.edge] using inverse
  have direct := restriction.targetAtomBranchPresentation_source_direct original
  constructor
  · intro slot
    fin_cases slot
    · exact (inverseEdge presentation.bottomFirst).trans
        (congrArg source.incidence.portEdge direct.1)
    · exact (inverseEdge presentation.bottomSecond).trans
        (congrArg source.incidence.portEdge direct.2.1)
  · intro slot
    fin_cases slot
    · exact (inverseEdge presentation.topFirst).trans
        (congrArg source.incidence.portEdge direct.2.2.1)
    · exact (inverseEdge presentation.topSecond).trans
        (congrArg source.incidence.portEdge direct.2.2.2)

theorem actual_incoming_free_fixed_iff_top_zero
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (other : Fin 2)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot other)
    (atom : (generalCutOutputData data wellFormed {F} true).incidence.Atom)
    (edge : (generalCutOutputData data wellFormed {F} true).incidence.Edge) :
    let wholePresentations := generalCutOriginalBranchPresentationFamily
      wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
    let presentation := generalCutOutputBranchPresentationFamily
      data wellFormed {F} true wholePresentations atom
    edge ∈ (generalCutOutputData data wellFormed {F} true).incidence.fixedEndEdges ↔
      edge = presentation.topEdgeAtSlot 0 := by
  let hp := wellFormed.linePathWellFormed
  let ha := wellFormed.parentAcyclic
  let restriction := generalCutOutputRealization data wellFormed {F} true
  let originalAtom := (generalCutOutputAtomEquiv data wellFormed {F} true atom).val
  have originalAtom_eq : originalAtom = F :=
    Finset.mem_singleton.mp (of_decide_eq_true
      (generalCutOutputAtomEquiv data wellFormed {F} true atom).property)
  let wholePresentations := generalCutOriginalBranchPresentationFamily hp ha {F} presentations
  let presentation := generalCutOutputBranchPresentationFamily
    data wellFormed {F} true wholePresentations atom
  let firstFixed : Definition73FixedEdge data.incidence :=
    ⟨(presentations F).topEdgeAtSlot 0, (fixed_shape _).mpr (Or.inl rfl)⟩
  let named := generalCutEdgeNaming hp ha {F}
    (Sum.inl (originalFixedUntouched hp {F} firstFixed))
  have originalForm : data.incidence.edgeForm firstFixed.val = .nonemptyEnd .fixed :=
    (data.incidence.mem_fixedEndEdges _).mp firstFixed.property
  have first_nonbond : data.incidence.edgeForm
      (data.incidence.portEdge (presentations F).topFirst) ≠ .bond := by
    change data.incidence.edgeForm firstFixed.val ≠ .bond
    rw [originalForm]
    simp
  have top_decode :
      (generalCutOutputEdgeEquiv data wellFormed {F} true
        (presentation.topEdgeAtSlot 0)).val = named := by
    have decoded := (target_slot_edge_decode restriction
      (wholePresentations originalAtom)).2 (0 : Fin 2)
    change (generalCutOutputEdgeEquiv data wellFormed {F} true
      (presentation.topEdgeAtSlot 0)).val =
        (generalCutRaw hp ha {F}).portEdge (presentations originalAtom).topFirst at decoded
    rw [originalAtom_eq] at decoded
    exact decoded.trans (generalCutRaw_inherited_portEdge hp ha {F}
      (presentations F).topFirst first_nonbond)
  have namedForm : (generalCutData data wellFormed {F}).incidence.edgeForm named =
      .nonemptyEnd .fixed :=
    (generalCutRaw_untouched_edgeForm hp ha {F}
      (originalFixedUntouched hp {F} firstFixed)).trans originalForm
  have topFixed : presentation.topEdgeAtSlot 0 ∈
      (generalCutOutputData data wellFormed {F} true).incidence.fixedEndEdges := by
    apply ((generalCutOutputData data wellFormed {F} true).incidence.mem_fixedEndEdges _).mpr
    rw [← generalCutOutputEdgeEquiv_edgeForm data wellFormed {F} true,
      top_decode]
    exact namedForm
  change edge ∈ (generalCutOutputData data wellFormed {F} true).incidence.fixedEndEdges ↔
    edge = presentation.topEdgeAtSlot 0
  constructor
  · intro fixed
    let wholeEdge := (generalCutOutputEdgeEquiv data wellFormed {F} true edge).val
    have wholeFixed : wholeEdge ∈ (generalCutData data wellFormed {F}).incidence.fixedEndEdges :=
      (generalCutOutputEdgeEquiv_fixed_iff data wellFormed {F} true edge).mp fixed
    have wholeFree : GeneralCutEdgeFree data wellFormed {F} wholeEdge :=
      of_decide_eq_true (generalCutOutputEdgeEquiv_allocation data wellFormed {F} true edge)
    obtain ⟨original, inherited⟩ := generalCut_free_fixed_inherited
      data wellFormed {F} wholeEdge wholeFixed wholeFree
    rcases (fixed_shape original.val).mp original.property with first | second
    · have same : original = firstFixed := Subtype.ext first
      rw [same] at inherited
      apply (generalCutOutputEdgeEquiv data wellFormed {F} true).injective
      apply Subtype.ext
      exact inherited.symm.trans top_decode.symm
    · let port := (presentations G).bottomPortAtSlot other
      have originalIncident : data.incidence.portEdge port = original.val := second.symm
      have wholeIncident : (generalCutData data wellFormed {F}).incidence.portEdge port =
          wholeEdge := by
        rw [← inherited]
        exact (generalCutRaw_untouched_fiber hp ha {F}
          (originalFixedUntouched hp {F} original) port).mpr originalIncident
      have selected := wholeFree port wholeIncident
      have owner := ((data.incidence.mem_bottomPortsAt G port).mp
        ((presentations G).bottomPortAtSlot_mem other)).1
      rw [owner] at selected
      exact False.elim (different (Finset.mem_singleton.mp selected).symm)
  · rintro rfl
    exact topFixed

private theorem original_fixed_port
    (data : MoleculeData) (wf : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (slot : Fin 2) (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge, data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (p F).bottomEdgeAtSlot slot = bond)
    (secondBond : (p G).topEdgeAtSlot 0 = bond)
    (fixedShape : ∀ edge, edge ∈ data.incidence.fixedEndEdges ↔
      edge = (p F).topEdgeAtSlot 0 ∨ edge = (p G).bottomEdgeAtSlot 1)
    (port : data.incidence.Port) (owner : data.incidence.portAtom port = G) :
    (generalCutData data wf {F}).incidence.edgeForm
      ((generalCutData data wf {F}).incidence.portEdge port) = .nonemptyEnd .fixed ↔
      port = (p G).topPortAtSlot 0 ∨ port = (p G).bottomPortAtSlot 1 := by
  let hp := wf.linePathWellFormed
  let ha := wf.parentAcyclic
  by_cases isBond : data.incidence.edgeForm (data.incidence.portEdge port) = .bond
  · have incident := uniqueBond _ isBond
    have fixed := unselected_bond_port_fixed_of_uniqueBond data wf {F} bond uniqueBond
      ((p F).bottomPortAtSlot slot) port isBond (firstBond.trans incident.symm)
      (Finset.mem_singleton.mpr (((data.incidence.mem_bottomPortsAt F _).mp
        ((p F).bottomPortAtSlot_mem slot)).1))
      (by simpa only [owner, Finset.mem_singleton] using Ne.symm different)
    have same : port = (p G).topPortAtSlot 0 := by
      cases side : data.incidence.portSide port with
      | top =>
          apply Finset.card_le_one_iff.mp
            (le_of_eq (hp.bondOrientation.topPort_card bond bondForm))
          · exact (data.incidence.mem_portsOfEdgeOnSide bond .top port).mpr ⟨incident, side⟩
          · exact (data.incidence.mem_portsOfEdgeOnSide bond .top _).mpr
              ⟨secondBond, ((data.incidence.mem_topPortsAt G _).mp
                ((p G).topPortAtSlot_mem 0)).2⟩
      | bottom =>
          have left := (data.incidence.mem_portsOfEdgeOnSide bond .bottom port).mpr ⟨incident, side⟩
          have right := (data.incidence.mem_portsOfEdgeOnSide bond .bottom _).mpr
            ⟨firstBond, ((data.incidence.mem_bottomPortsAt F _).mp
              ((p F).bottomPortAtSlot_mem slot)).2⟩
          have equal := (Finset.card_le_one_iff.mp
            (le_of_eq (hp.bondOrientation.bottomPort_card bond bondForm))) left right
          have owners := congrArg data.incidence.portAtom equal
          rw [owner, ((data.incidence.mem_bottomPortsAt F _).mp
            ((p F).bottomPortAtSlot_mem slot)).1] at owners
          exact False.elim (different owners.symm)
    exact ⟨fun _ => Or.inl same, fun _ => fixed⟩
  · change (generalCutRaw hp ha {F}).edgeForm
        ((generalCutRaw hp ha {F}).portEdge port) = .nonemptyEnd .fixed ↔ _
    rw [generalCutRaw_inherited_portForm hp ha {F} port isBond]
    constructor
    · intro fixed
      rcases (fixedShape _).mp ((data.incidence.mem_fixedEndEdges _).mpr fixed) with first | second
      · have same := data.incidence.nonemptyEnd_unique_port hp fixed rfl first.symm
        have owners := congrArg data.incidence.portAtom same
        change data.incidence.portAtom port = data.incidence.portAtom (p F).topFirst at owners
        rw [owner, ((data.incidence.mem_topPortsAt F _).mp (p F).topFirst_mem).1] at owners
        exact False.elim (different owners.symm)
      · exact Or.inr (data.incidence.nonemptyEnd_unique_port hp fixed rfl second.symm)
    · rintro (rfl | rfl)
      · exact False.elim (isBond (by change data.incidence.edgeForm ((p G).topEdgeAtSlot 0) = .bond; rw [secondBond, bondForm]))
      · exact (data.incidence.mem_fixedEndEdges _).mp ((fixedShape _).mpr (Or.inr rfl))

/-- The SAME actual fixed output has its literal mixed top0/bottom1
boundary, including every fixed edge of that output. -/
theorem actual_incoming_fixed_tail_boundary
    (data : MoleculeData) (wf : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (slot : Fin 2) (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge, data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (p F).bottomEdgeAtSlot slot = bond)
    (secondBond : (p G).topEdgeAtSlot 0 = bond)
    (fixedShape : ∀ edge, edge ∈ data.incidence.fixedEndEdges ↔
      edge = (p F).topEdgeAtSlot 0 ∨ edge = (p G).bottomEdgeAtSlot 1)
    (atom : (generalCutOutputData data wf {F} false).incidence.Atom) :
    let wholeP := generalCutOriginalBranchPresentationFamily
      wf.linePathWellFormed wf.parentAcyclic {F} p
    let native := generalCutOutputBranchPresentationFamily data wf {F} false wholeP atom
    ∀ edge : (generalCutOutputData data wf {F} false).incidence.Edge,
      edge ∈ (generalCutOutputData data wf {F} false).incidence.fixedEndEdges ↔
        edge = native.topEdgeAtSlot 0 ∨ edge = native.bottomEdgeAtSlot 1 := by
  intro wholeP native edge
  let output := generalCutOutputData data wf {F} false
  let restriction := generalCutOutputRealization data wf {F} false
  let originalAtom := (generalCutOutputAtomEquiv data wf {F} false atom).val
  have atG : originalAtom = G := by
    have absent := of_decide_eq_false (generalCutOutputAtomEquiv data wf {F} false atom).property
    rcases exhaustive originalAtom with first | second
    · exact False.elim (absent (Finset.mem_singleton.mpr first))
    · exact second
  have direct := restriction.targetAtomBranchPresentation_source_direct (wholeP originalAtom)
  have topRead : (generalCutOutputPortEquiv data wf {F} false native.topFirst).val =
      (p G).topFirst := by
    change (restriction.portEquiv.symm native.topFirst).val = (p G).topFirst
    exact direct.2.2.1.trans (by change (p originalAtom).topFirst = (p G).topFirst; rw [atG])
  have bottomRead : (generalCutOutputPortEquiv data wf {F} false native.bottomSecond).val =
      (p G).bottomSecond := by
    change (restriction.portEquiv.symm native.bottomSecond).val = (p G).bottomSecond
    exact direct.2.1.trans (by change (p originalAtom).bottomSecond = (p G).bottomSecond; rw [atG])
  have portIff (port : output.incidence.Port) :
      output.incidence.edgeForm (output.incidence.portEdge port) = .nonemptyEnd .fixed ↔
        port = native.topFirst ∨ port = native.bottomSecond := by
    let original := (generalCutOutputPortEquiv data wf {F} false port).val
    have owner : data.incidence.portAtom original = G := by
      have absent := of_decide_eq_false (generalCutOutputPortEquiv data wf {F} false port).property
      rcases exhaustive (data.incidence.portAtom original) with first | second
      · exact False.elim (absent (Finset.mem_singleton.mpr first))
      · exact second
    have inverseEdge : (generalCutOutputEdgeEquiv data wf {F} false
        (output.incidence.portEdge port)).val =
        (generalCutData data wf {F}).incidence.portEdge original := by
      change (restriction.edgeEquiv.symm (output.incidence.portEdge port)).val =
        (generalCutData data wf {F}).incidence.portEdge (restriction.portEquiv.symm port).val
      have mapped := restriction.portEdge_map (restriction.portEquiv.symm port)
      have inverse := congrArg (fun value => (restriction.edgeEquiv.symm value).val) mapped
      simpa only [Equiv.apply_symm_apply, Equiv.symm_apply_apply, ComponentRestrictionPort.edge] using inverse
    rw [← generalCutOutputEdgeEquiv_edgeForm data wf {F} false, inverseEdge,
      original_fixed_port data wf F G different p slot bond bondForm uniqueBond
        firstBond secondBond fixedShape original owner]
    have top : original = (p G).topPortAtSlot 0 ↔ port = native.topFirst := by
      constructor
      · intro equal
        apply (generalCutOutputPortEquiv data wf {F} false).injective
        exact Subtype.ext (equal.trans topRead.symm)
      · rintro rfl
        exact topRead
    have bottom : original = (p G).bottomPortAtSlot 1 ↔ port = native.bottomSecond := by
      constructor
      · intro equal
        apply (generalCutOutputPortEquiv data wf {F} false).injective
        exact Subtype.ext (equal.trans bottomRead.symm)
      · rintro rfl
        exact bottomRead
    exact or_congr top bottom
  change edge ∈ output.incidence.fixedEndEdges ↔ _
  constructor
  · intro fixed
    have form := (output.incidence.mem_fixedEndEdges edge).mp fixed
    have nonempty : (output.incidence.portsOfEdge edge).Nonempty := by
      apply Finset.card_pos.mp
      rw [(generalCutOutputData_wellFormed data wf {F} false).linePathWellFormed.nonemptyEndArity
        edge .fixed form]
      decide
    obtain ⟨port, member⟩ := nonempty
    have incident := (output.incidence.mem_portsOfEdge edge port).mp member
    rcases (portIff port).mp (by rw [incident]; exact form) with first | second
    · exact Or.inl (incident.symm.trans (congrArg output.incidence.portEdge first))
    · exact Or.inr (incident.symm.trans (congrArg output.incidence.portEdge second))
  · rintro (rfl | rfl)
    · exact (output.incidence.mem_fixedEndEdges _).mpr ((portIff native.topFirst).mpr (Or.inl rfl))
    · exact (output.incidence.mem_fixedEndEdges _).mpr ((portIff native.bottomSecond).mpr (Or.inr rfl))


private theorem output_no_empty
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (selection : Finset data.incidence.Atom)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (side : Bool)
    (edge : (generalCutOutputData data wellFormed selection side).incidence.Edge) :
    (generalCutOutputData data wellFormed selection side).incidence.edgeForm edge ≠ .emptyEnd := by
  have whole : ∀ cutEdge : (generalCutData data wellFormed selection).incidence.Edge,
      (generalCutData data wellFormed selection).incidence.edgeForm cutEdge ≠ .emptyEnd := by
    intro cutEdge
    obtain ⟨untouched | ⟨edgeClass, localEdge⟩, rfl⟩ :=
      (generalCutEdgeNaming wellFormed.linePathWellFormed
        wellFormed.parentAcyclic selection).surjective cutEdge
    · change (generalCutRaw wellFormed.linePathWellFormed
        wellFormed.parentAcyclic selection).edgeForm
          (generalCutEdgeNaming wellFormed.linePathWellFormed
            wellFormed.parentAcyclic selection (Sum.inl untouched)) ≠ .emptyEnd
      rw [generalCutRaw_untouched_edgeForm]
      exact noEmpty untouched.val
    · exact generalCutRaw_affected_not_empty wellFormed.linePathWellFormed
        wellFormed.parentAcyclic selection edgeClass localEdge
  intro empty
  exact whole (generalCutOutputEdgeEquiv data wellFormed selection side edge).val
    ((generalCutOutputEdgeEquiv_edgeForm data wellFormed selection side edge).trans empty)

private theorem single_atom_top_shape
    {M : RawIncidence} (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (atom : M.Atom) (onlyAtom : ∀ other : M.Atom, other = atom)
    (noEmpty : ∀ edge : M.Edge, M.edgeForm edge ≠ .emptyEnd)
    (presentation : M.Definition73AtomBranchPresentation atom) (edge : M.Edge) :
    M.IsTopEnd edge ↔
      edge = presentation.topEdgeAtSlot 0 ∨ edge = presentation.topEdgeAtSlot 1 := by
  have notBond (other : M.Edge) : M.edgeForm other ≠ .bond := by
    intro form
    let bond : M.BondEdge := ⟨other, form⟩
    have parent : M.Parent (hpath.bondOrientation.parentAtom bond)
        (hpath.bondOrientation.childAtom bond) :=
      ⟨other, hpath.bondOrientation.parentVia_endpoints bond⟩
    exact hacyclic.parent_ne parent
      ((onlyAtom _).trans (onlyAtom _).symm)
  have endMember (other : M.Edge) : other ∈ M.endEdges := by
    rw [M.mem_endEdges]
    cases form : M.edgeForm other with
    | bond => exact False.elim (notBond other form)
    | nonemptyEnd status => cases status <;> simp
    | emptyEnd => simp
  constructor
  · intro top
    rcases ((M.isTopEnd_iff edge).mp top).2 with empty | ⟨port, member, side⟩
    · exact False.elim (noEmpty edge empty)
    · have portMember := (M.mem_topPortsAt atom port).mpr ⟨onlyAtom _, side⟩
      have incident := (M.mem_portsOfEdge edge port).mp member
      rcases presentation.top_exhaustive port portMember with first | second
      · exact Or.inl (incident.symm.trans (congrArg M.portEdge first))
      · exact Or.inr (incident.symm.trans (congrArg M.portEdge second))
  · rintro (rfl | rfl)
    · exact (M.isTopEnd_iff _).mpr
        ⟨endMember _, Or.inr ⟨presentation.topFirst,
          (M.mem_portsOfEdge _ _).mpr rfl,
          ((M.mem_topPortsAt atom _).mp presentation.topFirst_mem).2⟩⟩
    · exact (M.isTopEnd_iff _).mpr
        ⟨endMember _, Or.inr ⟨presentation.topSecond,
          (M.mem_portsOfEdge _ _).mpr rfl,
          ((M.mem_topPortsAt atom _).mp presentation.topSecond_mem).2⟩⟩

/-- The actual incoming free singleton has exactly its two top slots.
This supplies the original complementary-volume source of its native law. -/
theorem actual_incoming_free_top_shape
    (data : MoleculeData) (wf : data.WellFormed)
    (F : data.incidence.Atom)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (atom : (generalCutOutputData data wf {F} true).incidence.Atom)
    (p : (generalCutOutputData data wf {F} true).incidence.Definition73AtomBranchPresentation atom)
    (edge : (generalCutOutputData data wf {F} true).incidence.Edge) :
    (generalCutOutputData data wf {F} true).incidence.IsTopEnd edge ↔
      edge = p.topEdgeAtSlot 0 ∨ edge = p.topEdgeAtSlot 1 := by
  have only : ∀ other : (generalCutOutputData data wf {F} true).incidence.Atom, other = atom := by
    intro other
    apply (generalCutOutputAtomEquiv data wf {F} true).injective
    apply Subtype.ext
    exact (Finset.mem_singleton.mp (of_decide_eq_true
      (generalCutOutputAtomEquiv data wf {F} true other).property)).trans
      (Finset.mem_singleton.mp (of_decide_eq_true
        (generalCutOutputAtomEquiv data wf {F} true atom).property)).symm
  exact single_atom_top_shape (generalCutOutputData_wellFormed data wf {F} true).linePathWellFormed
    (generalCutOutputData_wellFormed data wf {F} true).parentAcyclic atom only
    (output_no_empty data wf {F} noEmpty true) p edge

end
end Boltzmann.Molecule.Section14IncomingMixedNativeShapes
