module

public import Boltzmann.Molecule.Definition93OrientedTwoAtomBondFixed

/-!
# Literal mixed fixed boundary of the actual outgoing fixed tail

For the actual cut selecting F, with the original bond F.top(slot)=G.bottom0
and original fixed labels F.bottom0/G.top1, the complete actual fixed output
has precisely G.bottom0 and G.top1 fixed. The proof uses the original
unique bond and the same transported branch presentation. It neither moves
a fixed flag nor replaces the actual fixed output by an O-deleted strand.
Empty original edges remain on the actual free side. No source law or
pointwise conditional identity is assumed or concluded here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule
open RawIncidence.OvSegment GeneralCutRaw GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open OrientedTwoAtomBondFixed

noncomputable section

private theorem original_fixed_port
    (data : MoleculeData) (wf : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (slot : Fin 2) (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge, data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (p F).topEdgeAtSlot slot = bond)
    (secondBond : (p G).bottomEdgeAtSlot 0 = bond)
    (fixedShape : ∀ edge, edge ∈ data.incidence.fixedEndEdges ↔
      edge = (p F).bottomEdgeAtSlot 0 ∨ edge = (p G).topEdgeAtSlot 1)
    (port : data.incidence.Port) (owner : data.incidence.portAtom port = G) :
    (generalCutData data wf {F}).incidence.edgeForm
      ((generalCutData data wf {F}).incidence.portEdge port) = .nonemptyEnd .fixed ↔
      port = (p G).bottomPortAtSlot 0 ∨ port = (p G).topPortAtSlot 1 := by
  let hp := wf.linePathWellFormed
  let ha := wf.parentAcyclic
  by_cases isBond : data.incidence.edgeForm (data.incidence.portEdge port) = .bond
  · have incident := uniqueBond _ isBond
    have fixed := unselected_bond_port_fixed_of_uniqueBond data wf {F} bond uniqueBond
      ((p F).topPortAtSlot slot) port isBond (firstBond.trans incident.symm)
      (Finset.mem_singleton.mpr (((data.incidence.mem_topPortsAt F _).mp
        ((p F).topPortAtSlot_mem slot)).1))
      (by simpa only [owner, Finset.mem_singleton] using Ne.symm different)
    have same : port = (p G).bottomPortAtSlot 0 := by
      cases side : data.incidence.portSide port with
      | bottom =>
          apply Finset.card_le_one_iff.mp
            (le_of_eq (hp.bondOrientation.bottomPort_card bond bondForm))
          · exact (data.incidence.mem_portsOfEdgeOnSide bond .bottom port).mpr ⟨incident, side⟩
          · exact (data.incidence.mem_portsOfEdgeOnSide bond .bottom _).mpr
              ⟨secondBond, ((data.incidence.mem_bottomPortsAt G _).mp
                ((p G).bottomPortAtSlot_mem 0)).2⟩
      | top =>
          have left := (data.incidence.mem_portsOfEdgeOnSide bond .top port).mpr ⟨incident, side⟩
          have right := (data.incidence.mem_portsOfEdgeOnSide bond .top _).mpr
            ⟨firstBond, ((data.incidence.mem_topPortsAt F _).mp
              ((p F).topPortAtSlot_mem slot)).2⟩
          have equal := (Finset.card_le_one_iff.mp
            (le_of_eq (hp.bondOrientation.topPort_card bond bondForm))) left right
          have owners := congrArg data.incidence.portAtom equal
          rw [owner, ((data.incidence.mem_topPortsAt F _).mp
            ((p F).topPortAtSlot_mem slot)).1] at owners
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
        change data.incidence.portAtom port = data.incidence.portAtom (p F).bottomFirst at owners
        rw [owner, ((data.incidence.mem_bottomPortsAt F _).mp (p F).bottomFirst_mem).1] at owners
        exact False.elim (different owners.symm)
      · exact Or.inr (data.incidence.nonemptyEnd_unique_port hp fixed rfl second.symm)
    · rintro (rfl | rfl)
      · exact False.elim (isBond (by change data.incidence.edgeForm ((p G).bottomEdgeAtSlot 0) = .bond; rw [secondBond, bondForm]))
      · exact (data.incidence.mem_fixedEndEdges _).mp ((fixedShape _).mpr (Or.inr rfl))

/-- The SAME actual fixed output has its literal mixed bottom0/top1
boundary, including every fixed edge of that output. -/
theorem q1217_actual_outgoing_mixed_fixed_tail_boundary
    (data : MoleculeData) (wf : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (slot : Fin 2) (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge, data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (p F).topEdgeAtSlot slot = bond)
    (secondBond : (p G).bottomEdgeAtSlot 0 = bond)
    (fixedShape : ∀ edge, edge ∈ data.incidence.fixedEndEdges ↔
      edge = (p F).bottomEdgeAtSlot 0 ∨ edge = (p G).topEdgeAtSlot 1)
    (atom : (generalCutOutputData data wf {F} false).incidence.Atom) :
    let wholeP := generalCutOriginalBranchPresentationFamily
      wf.linePathWellFormed wf.parentAcyclic {F} p
    let native := generalCutOutputBranchPresentationFamily data wf {F} false wholeP atom
    ∀ edge : (generalCutOutputData data wf {F} false).incidence.Edge,
      edge ∈ (generalCutOutputData data wf {F} false).incidence.fixedEndEdges ↔
        edge = native.bottomEdgeAtSlot 0 ∨ edge = native.topEdgeAtSlot 1 := by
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
  have bottomRead : (generalCutOutputPortEquiv data wf {F} false native.bottomFirst).val =
      (p G).bottomFirst := by
    change (restriction.portEquiv.symm native.bottomFirst).val = (p G).bottomFirst
    exact direct.1.trans (by change (p originalAtom).bottomFirst = (p G).bottomFirst; rw [atG])
  have topRead : (generalCutOutputPortEquiv data wf {F} false native.topSecond).val =
      (p G).topSecond := by
    change (restriction.portEquiv.symm native.topSecond).val = (p G).topSecond
    exact direct.2.2.2.trans (by change (p originalAtom).topSecond = (p G).topSecond; rw [atG])
  have portIff (port : output.incidence.Port) :
      output.incidence.edgeForm (output.incidence.portEdge port) = .nonemptyEnd .fixed ↔
        port = native.bottomFirst ∨ port = native.topSecond := by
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
    have bottom : original = (p G).bottomPortAtSlot 0 ↔ port = native.bottomFirst := by
      constructor
      · intro equal
        apply (generalCutOutputPortEquiv data wf {F} false).injective
        exact Subtype.ext (equal.trans bottomRead.symm)
      · rintro rfl
        exact bottomRead
    have top : original = (p G).topPortAtSlot 1 ↔ port = native.topSecond := by
      constructor
      · intro equal
        apply (generalCutOutputPortEquiv data wf {F} false).injective
        exact Subtype.ext (equal.trans topRead.symm)
      · rintro rfl
        exact topRead
    exact or_congr bottom top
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
    · exact (output.incidence.mem_fixedEndEdges _).mpr ((portIff native.bottomFirst).mpr (Or.inl rfl))
    · exact (output.incidence.mem_fixedEndEdges _).mpr ((portIff native.topSecond).mpr (Or.inr rfl))

end

end Boltzmann.HardSphere
