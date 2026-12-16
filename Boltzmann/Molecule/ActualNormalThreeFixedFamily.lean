module

public import Boltzmann.Molecule.Definition812GeneralCutOutputFactors
public import Boltzmann.Molecule.Definition93OrientedTwoAtomCutCarriers
public import Boltzmann.Molecule.Definition93OriginalFixedPortPresentation
public import Boltzmann.Molecule.Cutting.Elementary
public import Boltzmann.Molecule.OSurgery

/-!
# The genuine fixed-first family of an actual co-singleton normal O

The whole-{3} hypothesis concerns THIS fixed output of the cut selecting
every atom except the certified deletion site. Its single atom decodes to
that actual O site. Its degree supplies one literal fixed port; the native
presentation places this port in slot0 on its unchanged original side.
Both complete two-end carriers are proved for that SAME presentation.

No fixed-side orientation, no-empty premise, slot alignment, source law,
phase parameter, dimension, epsilon or observable is supplied. Empty edges
are excluded only from the actual fixed allocation; all original and newly
created empty components of the free output remain untouched. This is the
finite geometry for the retained bottom/top kernel, not its source identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNormalThreeFixedFamily

open Classical
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors

noncomputable section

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
    exact hacyclic.parent_ne parent ((onlyAtom _).trans (onlyAtom _).symm)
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
        ⟨endMember _, Or.inr ⟨presentation.topPortAtSlot 0,
          (M.mem_portsOfEdge _ _).mpr rfl,
          ((M.mem_topPortsAt atom _).mp (presentation.topPortAtSlot_mem 0)).2⟩⟩
    · exact (M.isTopEnd_iff _).mpr
        ⟨endMember _, Or.inr ⟨presentation.topPortAtSlot 1,
          (M.mem_portsOfEdge _ _).mpr rfl,
          ((M.mem_topPortsAt atom _).mp (presentation.topPortAtSlot_mem 1)).2⟩⟩

/-- Choose the actual sole O atom and a genuine family whose unique fixed
port occupies slot0 at its actual top or bottom side. Every end carrier
and the exact deleted-site atom decoder are proved before analytic inputs. -/
theorem exists_fixed_family_and_carriers
    {source target : MoleculeData} (deletion : ODeletion source target)
    (shape : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree
        Finset.univ Finset.univ) :
    let output := generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false
    ∃ (atom : output.incidence.Atom) (port : output.incidence.Port)
      (presentations : output.incidence.Definition73AtomBranchPresentationFamily),
      output.incidence.atomCount = 1 ∧
      (∀ other : output.incidence.Atom, other = atom) ∧
      (generalCutOutputAtomEquiv source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) false atom).val = deletion.site.atom ∧
      output.incidence.atomKind atom = .O ∧
      output.incidence.portAtom port = atom ∧
      output.incidence.edgeForm (output.incidence.portEdge port) = .nonemptyEnd .fixed ∧
      (∀ other : output.incidence.Port,
        output.incidence.edgeForm (output.incidence.portEdge other) = .nonemptyEnd .fixed ↔
          other = port) ∧
      ((output.incidence.portSide port = .top ∧
        (presentations atom).topPortAtSlot 0 = port ∧
        (∀ edge : output.incidence.Edge, edge ∈ output.incidence.fixedEndEdges ↔
          edge = (presentations atom).topEdgeAtSlot 0)) ∨
       (output.incidence.portSide port = .bottom ∧
        (presentations atom).bottomPortAtSlot 0 = port ∧
        (∀ edge : output.incidence.Edge, edge ∈ output.incidence.fixedEndEdges ↔
          edge = (presentations atom).bottomEdgeAtSlot 0))) ∧
      (∀ edge : output.incidence.Edge, output.incidence.IsBottomEnd edge ↔
        edge = (presentations atom).bottomEdgeAtSlot 0 ∨
          edge = (presentations atom).bottomEdgeAtSlot 1) ∧
      (∀ edge : output.incidence.Edge, output.incidence.IsTopEnd edge ↔
        edge = (presentations atom).topEdgeAtSlot 0 ∨
          edge = (presentations atom).topEdgeAtSlot 1) := by
  classical
  let selection := Finset.univ.erase deletion.site.atom
  let output := generalCutOutputData source deletion.sourceWellFormed selection false
  let M := output.incidence
  have wf : output.WellFormed :=
    generalCutOutputData_wellFormed source deletion.sourceWellFormed selection false
  obtain ⟨atom, allAtoms, degree⟩ := shape
  change M.pieceDegree Finset.univ Finset.univ atom = 3 at degree
  have onlyAtom (other : M.Atom) : other = atom := by
    have member := Finset.mem_univ other
    rw [allAtoms] at member
    exact Finset.mem_singleton.mp member
  have cardinal : Fintype.card M.Atom = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨atom, onlyAtom⟩
  have one : M.atomCount = 1 := by
    simpa only [Identity.card] using cardinal
  let decoded := generalCutOutputAtomEquiv source deletion.sourceWellFormed selection false atom
  have original : decoded.val = deletion.site.atom := by
    have outside := of_decide_eq_false decoded.property
    by_contra different
    exact outside (Finset.mem_erase.mpr ⟨different, Finset.mem_univ _⟩)
  have kind : M.atomKind atom = .O := by
    have read := generalCutOutput_atomKind source deletion.sourceWellFormed selection false atom
    change M.atomKind atom = source.incidence.atomKind decoded.val at read
    rw [original, deletion.site.isO] at read
    exact read
  have noEmpty (edge : M.Edge) : M.edgeForm edge ≠ .emptyEnd := by
    intro empty
    let whole := generalCutOutputEdgeEquiv source deletion.sourceWellFormed selection false edge
    have wholeEmpty : (generalCutData source deletion.sourceWellFormed selection).incidence.edgeForm
        whole.val = .emptyEnd :=
      (generalCutOutputEdgeEquiv_edgeForm source deletion.sourceWellFormed selection false edge).trans empty
    exact (of_decide_eq_false whole.property)
      (generalCutEdgeFree_of_emptyEnd source deletion.sourceWellFormed selection whole.val wholeEmpty)
  have balance := M.pieceDegree_add_card_fixedPiecePortsAt
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts Finset.univ Finset.univ atom
  have fixedCard : (M.fixedPiecePortsAt Finset.univ Finset.univ atom).card = 1 := by omega
  obtain ⟨port, singleton⟩ := Finset.card_eq_one.mp fixedCard
  have whole (other : M.Port) :
      other ∈ M.fixedPiecePortsAt Finset.univ Finset.univ atom ↔
        M.portAtom other = atom ∧ M.edgeForm (M.portEdge other) = .nonemptyEnd .fixed := by
    rw [M.mem_fixedPiecePortsAt,
      M.piecePortForm_of_inside (M.segmentIntact_univ _) (M.segmentIntact_univ _)]
  have member : port ∈ M.fixedPiecePortsAt Finset.univ Finset.univ atom := by
    rw [singleton]
    exact Finset.mem_singleton_self port
  obtain ⟨atAtom, fixedForm⟩ := (whole port).mp member
  have uniqueFixed (other : M.Port) :
      M.edgeForm (M.portEdge other) = .nonemptyEnd .fixed ↔ other = port := by
    constructor
    · intro fixed
      have belongs := (whole other).mpr ⟨onlyAtom _, fixed⟩
      rw [singleton] at belongs
      exact Finset.mem_singleton.mp belongs
    · intro equal
      simpa only [equal] using fixedForm
  have fixedCarrier (edge : M.Edge) :
      edge ∈ M.fixedEndEdges ↔ edge = M.portEdge port := by
    constructor
    · intro fixed
      have form := (M.mem_fixedEndEdges edge).mp fixed
      have arity := wf.linePathWellFormed.nonemptyEndArity edge .fixed form
      obtain ⟨other, belongs⟩ := Finset.card_pos.mp
        (by rw [arity]; exact Nat.zero_lt_one : 0 < (M.portsOfEdge edge).card)
      have edgeRead := (M.mem_portsOfEdge edge other).mp belongs
      have otherFixed : M.edgeForm (M.portEdge other) = .nonemptyEnd .fixed := by
        rw [edgeRead]
        exact form
      exact edgeRead.symm.trans (congrArg M.portEdge ((uniqueFixed other).mp otherFixed))
    · intro equal
      exact (M.mem_fixedEndEdges edge).mpr (equal.symm ▸ fixedForm)
  obtain ⟨presentation, anchor⟩ := OriginalFixedPortPresentation.exists_presentation_at_port
    M wf.linePathWellFormed wf.atomsHaveTwoBottomPorts atom port (M.portSide port) atAtom rfl 0
  let base : M.Definition73AtomBranchPresentationFamily := fun other =>
    (RawIncidence.Definition73AtomBranchPresentation.nonempty M
      wf.linePathWellFormed wf.atomsHaveTwoBottomPorts other).some
  let presentations : M.Definition73AtomBranchPresentationFamily :=
    Function.update base atom presentation
  have atActual : presentations atom = presentation := Function.update_self atom presentation base
  have anchored :
      (if M.portSide port = .bottom then (presentations atom).bottomPortAtSlot 0
        else (presentations atom).topPortAtSlot 0) = port := by
    rw [atActual]
    exact anchor
  refine ⟨atom, port, presentations, one, onlyAtom, original, kind, atAtom,
    fixedForm, uniqueFixed, ?_, ?_, ?_⟩
  · cases side : M.portSide port with
    | top =>
        have read : (presentations atom).topPortAtSlot 0 = port := by
          simpa only [side, reduceCtorEq, ite_false] using anchored
        have edgeRead : (presentations atom).topEdgeAtSlot 0 = M.portEdge port :=
          congrArg M.portEdge read
        refine Or.inl ⟨rfl, read, ?_⟩
        intro edge
        change edge ∈ M.fixedEndEdges ↔ edge = (presentations atom).topEdgeAtSlot 0
        simpa only [edgeRead] using fixedCarrier edge
    | bottom =>
        have read : (presentations atom).bottomPortAtSlot 0 = port := by
          simpa only [side, ite_true] using anchored
        have edgeRead : (presentations atom).bottomEdgeAtSlot 0 = M.portEdge port :=
          congrArg M.portEdge read
        refine Or.inr ⟨rfl, read, ?_⟩
        intro edge
        change edge ∈ M.fixedEndEdges ↔ edge = (presentations atom).bottomEdgeAtSlot 0
        simpa only [edgeRead] using fixedCarrier edge
  · intro edge
    exact OrientedTwoAtomCutCarriers.single_atom_bottom_shape wf.linePathWellFormed
      wf.parentAcyclic atom onlyAtom noEmpty (presentations atom) edge
  · intro edge
    exact single_atom_top_shape wf.linePathWellFormed wf.parentAcyclic
      atom onlyAtom noEmpty (presentations atom) edge

end

end Boltzmann.Molecule.ActualNormalThreeFixedFamily
