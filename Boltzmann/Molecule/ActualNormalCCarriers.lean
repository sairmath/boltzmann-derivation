module

public import Boltzmann.Molecule.Definition812GeneralCutOutputFactors
public import Boltzmann.Molecule.Definition93OrientedTwoAtomCutCarriers
public import Boltzmann.Molecule.Definition93OriginalFixedPortPresentation
public import Boltzmann.Molecule.Cutting.Elementary
public import Boltzmann.Molecule.ActualCutCreatedSimplePair

/-!
# Actual pendant-C carriers of a co-singleton normal-three cut

The omitted original atom is C, not an O deletion site. For THIS cut's
whole normal-three fixed output, choose the unique fixed port and a genuine
fixed-first family on its actual unchanged side. Every fixed-output free
port is proved inherited from an original free nonbond end, while its
fixed port comes from an original bond.

The critical converse uses the existing actual internal-copy producer:
an affected nonfixed edge allocated to the omitted singleton would create
an omitted O atom, contradicting the actual C kind. No pendant geometry,
source equality, owner alignment or absence of original empty components
is assumed. This is finite geometry only, not the C source insertion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNormalCCarriers

open Classical
open RawIncidence.OvSegment AffectedSegmentPorts GeneralCutRaw GeneralCutLinePath
open GeneralCutStarData
open ActualCutCopyStarCoverage ActualCutCreatedSimplePair
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors

noncomputable section

/-- At the omitted C atom, a free cut port must be an inherited original
free end. An affected free edge on the fixed side would produce an actual
omitted O atom, not merely a possible O-shaped local model. -/
theorem cut_port_free_iff_original
    (source : MoleculeData) (wellFormed : source.WellFormed)
    (site : source.incidence.Atom) (siteKind : source.incidence.atomKind site = .C)
    (port : source.incidence.Port) (atSite : source.incidence.portAtom port = site) :
    let selection := Finset.univ.erase site
    let whole := (generalCutData source wellFormed selection).incidence
    whole.edgeForm (whole.portEdge port) = .nonemptyEnd .free ↔
      source.incidence.edgeForm (source.incidence.portEdge port) = .nonemptyEnd .free := by
  classical
  intro selection whole
  constructor
  · intro free
    by_cases affected : OriginalPortAffected wellFormed.linePathWellFormed selection port
    · let block : AffectedOriginalPortBlocks wellFormed.linePathWellFormed selection :=
        ⟨⟨source.incidence.maximalOvSegmentOf (source.incidence.portEdge port), affected.2⟩,
          affectedPortInCanonicalSegment wellFormed.linePathWellFormed selection port affected⟩
      let localEdge := affectedClassPortEdge wellFormed.linePathWellFormed
        wellFormed.parentAcyclic selection block.1 block.2
      have edgeRead : whole.portEdge port =
          generalCutEdgeNaming wellFormed.linePathWellFormed wellFormed.parentAcyclic
            selection (Sum.inr ⟨block.1, localEdge⟩) :=
        generalCutRaw_portEdge_affected wellFormed.linePathWellFormed
          wellFormed.parentAcyclic selection block
      have form : generalCutCarrierEdgeForm wellFormed.linePathWellFormed
          wellFormed.parentAcyclic selection (Sum.inr ⟨block.1, localEdge⟩) =
          .nonemptyEnd .free := by
        change (generalCutRaw wellFormed.linePathWellFormed wellFormed.parentAcyclic
          selection).edgeForm (whole.portEdge port) = _ at free
        rw [edgeRead, generalCutRaw_edgeForm_named] at free
        exact free
      let nonfixed : AffectedNonfixedCutEdge wellFormed.linePathWellFormed
          wellFormed.parentAcyclic selection block.1 :=
        ⟨localEdge, by rw [form]; decide⟩
      have notFree : ¬ GeneralCutEdgeFree source wellFormed selection
          (generalCutEdgeNaming wellFormed.linePathWellFormed wellFormed.parentAcyclic
            selection (Sum.inr ⟨block.1, localEdge⟩)) := by
        intro allocated
        have selected := (generalCutEdgeFree_iff_of_port source wellFormed selection
          _ port edgeRead).mp allocated
        rw [atSite] at selected
        exact (Finset.mem_erase.mp selected).1 rfl
      obtain ⟨internal, _⟩ :=
        nonfixed_not_free_is_internal source wellFormed selection block.1 nonfixed notFree
      obtain ⟨omitted, isO, outside, _⟩ :=
        internal_simple_pair source wellFormed selection block.1 internal
      have same : omitted = site := by
        by_contra different
        exact outside (Finset.mem_erase.mpr ⟨different, Finset.mem_univ _⟩)
      rw [same, siteKind] at isO
      cases isO
    · change (generalCutRaw wellFormed.linePathWellFormed wellFormed.parentAcyclic
        selection).edgeForm
        ((generalCutRaw wellFormed.linePathWellFormed wellFormed.parentAcyclic
          selection).portEdge port) = _ at free
      rw [generalCutRaw_portEdge_untouched wellFormed.linePathWellFormed
        wellFormed.parentAcyclic selection port affected,
        generalCutRaw_untouched_edgeForm] at free
      exact free
  · intro free
    change (generalCutRaw wellFormed.linePathWellFormed wellFormed.parentAcyclic
      selection).edgeForm
      ((generalCutRaw wellFormed.linePathWellFormed wellFormed.parentAcyclic
        selection).portEdge port) = _
    rw [generalCutRaw_inherited_portForm wellFormed.linePathWellFormed
      wellFormed.parentAcyclic selection port (by rw [free]; decide), free]

private theorem output_port_form
    (source : MoleculeData) (wellFormed : source.WellFormed)
    (selection : Finset source.incidence.Atom) (side : Bool)
    (port : (generalCutOutputData source wellFormed selection side).incidence.Port) :
    (generalCutOutputData source wellFormed selection side).incidence.edgeForm
      ((generalCutOutputData source wellFormed selection side).incidence.portEdge port) =
    (generalCutData source wellFormed selection).incidence.edgeForm
      ((generalCutData source wellFormed selection).incidence.portEdge
        (generalCutOutputPortEquiv source wellFormed selection side port).val) := by
  let restriction := generalCutOutputRealization source wellFormed selection side
  have mapped := restriction.portEdge_map (restriction.portEquiv.symm port)
  have form := restriction.edgeForm_map (restriction.portEquiv.symm port).edge
  rw [← mapped, Equiv.apply_symm_apply] at form
  exact form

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

/-- Choose the actual sole C atom and a genuine family whose unique fixed
port occupies slot0 at its actual top or bottom side. Every end carrier,
the original-site decoder, and the original port forms are proved before analytic inputs. -/
theorem exists_fixed_family_and_carriers
    (source : MoleculeData) (wellFormed : source.WellFormed)
    (full : source.IsFull) (site : source.incidence.Atom)
    (siteKind : source.incidence.atomKind site = .C)
    (shape : (generalCutOutputData source wellFormed
      (Finset.univ.erase site) false).incidence.PieceIsThree
        Finset.univ Finset.univ) :
    let output := generalCutOutputData source wellFormed
      (Finset.univ.erase site) false
    ∃ (atom : output.incidence.Atom) (port : output.incidence.Port)
      (presentations : output.incidence.Definition73AtomBranchPresentationFamily),
      output.incidence.atomCount = 1 ∧
      (∀ other : output.incidence.Atom, other = atom) ∧
      (generalCutOutputAtomEquiv source wellFormed
        (Finset.univ.erase site) false atom).val = site ∧
      output.incidence.atomKind atom = .C ∧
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
          edge = (presentations atom).topEdgeAtSlot 1) ∧
      (∀ actualPort : output.incidence.Port,
        let original := (generalCutOutputPortEquiv source wellFormed
          (Finset.univ.erase site) false actualPort).val
        source.incidence.portAtom original = site ∧
        output.incidence.portSide actualPort = source.incidence.portSide original ∧
        (output.incidence.edgeForm (output.incidence.portEdge actualPort) =
            .nonemptyEnd .free ↔
          source.incidence.edgeForm (source.incidence.portEdge original) =
            .nonemptyEnd .free) ∧
        (output.incidence.edgeForm (output.incidence.portEdge actualPort) =
            .nonemptyEnd .fixed ↔
          source.incidence.edgeForm (source.incidence.portEdge original) = .bond)) := by
  classical
  let selection := Finset.univ.erase site
  let output := generalCutOutputData source wellFormed selection false
  let M := output.incidence
  have wf : output.WellFormed :=
    generalCutOutputData_wellFormed source wellFormed selection false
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
  let decoded := generalCutOutputAtomEquiv source wellFormed selection false atom
  have original : decoded.val = site := by
    have outside := of_decide_eq_false decoded.property
    by_contra different
    exact outside (Finset.mem_erase.mpr ⟨different, Finset.mem_univ _⟩)
  have kind : M.atomKind atom = .C := by
    have read := generalCutOutput_atomKind source wellFormed selection false atom
    change M.atomKind atom = source.incidence.atomKind decoded.val at read
    rw [original, siteKind] at read
    exact read
  have noEmpty (edge : M.Edge) : M.edgeForm edge ≠ .emptyEnd := by
    intro empty
    let whole := generalCutOutputEdgeEquiv source wellFormed selection false edge
    have wholeEmpty : (generalCutData source wellFormed selection).incidence.edgeForm
        whole.val = .emptyEnd :=
      (generalCutOutputEdgeEquiv_edgeForm source wellFormed selection false edge).trans empty
    exact (of_decide_eq_false whole.property)
      (generalCutEdgeFree_of_emptyEnd source wellFormed selection whole.val wholeEmpty)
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
    fixedForm, uniqueFixed, ?_, ?_, ?_, ?_⟩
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
  · intro actualPort originalPort
    have atSite : source.incidence.portAtom originalPort = site := by
      have outside := of_decide_eq_false
        (generalCutOutputPortEquiv source wellFormed selection false actualPort).property
      by_contra different
      exact outside (Finset.mem_erase.mpr ⟨different, Finset.mem_univ _⟩)
    have read := output_port_form source wellFormed selection false actualPort
    have freeIff :
        M.edgeForm (M.portEdge actualPort) = .nonemptyEnd .free ↔
        source.incidence.edgeForm (source.incidence.portEdge originalPort) =
          .nonemptyEnd .free := by
      rw [read]
      exact cut_port_free_iff_original source wellFormed site siteKind originalPort atSite
    have sideRead : M.portSide actualPort = source.incidence.portSide originalPort := by
      let restriction := generalCutOutputRealization source wellFormed selection false
      have side := restriction.portSide_map (restriction.portEquiv.symm actualPort)
      change M.portSide (restriction.portEquiv
          (restriction.portEquiv.symm actualPort)) =
        source.incidence.portSide originalPort at side
      simpa only [Equiv.apply_symm_apply] using side
    refine ⟨atSite, sideRead, freeIff, ?_⟩
    constructor
    · intro fixed
      by_contra nonbond
      have inherited := generalCutRaw_inherited_portForm wellFormed.linePathWellFormed
        wellFormed.parentAcyclic selection originalPort nonbond
      have originalFixed : source.incidence.edgeForm
          (source.incidence.portEdge originalPort) = .nonemptyEnd .fixed :=
        inherited.symm.trans (read.symm.trans fixed)
      exact (source.incidence.isFull_iff_no_fixedEnd.mp full _) originalFixed
    · intro originalBond
      have notFree : M.edgeForm (M.portEdge actualPort) ≠ .nonemptyEnd .free := by
        intro free
        have oldFree := freeIff.mp free
        rw [originalBond] at oldFree
        cases oldFree
      have notBond : M.edgeForm (M.portEdge actualPort) ≠ .bond := by
        intro bond
        let edge : M.BondEdge := ⟨M.portEdge actualPort, bond⟩
        have parent : M.Parent (wf.linePathWellFormed.bondOrientation.parentAtom edge)
            (wf.linePathWellFormed.bondOrientation.childAtom edge) :=
          ⟨edge.val, wf.linePathWellFormed.bondOrientation.parentVia_endpoints edge⟩
        exact wf.parentAcyclic.parent_ne parent ((onlyAtom _).trans (onlyAtom _).symm)
      cases form : M.edgeForm (M.portEdge actualPort) with
      | bond => exact False.elim (notBond form)
      | emptyEnd => exact False.elim (noEmpty _ form)
      | nonemptyEnd status =>
          cases status with
          | fixed => rfl
          | free => exact False.elim (notFree form)

end

end Boltzmann.Molecule.ActualNormalCCarriers
