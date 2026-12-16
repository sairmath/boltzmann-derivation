module

public import Boltzmann.Molecule.Section14FixedTopCutStepLaw
public import Boltzmann.Molecule.RetainedBottomTerminalAngular
public import Boltzmann.Molecule.ActualSingleFixedNativeReadback
public import Boltzmann.Molecule.Definition93OrientedTwoAtomCutCarriers
public import Boltzmann.Molecule.Definition93OriginalFixedPortPresentation
public import Boltzmann.Molecule.ActualMixedTwoNativeInsertion
public import Boltzmann.Molecule.AtomBearingComponentNoEmpty
public import Boltzmann.Molecule.Definition818ActualCutTreeFinalComponentOrder

/-!
# Single-atom leaf factories: geometry and the exposed one-sided kernel (node B5r)

Locked arXiv:2408.07818v3, Definition 8.11(1)/(2) (printed p. 71), Proposition 9.1
(printed pp. 75--77) and Section 14.3 (printed p. 169). The leaves of a sided spine of
a fixed-top source are fixed outputs `generalCutOutputData data wf (univ.erase site) false`
(read flat on their terminal data, canonical component restrictions of these outputs), and
they are integrated with the one-sided kernel

  `K = MixedFixedRootComposition.fixedSideKernel target twf (canonicalFamily twf) side d ε`

at EVERY fixed tuple. This file provides, for an ARBITRARY single-atom well-formed target
without empty edges:

* `exists_single_fixed_family_and_carriers`: the whole-{3} predicate derives the sole fixed
  port, a genuine presentation family anchoring it in slot 0 on its own side, and both end
  carriers (the generalization of
  `ActualSingleFixedComponentPresentation.exists_original_single_fixed_family_and_carriers`
  from `componentRestrictionData` to any such target);
* `portSide_eq_of_sided`: a one-sided boundary fixes the side of every fixed port;
  `exists_sided_of_three`: every such whole-{3} target is one-sided;
* `fixed_iff_endOnSide_of_two`: a whole-{2} target whose fixed ends lie on one side has
  exactly that side's ends as fixed ends;
* `fixedSideKernel_ae_readback`: under a one-sided boundary `K` reads back every fixed tuple;
* `fixedSideKernel_top_apply_eq_chart` / `fixedSideKernel_bottom_apply_eq_chart`: at every
  fixed tuple `K` IS the retained top (bottom) kernel of ANY schedule and presentation family,
  read through the subtype chart of `ActualSingleFixedNativeChart` (top: positive epsilon);
* `generalCutOutput_false_noEmpty`, `terminalData_noEmpty_of_atom`: the no-empty hypothesis
  holds for every fixed output and for every atom-bearing terminal of an actual cut tree;
* `pinnedOKernel_apply_eq_mixedFixedKernel`: B4's pinned O-leaf kernel (O-site peel leaf with
  a fixed top end) is, at every fixed tuple, the explicit mixed-fixed kernel
  `ActualOneAtomMixedOFixedEvaluation.mixedFixedKernel` of a TOP0/BOTTOM1 family.

No-empty is a genuine structural hypothesis, not a conclusion: an empty edge is an end on
both sides whose phase is integrated against Lebesgue measure by `K`, so no clock or
Gaussian bound of the leaf can hold in its presence. Fixed outputs have no empty edges.
No source law, kind, side or analytic estimate is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14SingleAtomLeafFactory

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open RetainedFixedBottomDisintegration RetainedFixedTopDisintegration
open MixedFixedRootComposition MixedFixedRootCompositionTopFixed ActualNativeFreeSpine
open Section14FixedTopCutStepLaw

noncomputable section

/-! ## Single-atom carriers -/

/-- In a single-atom molecule (acyclic, no empty edge) the top ends are exactly the two
top slots of any presentation. -/
theorem single_atom_top_shape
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

/-- Every fixed output of an actual cut has no empty edge (empty edges go free). -/
theorem generalCutOutput_false_noEmpty (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom)
    (edge : (generalCutOutputData data wf selection false).incidence.Edge) :
    (generalCutOutputData data wf selection false).incidence.edgeForm edge ≠ .emptyEnd :=
  ReviewerP814MixedTwoNativeInsertion.fixed_output_no_empty data wf selection edge

/-- A canonical component restriction that carries an atom has no empty edge. -/
theorem componentRestriction_noEmpty_of_atom (source : MoleculeData)
    (wellFormed : source.WellFormed) (component : source.incidence.MoleculeComponent)
    (atom : (componentRestrictionData source wellFormed {component}).incidence.Atom)
    (edge : (componentRestrictionData source wellFormed {component}).incidence.Edge) :
    (componentRestrictionData source wellFormed {component}).incidence.edgeForm edge ≠
      .emptyEnd := by
  have hasAtom : (source.incidence.moleculeComponentAtoms component).Nonempty := by
    let realization :=
      ComponentRestrictionConstruction.canonicalComponentRestrictionRealization
        wellFormed {component}
    let retained := realization.atomEquiv.symm atom
    obtain ⟨anchor, side, selected, incidence⟩ :=
      (source.mem_atomsInMoleculeComponents_iff {component} retained.1).mp retained.2
    refine ⟨retained.1, (source.incidence.mem_moleculeComponentAtoms component retained.1).mpr
      ⟨anchor, side, ?_, incidence⟩⟩
    change source.incidence.moleculeComponentOfEdge anchor ∈ {component} at selected
    exact Finset.mem_singleton.mp selected
  exact AtomBearingComponentNoEmpty.canonical_singleton_has_no_empty_edge
    source wellFormed component hasAtom edge

/-- Every terminal of an actual cut tree that carries an atom has no empty edge, so the
no-empty hypothesis of the leaf factories holds for the terminal data of every sided spine. -/
theorem terminalData_noEmpty_of_atom {data : MoleculeData} {wf : data.WellFormed}
    (tree : ActualProfileCutTree.CutTree data wf)
    (terminal : ActualCutTreeFinalComponentOrder.TerminalComponent tree)
    (atom : (ActualCutTreeFinalComponentOrder.terminalData tree terminal).incidence.Atom)
    (edge : (ActualCutTreeFinalComponentOrder.terminalData tree terminal).incidence.Edge) :
    (ActualCutTreeFinalComponentOrder.terminalData tree terminal).incidence.edgeForm edge ≠
      .emptyEnd := by
  induction tree with
  | leaf data wf => exact componentRestriction_noEmpty_of_atom data wf terminal atom edge
  | @cut data wf selection free fixed ihFree ihFixed =>
      cases terminal with
      | inl terminal => exact ihFree terminal atom edge
      | inr terminal => exact ihFixed terminal atom edge

/-- A whole elementary piece of a single-atom molecule determines its atom. -/
theorem onlyAtom_of_univ_eq_singleton {M : RawIncidence} {chosen : M.Atom}
    (allAtoms : (Finset.univ : Finset M.Atom) = {chosen}) (atom other : M.Atom) :
    other = atom := by
  have first := Finset.mem_univ other
  have second := Finset.mem_univ atom
  rw [allAtoms] at first second
  exact (Finset.mem_singleton.mp first).trans (Finset.mem_singleton.mp second).symm

/-- The whole-{3} predicate on an arbitrary single-atom target without empty edges derives
its sole fixed port, anchors it in slot 0 on its actual side, and supplies both full end
carriers. Generalizes the component-restriction theorem
`ActualSingleFixedComponentPresentation.exists_original_single_fixed_family_and_carriers`. -/
theorem exists_single_fixed_family_and_carriers
    (target : MoleculeData) (twf : target.WellFormed)
    (noEmpty : ∀ edge : target.incidence.Edge, target.incidence.edgeForm edge ≠ .emptyEnd)
    (shape : target.incidence.PieceIsThree Finset.univ Finset.univ)
    (atom : target.incidence.Atom) :
    ∃ (port : target.incidence.Port)
      (presentations : target.incidence.Definition73AtomBranchPresentationFamily),
      target.incidence.portAtom port = atom ∧
      target.incidence.edgeForm (target.incidence.portEdge port) = .nonemptyEnd .fixed ∧
      (∀ other : target.incidence.Port,
        target.incidence.edgeForm (target.incidence.portEdge other) = .nonemptyEnd .fixed ↔
          other = port) ∧
      ((target.incidence.portSide port = .top ∧
        (presentations atom).topPortAtSlot 0 = port ∧
        (∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
          edge = (presentations atom).topEdgeAtSlot 0)) ∨
       (target.incidence.portSide port = .bottom ∧
        (presentations atom).bottomPortAtSlot 0 = port ∧
        (∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
          edge = (presentations atom).bottomEdgeAtSlot 0))) ∧
      (∀ edge : target.incidence.Edge, target.incidence.IsBottomEnd edge ↔
        edge = (presentations atom).bottomEdgeAtSlot 0 ∨
          edge = (presentations atom).bottomEdgeAtSlot 1) ∧
      (∀ edge : target.incidence.Edge, target.incidence.IsTopEnd edge ↔
        edge = (presentations atom).topEdgeAtSlot 0 ∨
          edge = (presentations atom).topEdgeAtSlot 1) := by
  classical
  let M := target.incidence
  obtain ⟨chosen, allAtoms, degree⟩ := shape
  have onlyAtom (other : M.Atom) : other = atom :=
    onlyAtom_of_univ_eq_singleton allAtoms atom other
  have actualDegree : M.pieceDegree Finset.univ Finset.univ atom = 3 := by
    simpa only [onlyAtom chosen] using degree
  have balance := M.pieceDegree_add_card_fixedPiecePortsAt
    twf.atomsHaveTwoTopPorts twf.atomsHaveTwoBottomPorts Finset.univ Finset.univ atom
  have fixedCard : (M.fixedPiecePortsAt Finset.univ Finset.univ atom).card = 1 := by
    omega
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
      have arity := twf.linePathWellFormed.nonemptyEndArity edge .fixed form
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
    M twf.linePathWellFormed twf.atomsHaveTwoBottomPorts atom port (M.portSide port) atAtom rfl 0
  let base : M.Definition73AtomBranchPresentationFamily := fun other =>
    (RawIncidence.Definition73AtomBranchPresentation.nonempty M
      twf.linePathWellFormed twf.atomsHaveTwoBottomPorts other).some
  let presentations : M.Definition73AtomBranchPresentationFamily :=
    Function.update base atom presentation
  have atActual : presentations atom = presentation := Function.update_self atom presentation base
  have anchored :
      (if M.portSide port = .bottom then (presentations atom).bottomPortAtSlot 0
        else (presentations atom).topPortAtSlot 0) = port := by
    rw [atActual]
    exact anchor
  refine ⟨port, presentations, atAtom, fixedForm, uniqueFixed, ?_, ?_, ?_⟩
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
    exact OrientedTwoAtomCutCarriers.single_atom_bottom_shape twf.linePathWellFormed
      twf.parentAcyclic atom onlyAtom noEmpty (presentations atom) edge
  · intro edge
    exact single_atom_top_shape twf.linePathWellFormed twf.parentAcyclic
      atom onlyAtom noEmpty (presentations atom) edge

/-- A fixed end is on side `side` exactly in the sense of `FixedEndsOnSide`. -/
theorem endOnSide_of_sided (target : MoleculeData) (side : Side)
    (sided : FixedEndsOnSide target side) (edge : target.incidence.Edge)
    (fixed : edge ∈ target.incidence.fixedEndEdges) :
    target.incidence.IsEndOnSide side edge := by
  cases side with
  | top => exact sided edge fixed
  | bottom => exact sided edge fixed

/-- A one-sided boundary fixes the side of every port carrying a fixed end. -/
theorem portSide_eq_of_sided (target : MoleculeData) (twf : target.WellFormed)
    (port : target.incidence.Port)
    (fixedForm : target.incidence.edgeForm (target.incidence.portEdge port) = .nonemptyEnd .fixed)
    (side : Side) (sided : FixedEndsOnSide target side) :
    target.incidence.portSide port = side := by
  let M := target.incidence
  have member : M.portEdge port ∈ M.fixedEndEdges := (M.mem_fixedEndEdges _).mpr fixedForm
  have onSide := endOnSide_of_sided target side sided _ member
  rcases (M.isEndOnSide_iff side _).mp onSide with ⟨_, empty | ⟨other, otherMember, otherSide⟩⟩
  · rw [fixedForm] at empty
    cases empty
  · have arity := twf.linePathWellFormed.nonemptyEndArity _ .fixed fixedForm
    have own : port ∈ M.portsOfEdge (M.portEdge port) := (M.mem_portsOfEdge _ _).mpr rfl
    have same : other = port := Finset.card_le_one.mp arity.le other otherMember port own
    rw [← same]
    exact otherSide

/-- Ends on one side in the literal sense give the one-sided boundary predicate. -/
theorem sided_of_forall_endOnSide (target : MoleculeData) (side : Side)
    (onSide : ∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges →
      target.incidence.IsEndOnSide side edge) :
    FixedEndsOnSide target side := by
  cases side with
  | top => exact onSide
  | bottom => exact onSide

/-- Conversely, the side of the sole fixed port of a whole-{3} target is a one-sided
boundary for it. -/
theorem sided_of_fixedCarrier (target : MoleculeData) (port : target.incidence.Port)
    (fixedForm : target.incidence.edgeForm (target.incidence.portEdge port) = .nonemptyEnd .fixed)
    (fixedCarrier : ∀ edge : target.incidence.Edge,
      edge ∈ target.incidence.fixedEndEdges → edge = target.incidence.portEdge port) :
    FixedEndsOnSide target (target.incidence.portSide port) := by
  apply sided_of_forall_endOnSide
  intro edge fixed
  rw [fixedCarrier edge fixed]
  exact (target.incidence.isEndOnSide_iff _ _).mpr
    ⟨(target.incidence.mem_endEdges _).mpr (Or.inr (Or.inl fixedForm)),
      Or.inr ⟨port, (target.incidence.mem_portsOfEdge _ _).mpr rfl, rfl⟩⟩

/-- Every whole-{3} single-atom target without empty edges is one-sided: its boundary lies on
the side of its sole fixed port. Combined with the sided leaf factories this gives the
`∃ side` form of the whole-{3} leaf statements. -/
theorem exists_sided_of_three (target : MoleculeData) (twf : target.WellFormed)
    (noEmpty : ∀ edge : target.incidence.Edge, target.incidence.edgeForm edge ≠ .emptyEnd)
    (shape : target.incidence.PieceIsThree Finset.univ Finset.univ) :
    ∃ port : target.incidence.Port,
      target.incidence.edgeForm (target.incidence.portEdge port) = .nonemptyEnd .fixed ∧
      FixedEndsOnSide target (target.incidence.portSide port) := by
  obtain ⟨chosen, allAtoms, degree⟩ := shape
  obtain ⟨port, presentations, _atAtom, fixedForm, _uniqueFixed, sides, _bottom, _top⟩ :=
    exists_single_fixed_family_and_carriers target twf noEmpty ⟨chosen, allAtoms, degree⟩ chosen
  refine ⟨port, fixedForm, sided_of_fixedCarrier target port fixedForm ?_⟩
  intro edge fixed
  rcases sides with ⟨_side, read, fixed_shape⟩ | ⟨_side, read, fixed_shape⟩
  · exact ((fixed_shape edge).mp fixed).trans (congrArg target.incidence.portEdge read)
  · exact ((fixed_shape edge).mp fixed).trans (congrArg target.incidence.portEdge read)

/-- A whole-{2} single-atom target without empty edges whose fixed ends lie on one side has
exactly that side's ends as fixed ends. -/
theorem fixed_iff_endOnSide_of_two (target : MoleculeData) (twf : target.WellFormed)
    (noEmpty : ∀ edge : target.incidence.Edge, target.incidence.edgeForm edge ≠ .emptyEnd)
    (shape : target.incidence.PieceIsTwo Finset.univ Finset.univ)
    (side : Side) (sided : FixedEndsOnSide target side) (edge : target.incidence.Edge) :
    edge ∈ target.incidence.fixedEndEdges ↔ target.incidence.IsEndOnSide side edge := by
  classical
  let M := target.incidence
  obtain ⟨atom, allAtoms, atAtom⟩ := shape
  have onlyAtom (other : M.Atom) : other = atom :=
    onlyAtom_of_univ_eq_singleton allAtoms atom other
  have whole (port : M.Port) :
      port ∈ M.fixedPiecePortsAt Finset.univ Finset.univ atom ↔
        M.portAtom port = atom ∧ M.edgeForm (M.portEdge port) = .nonemptyEnd .fixed := by
    rw [M.mem_fixedPiecePortsAt,
      M.piecePortForm_of_inside (M.segmentIntact_univ _) (M.segmentIntact_univ _)]
  have sameSide (port : M.Port) (member : port ∈ M.fixedPiecePortsAt Finset.univ Finset.univ atom) :
      M.portSide port = side :=
    portSide_eq_of_sided target twf port ((whole port).mp member).2 side sided
  have balance := M.pieceDegree_add_card_fixedPiecePortsAt twf.atomsHaveTwoTopPorts
    twf.atomsHaveTwoBottomPorts Finset.univ Finset.univ atom
  have degree : M.pieceDegree Finset.univ Finset.univ atom = 2 := atAtom.1
  have fixedCard : (M.fixedPiecePortsAt Finset.univ Finset.univ atom).card = 2 := by
    omega
  have sideCard : (M.portsAtAtomOnSide atom side).card = 2 := by
    cases side with
    | top => exact M.card_topPortsAt twf.atomsHaveTwoTopPorts atom
    | bottom => exact M.card_bottomPortsAt twf.atomsHaveTwoBottomPorts atom
  have exactPorts : M.fixedPiecePortsAt Finset.univ Finset.univ atom =
      M.portsAtAtomOnSide atom side := by
    apply Finset.eq_of_subset_of_card_le
    · intro port member
      exact (M.mem_portsAtAtomOnSide atom side port).mpr
        ⟨((whole port).mp member).1, sameSide port member⟩
    · omega
  constructor
  · intro fixed
    exact endOnSide_of_sided target side sided edge fixed
  · intro onSide
    rcases (M.isEndOnSide_iff side edge).mp onSide with
      ⟨_, empty | ⟨port, member, portSide⟩⟩
    · exact False.elim (noEmpty edge empty)
    · have portFixed : port ∈ M.fixedPiecePortsAt Finset.univ Finset.univ atom := by
        rw [exactPorts]
        exact (M.mem_portsAtAtomOnSide atom side port).mpr ⟨onlyAtom _, portSide⟩
      have form := ((whole port).mp portFixed).2
      have edgeRead := (M.mem_portsOfEdge edge port).mp member
      rw [edgeRead] at form
      exact (M.mem_fixedEndEdges edge).mpr form

/-! ## The exposed one-sided kernel at every fixed tuple -/

/-- Under a one-sided boundary the one-sided kernel `K` reads back its fixed tuple, at
EVERY fixed tuple, every epsilon and for every family (no single-atom hypothesis). -/
theorem fixedSideKernel_ae_readback (target : MoleculeData) (twf : target.WellFormed)
    (family : target.incidence.Definition73AtomBranchPresentationFamily) (side : Side)
    (sided : FixedEndsOnSide target side) (d : ℕ) (epsilon : ℝ)
    (fixed : Definition73FixedPhaseConfiguration d target.incidence) :
    ∀ᵐ state ∂fixedSideKernel target twf family side d epsilon fixed,
      definition73RestrictFixedPhase d target.incidence state.1 = fixed := by
  cases side with
  | top =>
      rw [fixedSideKernel_top_eq]
      filter_upwards [retainedFixedTopKernel_ae_readback (canonicalSchedule twf)
        twf.linePathWellFormed family epsilon (fun edge => fixed ⟨edge.1.1, edge.2⟩)]
        with state readback
      funext edge
      exact congrFun readback ⟨⟨edge.1, sided edge.1 edge.2⟩, edge.2⟩
  | bottom =>
      simp only [fixedSideKernel, Kernel.comap_apply]
      filter_upwards [retainedFixedBottomKernel_ae_readback (canonicalSchedule twf)
        twf.linePathWellFormed family epsilon (fun edge => fixed ⟨edge.1.1, edge.2⟩)]
        with state readback
      funext edge
      exact congrFun readback ⟨⟨edge.1, sided edge.1 edge.2⟩, edge.2⟩

/-- At positive epsilon the one-sided TOP kernel `K` is, at every fixed tuple, the retained
top kernel of ANY schedule and presentation family read through the single-fixed chart. -/
theorem fixedSideKernel_top_apply_eq_chart (target : MoleculeData) (twf : target.WellFormed)
    (family : target.incidence.Definition73AtomBranchPresentationFamily) (d : ℕ)
    {epsilon : ℝ} (he : 0 < epsilon)
    (schedule : target.incidence.Definition73AtomLinearization)
    (presentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (atom : target.incidence.Atom)
    (fixed_shape : ∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
      edge = (presentations atom).topEdgeAtSlot 0)
    (fixed : Definition73FixedPhaseConfiguration d target.incidence) :
    fixedSideKernel target twf family .top d epsilon fixed =
      (retainedFixedTopKernel (d := d) schedule twf.linePathWellFormed presentations epsilon).comap
        (ActualSingleFixedNativeChart.fixedTopChart atom presentations fixed_shape d)
        (ActualSingleFixedNativeChart.fixedTopChart atom presentations fixed_shape d).measurable
        fixed := by
  rw [fixedSideKernel_top_eq, Kernel.comap_apply,
    retainedFixedTopKernel_eq_of_choices (canonicalSchedule twf) schedule twf.linePathWellFormed
      family presentations he]
  rfl

/-- The one-sided BOTTOM kernel `K` is, at every fixed tuple and every epsilon, the retained
bottom kernel of ANY schedule and presentation family read through the single-fixed chart. -/
theorem fixedSideKernel_bottom_apply_eq_chart (target : MoleculeData) (twf : target.WellFormed)
    (family : target.incidence.Definition73AtomBranchPresentationFamily) (d : ℕ) (epsilon : ℝ)
    (schedule : target.incidence.Definition73AtomLinearization)
    (presentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (atom : target.incidence.Atom)
    (fixed_shape : ∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
      edge = (presentations atom).bottomEdgeAtSlot 0)
    (fixed : Definition73FixedPhaseConfiguration d target.incidence) :
    fixedSideKernel target twf family .bottom d epsilon fixed =
      (retainedFixedBottomKernel (d := d) schedule presentations epsilon).comap
        (ActualSingleFixedNativeChart.fixedBottomChart atom presentations fixed_shape d)
        (ActualSingleFixedNativeChart.fixedBottomChart atom presentations fixed_shape d).measurable
        fixed := by
  simp only [fixedSideKernel, Kernel.comap_apply]
  rw [RetainedBottomTerminalAngular.retainedFixedBottomKernel_eq_of_choices twf.linePathWellFormed
    _ schedule family presentations epsilon]
  rfl

/-! ## The pinned O-leaf kernel of an O-site peel -/

/-- The first top and first bottom slot edges differ when the top one is a nonempty end
(it then carries a single port, and the two slot ports lie on different sides). -/
theorem topEdgeAtSlot_zero_ne_bottomEdgeAtSlot_zero {M : RawIncidence}
    (hpath : M.LinePathWellFormed) {atom : M.Atom}
    (p : M.Definition73AtomBranchPresentation atom) {status : EndStatus}
    (form : M.edgeForm (p.topEdgeAtSlot 0) = .nonemptyEnd status) :
    p.topEdgeAtSlot 0 ≠ p.bottomEdgeAtSlot 0 := by
  intro same
  have arity := hpath.nonemptyEndArity _ status form
  have topMember : p.topPortAtSlot 0 ∈ M.portsOfEdge (p.topEdgeAtSlot 0) :=
    (M.mem_portsOfEdge _ _).mpr rfl
  have bottomMember : p.bottomPortAtSlot 0 ∈ M.portsOfEdge (p.topEdgeAtSlot 0) := by
    rw [same]
    exact (M.mem_portsOfEdge _ _).mpr rfl
  have equal : p.topPortAtSlot 0 = p.bottomPortAtSlot 0 :=
    Finset.card_le_one.mp arity.le _ topMember _ bottomMember
  have topSide := ((M.mem_topPortsAt atom _).mp (p.topPortAtSlot_mem 0)).2
  have bottomSide := ((M.mem_bottomPortsAt atom _).mp (p.bottomPortAtSlot_mem 0)).2
  rw [equal] at topSide
  have impossible := topSide.symm.trans bottomSide
  cases impossible

/-- **The pinned O-leaf kernel is the explicit mixed-fixed kernel at EVERY fixed tuple.** For a
single atom whose fixed ends are TOP0 and BOTTOM1 of a presentation family (one top and one
bottom fixed end on different lines), the pinned law of B4 (the raw forward law at the pinned
bottom boundary) equals `mixedFixedKernel` of that family: the raw boundary kernel does not
depend on the schedule or family, it is one raw atom step for a single atom, and both bottom
seeds read BOTTOM0 from the fixed TOP0 value (its serial top end) and BOTTOM1 from its own
fixed value. -/
theorem pinnedOKernel_apply_eq_mixedFixedKernel (target : MoleculeData)
    (twf : target.WellFormed)
    (schedule : target.incidence.Definition73AtomLinearization)
    (presentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (one : target.incidence.atomCount = 1)
    (bottom_shape : ∀ edge : target.incidence.Edge, target.incidence.IsBottomEnd edge ↔
      edge = (presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    (fixed_shape : ∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
      edge = (presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    (d : ℕ) (epsilon : ℝ) (fixed : Definition73FixedPhaseConfiguration d target.incidence) :
    pinnedOKernel target twf d epsilon fixed =
      ActualOneAtomMixedOFixedEvaluation.mixedFixedKernel schedule twf.linePathWellFormed
        presentations one bottom_shape fixed_shape epsilon fixed := by
  classical
  have topFixed : (presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0 ∈
      target.incidence.fixedEndEdges := (fixed_shape _).mpr (Or.inl rfl)
  have bottomFixed :
      (presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1 ∈
        target.incidence.fixedEndEdges := (fixed_shape _).mpr (Or.inr rfl)
  have bottomDistinct :
      (presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ≠
        (presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1 :=
    fun same => (by decide : (0 : Fin 2) ≠ 1)
      ((presentations _).bottomEdgeAtSlot_injective twf.linePathWellFormed same)
  have topBottom :
      (presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0 ≠
        (presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 :=
    topEdgeAtSlot_zero_ne_bottomEdgeAtSlot_zero twf.linePathWellFormed _
      ((target.incidence.mem_fixedEndEdges _).mp topFixed)
  have freeBottom :
      (presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∉
        target.incidence.fixedEndEdges := by
    intro member
    rcases (fixed_shape _).mp member with same | same
    · exact topBottom same.symm
    · exact bottomDistinct same
  -- BOTTOM1 is a fixed (nonempty) end at a bottom port, so it is at no top port.
  have bottomOneNotTop (atom : target.incidence.Atom) :
      ¬ target.incidence.EdgeAtAtomOnSide atom .top
        ((presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1) := by
    rintro ⟨port, portMember, portEdge⟩
    have arity := twf.linePathWellFormed.nonemptyEndArity _ .fixed
      ((target.incidence.mem_fixedEndEdges _).mp bottomFixed)
    have own : (presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomPortAtSlot 1 ∈
        target.incidence.portsOfEdge
          ((presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1) :=
      (target.incidence.mem_portsOfEdge _ _).mpr rfl
    have other : port ∈ target.incidence.portsOfEdge
        ((presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1) :=
      (target.incidence.mem_portsOfEdge _ _).mpr portEdge
    have same := Finset.card_le_one.mp arity.le _ other _ own
    have topSide := ((target.incidence.mem_portsAtAtomOnSide _ _ _).mp portMember).2
    have bottomSide := ((target.incidence.mem_bottomPortsAt _ _).mp
      ((presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomPortAtSlot_mem 1)).2
    rw [same] at topSide
    have impossible := topSide.symm.trans bottomSide
    cases impossible
  have seedEq : pinnedBottom target d fixed =
      (ActualFullOneAtomSource.bottomPairChart d twf.linePathWellFormed
        (presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))) bottom_shape).symm
        (ActualOneAtomMixedOFixedSource.fixedPairChart d twf.linePathWellFormed
          (presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))) fixed_shape fixed) := by
    apply (ActualFullOneAtomSource.bottomPairChart d twf.linePathWellFormed
      (presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))) bottom_shape).injective
    rw [MeasurableEquiv.apply_symm_apply, ActualFullOneAtomSource.bottomPairChart_apply,
      ActualOneAtomMixedOFixedSource.fixedPairChart_apply]
    refine Prod.ext ?_ ?_
    · show pinnedBottom target d fixed ⟨_, _⟩ = _
      unfold pinnedBottom
      rw [dite_eq_right freeBottom]
      apply Finset.sum_eq_single_of_mem
        (⟨(presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0,
          topFixed⟩ : Definition73FixedEdge target.incidence)
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, schedule.atomAt (Fin.cast one.symm (0 : Fin 1)),
          ⟨_, (presentations _).bottomPortAtSlot_mem 0, rfl⟩,
          ⟨_, (presentations _).topPortAtSlot_mem 0, rfl⟩, ?_⟩
        exact (presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).first_serial.2.2
      · intro other member different
        exfalso
        obtain ⟨_univ, atom, serial⟩ := Finset.mem_filter.mp member
        rcases (fixed_shape other.1).mp other.2 with isTop | isBottom
        · exact different (Subtype.ext isTop)
        · exact bottomOneNotTop atom (isBottom ▸ serial.2.1)
    · show pinnedBottom target d fixed ⟨_, _⟩ = _
      unfold pinnedBottom
      rw [dite_eq_left bottomFixed]
  have atoms : List.ofFn schedule.atomAt = [schedule.atomAt (Fin.cast one.symm (0 : Fin 1))] := by
    calc
      _ = List.ofFn (fun index : Fin 1 => schedule.atomAt (Fin.cast one.symm index)) :=
        List.ofFn_congr one schedule.atomAt
      _ = _ := by
        simp only [List.ofFn_succ, List.ofFn_zero]
  unfold pinnedOKernel
  rw [Kernel.comap_apply,
    RawIncidence.Definition73AtomLinearization.definition73RawBottomBoundaryKernel_eq_of_choices
      (canonicalSchedule twf) schedule twf.linePathWellFormed (canonicalFamily twf) presentations
      epsilon, schedule.definition73RawBottomBoundaryKernel_apply, atoms, List.map_singleton,
    seedEq]
  simp only [definition73ForwardKernelComposition, List.foldl_cons, List.foldl_nil,
    Kernel.comp_id]
  unfold ActualOneAtomMixedOFixedEvaluation.mixedFixedKernel
  rw [Kernel.comap_apply]

end

end Boltzmann.Molecule.Section14SingleAtomLeafFactory
