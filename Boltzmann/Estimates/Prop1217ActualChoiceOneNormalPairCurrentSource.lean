module

public import Boltzmann.Estimates.Prop1217ActualChoiceOneNormalRestCurrentTransport
public import Boltzmann.Molecule.ActualNormalCRecoveredStep
public import Boltzmann.Molecule.Definition91ActualTwoFixedBottomSource

/-!
# Current C-two geometry and source reconstruction

The actual co-singleton fixed Two child of a current full molecule may be C.
Its two fixed ports are on the same side. They come from the two original
bond ports on that side; both serial strands therefore survive in the free
child. The actual old-line reader is a bijection, including all original
empty lines. There is no extra phase coordinate of the normal-C Three
factory.

The source constructions below retain the original causal prefix, current
free history, copied boundary and signed clocks. Native own-volume estimates
are not substituted for an ancestor source identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open RawIncidence.OvSegment AffectedSegmentPorts GeneralCutRaw GeneralCutArity
open GeneralCutLinePath GeneralCutInheritedEnds
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open OriginalSelectedAdjacentPorts CanonicalSelectedCutPortFiber TerminalFixedLine
open ActualNormalCSourceReadback BackwardPrefixRestriction BackwardSpectatorReconstruction
open GrowingPrefixForwardJoint LiveLineJointReversal BackwardPrefixJoint LiveLineRestriction
open ActualNormalCLastStep ActualNormalCFreeRawAngular ActualNormalCFreeReadback
open ActualNormalCFreeBottom RegularJointBackwardAssembly BackwardPrefixSuccessor
open ActualNativeFreeSpine ActualNativeKeptFreeReadback ActualRecoveredClockCapDescent
open GeneralCutRawStateRecovery MoleculeData.GeneralCutOutputNormalization
open RawIncidence.OvSegment.GeneralCutRegularContactSupport
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutPhaseReader
open scoped ENNReal

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "M" => source.incidence
local notation "S" => (Finset.univ.erase site)
local notation "Whole" => MoleculeData.incidence (generalCutData source wf S)
local notation "Free" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData source wf S false)
local notation "fwf" => generalCutOutputData_wellFormed source wf S true
local notation "bwf" => generalCutOutputData_wellFormed source wf S false

private theorem selected_original_edge_same_cut
    {R : RawIncidence} (path : R.LinePathWellFormed) (acyclic : R.ParentAcyclic)
    (selection : Finset R.Atom) (first last : R.Port)
    (firstSide : R.portSide first = .bottom) (lastSide : R.portSide last = .top)
    (firstSelected : R.portAtom first ∈ selection) (lastSelected : R.portAtom last ∈ selection)
    (same : R.portEdge first = R.portEdge last) :
    (generalCutIncidence path acyclic selection).portEdge first =
      (generalCutIncidence path acyclic selection).portEdge last := by
  let segment := R.maximalOvSegmentOf (R.portEdge first)
  have firstMember : R.portEdge first ∈ segment.val := R.mem_maximalOvSegmentOf _
  have lastMember : R.portEdge last ∈ segment.val := by
    rw [← same]
    exact firstMember
  have adjacent := (original_opposite_ports_same_edge_iff_adjacent path acyclic
    segment first last firstMember lastMember firstSide lastSide).mp same
  apply (selected_port_fiber_iff path acyclic selection segment first last
    firstMember lastMember firstSide lastSide firstSelected lastSelected).mpr
  exact ⟨by omega, fun middle below above => by omega⟩


instance c_two_actualSource_sFinite (data : MoleculeData) (wellFormed : data.WellFormed)
    (d : ℕ) (epsilon : ℝ) : SFinite (actualSource data wellFormed d epsilon) :=
  (canonicalSchedule wellFormed).sFinite_definition73ScheduledRegularJointMeasure
    (canonicalFamily wellFormed) epsilon

private theorem c_two_output_port_read
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (port : (Fixed).Port) :
    let original := (generalCutOutputPortEquiv source wf S false port).val
    (M).portAtom original = site ∧
      (Fixed).portSide port = (M).portSide original ∧
      ((Fixed).edgeForm ((Fixed).portEdge port) = .nonemptyEnd .fixed ↔
        (M).edgeForm ((M).portEdge original) = .bond) := by
  intro original
  have atSite : (M).portAtom original = site := by
    have outside := of_decide_eq_false
      (generalCutOutputPortEquiv source wf S false port).property
    by_contra different
    exact outside (Finset.mem_erase.mpr ⟨different, Finset.mem_univ _⟩)
  let realization := generalCutOutputRealization source wf S false
  have sideRead := realization.portSide_map (realization.portEquiv.symm port)
  change (Fixed).portSide (realization.portEquiv (realization.portEquiv.symm port)) =
    (M).portSide original at sideRead
  have edgeRead := realization.portEdge_map (realization.portEquiv.symm port)
  have formRead := realization.edgeForm_map (realization.portEquiv.symm port).edge
  rw [← edgeRead, Equiv.apply_symm_apply] at formRead
  have freeIff : (Fixed).edgeForm ((Fixed).portEdge port) = .nonemptyEnd .free ↔
      (M).edgeForm ((M).portEdge original) = .nonemptyEnd .free := by
    rw [formRead]
    exact ActualNormalCCarriers.cut_port_free_iff_original source wf site kind original atSite
  have noEmpty (edge : (Fixed).Edge) : (Fixed).edgeForm edge ≠ .emptyEnd := by
    intro empty
    let whole := generalCutOutputEdgeEquiv source wf S false edge
    have wholeEmpty : (Whole).edgeForm whole.val = .emptyEnd :=
      (generalCutOutputEdgeEquiv_edgeForm source wf S false edge).trans empty
    exact (of_decide_eq_false whole.property)
      (generalCutEdgeFree_of_emptyEnd source wf S whole.val wholeEmpty)
  have onlyAtom (atom : (Fixed).Atom) :
      (generalCutOutputAtomEquiv source wf S false atom).val = site := by
    have outside := of_decide_eq_false
      (generalCutOutputAtomEquiv source wf S false atom).property
    by_contra different
    exact outside (Finset.mem_erase.mpr ⟨different, Finset.mem_univ _⟩)
  have sameAtom (first last : (Fixed).Atom) : first = last := by
    apply (generalCutOutputAtomEquiv source wf S false).injective
    exact Subtype.ext ((onlyAtom first).trans (onlyAtom last).symm)
  have notBond : (Fixed).edgeForm ((Fixed).portEdge port) ≠ .bond := by
    intro bond
    let edge : (Fixed).BondEdge := ⟨(Fixed).portEdge port, bond⟩
    have relation : (Fixed).Parent ((bwf).linePathWellFormed.bondOrientation.parentAtom edge)
        ((bwf).linePathWellFormed.bondOrientation.childAtom edge) :=
      ⟨edge.val, (bwf).linePathWellFormed.bondOrientation.parentVia_endpoints edge⟩
    exact (bwf).parentAcyclic.parent_ne relation (sameAtom _ _)
  refine ⟨atSite, by simpa only [Equiv.apply_symm_apply] using sideRead, ?_⟩
  constructor
  · intro fixed
    by_contra nonbond
    have inherited := generalCutRaw_inherited_portForm wf.linePathWellFormed
      wf.parentAcyclic S original nonbond
    have originalFixed : (M).edgeForm ((M).portEdge original) = .nonemptyEnd .fixed :=
      inherited.symm.trans (formRead.symm.trans fixed)
    exact ((M).isFull_iff_no_fixedEnd.mp full _) originalFixed
  · intro bond
    have notFree : (Fixed).edgeForm ((Fixed).portEdge port) ≠ .nonemptyEnd .free := by
      intro free
      have originalFree := freeIff.mp free
      rw [bond] at originalFree
      cases originalFree
    cases form : (Fixed).edgeForm ((Fixed).portEdge port) with
    | bond => exact False.elim (notBond form)
    | emptyEnd => exact False.elim (noEmpty _ form)
    | nonemptyEnd status =>
        cases status with
        | fixed => rfl
        | free => exact False.elim (notFree form)

private theorem c_two_original_bond_side
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ) :
    ∃ side : Side, ∀ port : (M).Port, (M).portAtom port = site →
      ((M).edgeForm ((M).portEdge port) = .bond ↔ (M).portSide port = side) := by
  obtain ⟨atom, allAtoms, two⟩ := shape
  have onlyAtom (other : (Fixed).Atom) : other = atom :=
    Finset.mem_singleton.mp (allAtoms ▸ Finset.mem_univ other)
  have actualKind : (Fixed).atomKind atom = .C :=
    ActualNormalCNativeState.fixed_kind source wf site kind atom
  have balance := (Fixed).pieceDegree_add_card_fixedPiecePortsAt
    (bwf).atomsHaveTwoTopPorts (bwf).atomsHaveTwoBottomPorts Finset.univ Finset.univ atom
  have fixedCard : ((Fixed).fixedPiecePortsAt Finset.univ Finset.univ atom).card = 2 := by
    have degree := two.1
    omega
  have fixedMember (port : (Fixed).Port) :
      port ∈ (Fixed).fixedPiecePortsAt Finset.univ Finset.univ atom ↔
        (Fixed).edgeForm ((Fixed).portEdge port) = .nonemptyEnd .fixed := by
    rw [(Fixed).mem_fixedPiecePortsAt,
      (Fixed).piecePortForm_of_inside ((Fixed).segmentIntact_univ _) ((Fixed).segmentIntact_univ _)]
    simp only [onlyAtom, true_and]
  obtain ⟨side, fixedSide⟩ : ∃ side : Side,
      ∀ port ∈ (Fixed).fixedPiecePortsAt Finset.univ Finset.univ atom,
        (Fixed).portSide port = side := by
    rcases two.2.1 actualKind with top | bottom
    · exact ⟨.top, top⟩
    · exact ⟨.bottom, bottom⟩
  have fixedIff (port : (Fixed).Port) :
      (Fixed).edgeForm ((Fixed).portEdge port) = .nonemptyEnd .fixed ↔
        (Fixed).portSide port = side := by
    constructor
    · intro form
      exact fixedSide port ((fixedMember port).mpr form)
    · intro atSide
      cases side with
      | top =>
          have subset : (Fixed).fixedPiecePortsAt Finset.univ Finset.univ atom ⊆
              (Fixed).topPortsAt atom := by
            intro value member
            exact ((Fixed).mem_topPortsAt atom value).mpr ⟨onlyAtom _, fixedSide value member⟩
          have equal := Finset.eq_of_subset_of_card_le subset
            (show ((Fixed).topPortsAt atom).card ≤
              ((Fixed).fixedPiecePortsAt Finset.univ Finset.univ atom).card by
                rw [(Fixed).card_topPortsAt (bwf).atomsHaveTwoTopPorts, fixedCard])
          apply (fixedMember port).mp
          rw [equal]
          exact ((Fixed).mem_topPortsAt atom port).mpr ⟨onlyAtom _, atSide⟩
      | bottom =>
          have subset : (Fixed).fixedPiecePortsAt Finset.univ Finset.univ atom ⊆
              (Fixed).bottomPortsAt atom := by
            intro value member
            exact ((Fixed).mem_bottomPortsAt atom value).mpr ⟨onlyAtom _, fixedSide value member⟩
          have equal := Finset.eq_of_subset_of_card_le subset
            (show ((Fixed).bottomPortsAt atom).card ≤
              ((Fixed).fixedPiecePortsAt Finset.univ Finset.univ atom).card by
                rw [(Fixed).card_bottomPortsAt (bwf).atomsHaveTwoBottomPorts, fixedCard])
          apply (fixedMember port).mp
          rw [equal]
          exact ((Fixed).mem_bottomPortsAt atom port).mpr ⟨onlyAtom _, atSide⟩
  refine ⟨side, ?_⟩
  intro port atSite
  let retained : {port : (M).Port // decide ((M).portAtom port ∈ S) = false} :=
    ⟨port, by apply decide_eq_false; rw [atSite]; exact Finset.notMem_erase site Finset.univ⟩
  let decoder := generalCutOutputPortEquiv source wf S false
  let actual := decoder.symm retained
  have original : (decoder actual).val = port :=
    congrArg Subtype.val (decoder.apply_symm_apply retained)
  have read := c_two_output_port_read source wf site full kind actual
  dsimp only at read
  rw [original] at read
  exact read.2.2.symm.trans ((fixedIff actual).trans (by rw [read.2.1]))

private theorem free_end_inherited
    (side : Side)
    (bondSide : ∀ port : (M).Port, (M).portAtom port = site →
      (M).edgeForm ((M).portEdge port) = .bond → (M).portSide port = side)
    (edge : (Whole).Edge) (onSide : (Whole).IsEndOnSide side edge)
    (free : GeneralCutEdgeFree source wf S edge) :
    ∃ original : ↥(M).endEdges, (M).IsEndOnSide side original.val ∧
      generalCutRetainedEnd wf.linePathWellFormed wf.parentAcyclic S original = edge := by
  obtain ⟨untouched | ⟨edgeClass, localEdge⟩, rfl⟩ :=
    (generalCutEdgeNaming wf.linePathWellFormed wf.parentAcyclic S).surjective edge
  · have originalSide : (M).IsEndOnSide side untouched.val := by
      change (generalCutRaw wf.linePathWellFormed wf.parentAcyclic S).IsEndOnSide side
        (generalCutEdgeNaming wf.linePathWellFormed wf.parentAcyclic S (Sum.inl untouched)) at onSide
      rw [RawIncidence.isEndOnSide_iff, RawIncidence.mem_endEdges,
        generalCutRaw_untouched_edgeForm, generalCutRaw_untouched_ports] at onSide
      exact ((M).isEndOnSide_iff side untouched.val).mpr
        ⟨((M).mem_endEdges untouched.val).mpr onSide.1, onSide.2⟩
    exact ⟨⟨untouched.val, ((M).isEndOnSide_iff side untouched.val).mp originalSide |>.1⟩,
      originalSide, rfl⟩
  · obtain ⟨endMember, empty | ⟨port, member, atSide⟩⟩ :=
      ((Whole).isEndOnSide_iff side _).mp onSide
    · exact False.elim ((generalCutRaw_affected_not_empty wf.linePathWellFormed
        wf.parentAcyclic S edgeClass localEdge) empty)
    · have incident := ((Whole).mem_portsOfEdge _ port).mp member
      have selected := (generalCutEdgeFree_iff_of_port source wf S _ port incident).mp free
      obtain ⟨localPort, samePort, _⟩ :=
        (generalCutRaw_affected_fiber wf.linePathWellFormed wf.parentAcyclic S
          edgeClass localEdge port).mp incident
      obtain ⟨bond, edgeRead⟩ := localPort.property
      have originalBond : (M).edgeForm ((M).portEdge port) = .bond := by
        rw [← samePort, edgeRead]
        exact bond.val.property
      let actualBond : (M).BondEdge := ⟨(M).portEdge port, originalBond⟩
      let opposite : Side := match side with | .bottom => .top | .top => .bottom
      let other := wf.linePathWellFormed.bondOrientation.portOnSide actualBond opposite
      have otherSide : (M).portSide other = opposite :=
        wf.linePathWellFormed.bondOrientation.portSide_portOnSide actualBond opposite
      have otherEdge : (M).portEdge other = (M).portEdge port :=
        wf.linePathWellFormed.bondOrientation.portEdge_portOnSide actualBond opposite
      have otherBond : (M).edgeForm ((M).portEdge other) = .bond := by
        rw [otherEdge]
        exact originalBond
      have otherSelected : (M).portAtom other ∈ S := by
        apply Finset.mem_erase.mpr
        refine ⟨?_, Finset.mem_univ _⟩
        intro atSite
        have impossible := otherSide.symm.trans
          (bondSide other atSite otherBond)
        cases side <;> simp only [opposite, reduceCtorEq] at impossible
      change (M).portSide port = side at atSide
      have otherIncident : (Whole).portEdge other =
          generalCutEdgeNaming wf.linePathWellFormed wf.parentAcyclic S
            (Sum.inr ⟨edgeClass, localEdge⟩) := by
        have sameCut : (Whole).portEdge other = (Whole).portEdge port := by
          cases side with
          | bottom =>
              exact (selected_original_edge_same_cut wf.linePathWellFormed wf.parentAcyclic
                S port other atSide otherSide selected otherSelected otherEdge.symm).symm
          | top =>
              exact selected_original_edge_same_cut wf.linePathWellFormed wf.parentAcyclic
                S other port otherSide atSide otherSelected selected otherEdge
        exact sameCut.trans incident
      have cutBond : (Whole).edgeForm
          (generalCutEdgeNaming wf.linePathWellFormed wf.parentAcyclic S
            (Sum.inr ⟨edgeClass, localEdge⟩)) = .bond := by
        have atPort : (Whole).EdgeAtAtomOnSide ((M).portAtom port) side
            (generalCutEdgeNaming wf.linePathWellFormed wf.parentAcyclic S
              (Sum.inr ⟨edgeClass, localEdge⟩)) :=
          ((Whole).edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, rfl, atSide, incident⟩
        have atOther : (Whole).EdgeAtAtomOnSide ((M).portAtom other) opposite
            (generalCutEdgeNaming wf.linePathWellFormed wf.parentAcyclic S
              (Sum.inr ⟨edgeClass, localEdge⟩)) :=
          ((Whole).edgeAtAtomOnSide_iff _ _ _).mpr ⟨other, rfl, otherSide, otherIncident⟩
        cases side with
        | bottom =>
            exact (generalCutData_wellFormed source wf S).linePathWellFormed.edgeForm_eq_bond_of_bottom_top_incidence
              atPort atOther
        | top =>
            exact (generalCutData_wellFormed source wf S).linePathWellFormed.edgeForm_eq_bond_of_bottom_top_incidence
              atOther atPort
      have forms := ((Whole).mem_endEdges _).mp endMember
      rw [cutBond] at forms
      simp only [reduceCtorEq, or_self] at forms

private theorem free_line_end (side : Side) (line : (Free).Line) :
    ∃ edge : (Whole).Edge, (Whole).IsEndOnSide side edge ∧
      GeneralCutEdgeFree source wf S edge ∧
      (Whole).lineOfEdge edge =
        ((generalCutOutputRealization source wf S true).lineEquiv.symm line).val := by
  let restriction := generalCutOutputRealization source wf S true
  let retained := restriction.lineEquiv.symm line
  cases side with
  | bottom =>
      let edge := retained.bottomEnd restriction.sourceWellFormed
      refine ⟨edge.val.val, edge.val.property, ?_, ?_⟩
      · exact of_decide_eq_true
          ((generalCutOutput_component_mem_iff source wf S true edge.val.val).mp edge.property)
      · exact restriction.sourceWellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf retained.val
  | top =>
      let edge := retained.topEnd restriction.sourceWellFormed
      refine ⟨edge.val.val, edge.val.property, ?_, ?_⟩
      · exact of_decide_eq_true
          ((generalCutOutput_component_mem_iff source wf S true edge.val.val).mp edge.property)
      · exact restriction.sourceWellFormed.lineEndWellFormed.lineOfEdge_topEndOf retained.val

private theorem original_end_unique (wf : source.WellFormed)
    (side : Side) (first last : (M).Edge)
    (firstEnd : (M).IsEndOnSide side first) (lastEnd : (M).IsEndOnSide side last)
    (same : (M).lineOfEdge first = (M).lineOfEdge last) : first = last := by
  cases side with
  | bottom =>
      exact (wf.lineEndWellFormed.existsUnique_bottomEnd ((M).lineOfEdge first)).unique
        ⟨firstEnd, rfl⟩ ⟨lastEnd, same.symm⟩
  | top =>
      exact (wf.lineEndWellFormed.existsUnique_topEnd ((M).lineOfEdge first)).unique
        ⟨firstEnd, rfl⟩ ⟨lastEnd, same.symm⟩

private theorem free_line_inherited_end
    (side : Side)
    (bondSide : ∀ port : (M).Port, (M).portAtom port = site →
      (M).edgeForm ((M).portEdge port) = .bond → (M).portSide port = side)
    (line : (Free).Line) :
    ∃ original : ↥(M).endEdges, (M).IsEndOnSide side original.val ∧
      (Whole).lineOfEdge (generalCutRetainedEnd wf.linePathWellFormed wf.parentAcyclic S original) =
        ((generalCutOutputRealization source wf S true).lineEquiv.symm line).val ∧
      (M).lineOfEdge original.val = outputOldLine source wf S true line := by
  obtain ⟨edge, onSide, free, owner⟩ := free_line_end source wf site side line
  obtain ⟨original, originalSide, inherited⟩ :=
    free_end_inherited source wf site side bondSide edge onSide free
  refine ⟨original, originalSide, (congrArg (Whole).lineOfEdge inherited).trans owner, ?_⟩
  have oldOwner := congrArg
    (generalCutRaw wf.linePathWellFormed wf.parentAcyclic S).toyCutRelineOldLine owner
  change (generalCutRaw wf.linePathWellFormed wf.parentAcyclic S).toyCutRelineOldLine
    ((generalCutRaw wf.linePathWellFormed wf.parentAcyclic S).toyCutReline.lineOfEdge edge) =
      outputOldLine source wf S true line at oldOwner
  rw [RawIncidence.toyCutRelineOldLine_lineOfEdge, ← inherited] at oldOwner
  exact (generalCutRaw_untouched_lineOfEdge wf.linePathWellFormed wf.parentAcyclic S
    (generalCutEndUntouched wf.linePathWellFormed S original)).symm.trans oldOwner


private theorem selected_port_owner_mem_range
    (source : MoleculeData) (wf : source.WellFormed)
    (selection : Finset source.incidence.Atom) (port : source.incidence.Port)
    (selected : source.incidence.portAtom port ∈ selection) :
    source.incidence.lineOfEdge (source.incidence.portEdge port) ∈
      Set.range (outputOldLine source wf selection true) := by
  let decode := generalCutOutputPortEquiv source wf selection true
  let retained : {port : source.incidence.Port // decide (source.incidence.portAtom port ∈ selection) = true} :=
    ⟨port, decide_eq_true selected⟩
  let actual := decode.symm retained
  have original : (decode actual).val = port :=
    congrArg Subtype.val (decode.apply_symm_apply retained)
  refine ⟨(generalCutOutputData source wf selection true).incidence.lineOfEdge
    ((generalCutOutputData source wf selection true).incidence.portEdge actual), ?_⟩
  have read := outputOldLine_port source wf selection true actual
  change outputOldLine source wf selection true
      ((generalCutOutputData source wf selection true).incidence.lineOfEdge
        ((generalCutOutputData source wf selection true).incidence.portEdge actual)) =
    source.incidence.lineOfEdge (source.incidence.portEdge (decode actual).val) at read
  exact read.trans (congrArg (fun original => source.incidence.lineOfEdge
    (source.incidence.portEdge original)) original)

private theorem c_two_oldLine_bijective
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ) :
    Function.Bijective (outputOldLine source wf S true) := by
  obtain ⟨side, bondSide⟩ := c_two_original_bond_side source wf site full kind shape
  constructor
  · intro first last same
    obtain ⟨firstEnd, firstSide, firstRead, firstOwner⟩ :=
      free_line_inherited_end source wf site side (fun p atSite bond =>
        (bondSide p atSite).mp bond) first
    obtain ⟨lastEnd, lastSide, lastRead, lastOwner⟩ :=
      free_line_inherited_end source wf site side (fun p atSite bond =>
        (bondSide p atSite).mp bond) last
    have ends : firstEnd = lastEnd := Subtype.ext
      (original_end_unique source wf side firstEnd.val lastEnd.val firstSide lastSide
        (firstOwner.trans (same.trans lastOwner.symm)))
    apply (generalCutOutputRealization source wf S true).lineEquiv.symm.injective
    apply Subtype.ext
    exact firstRead.symm.trans ((congrArg
      (fun original => (Whole).lineOfEdge
        (generalCutRetainedEnd wf.linePathWellFormed wf.parentAcyclic S original)) ends).trans lastRead)
  · intro line
    obtain ⟨edge, endSide, owner⟩ : ∃ edge : (M).Edge,
        (M).IsEndOnSide side edge ∧ (M).lineOfEdge edge = line := by
      cases side with
      | bottom =>
          let edge := wf.linePathWellFormed.lineEnds.bottomEndOf line
          exact ⟨edge.val, edge.property, wf.linePathWellFormed.lineEnds.lineOfEdge_bottomEndOf line⟩
      | top =>
          let edge := wf.linePathWellFormed.lineEnds.topEndOf line
          exact ⟨edge.val, edge.property, wf.linePathWellFormed.lineEnds.lineOfEdge_topEndOf line⟩
    obtain ⟨endMember, empty | ⟨port, member, atSide⟩⟩ :=
      ((M).isEndOnSide_iff side edge).mp endSide
    · have retained := ActualNormalCLineSplit.original_empty_line_mem_range source wf S edge empty
      exact owner ▸ retained
    · have edgeRead := ((M).mem_portsOfEdge edge port).mp member
      have notSite : (M).portAtom port ≠ site := by
        intro atSite
        have bond := (bondSide port atSite).mpr atSide
        rw [edgeRead] at bond
        have forms := ((M).mem_endEdges edge).mp endMember
        rw [bond] at forms
        simp only [reduceCtorEq, or_self] at forms
      have retained := selected_port_owner_mem_range source wf S port
        (Finset.mem_erase.mpr ⟨notSite, Finset.mem_univ _⟩)
      exact ((congrArg (M).lineOfEdge edgeRead).trans owner) ▸ retained

private def cTwoLineEquiv
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ) : (Free).Line ≃ (M).Line :=
  Equiv.ofBijective (outputOldLine source wf S true)
    (c_two_oldLine_bijective source wf site full kind shape)

private def cTwoLineEmbedding
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ) : (Free).Line ↪ (M).Line :=
  (cTwoLineEquiv source wf site full kind shape).toEmbedding

private theorem c_two_prefix_owners
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ)
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (position : Fin (Free).atomCount) :
    let owners := actualBottomOwnerPair (freeSchedule source wf site schedule)
      (freePresentations source wf site presentations) position
    (cTwoLineEmbedding source wf site full kind shape owners.1,
      cTwoLineEmbedding source wf site full kind shape owners.2) =
      actualBottomOwnerPair schedule presentations
        ⟨position.val, Nat.lt_of_lt_of_le position.isLt
          (free_count_le source wf site schedule last)⟩ := by
  have owners := outputOldLine_originalPresentation_bottomOwners source wf S true
    presentations ((freeSchedule source wf site schedule).atomAt position)
  dsimp only at owners
  rw [freeSchedule_originalAtom source wf site schedule last] at owners
  simpa only [cTwoLineEmbedding, cTwoLineEquiv, Equiv.toEmbedding, Equiv.ofBijective_apply,
    Function.Embedding.coeFn_mk, freePresentations, actualBottomOwnerPair] using owners

private theorem c_two_backward_prefix_eq_map_extend
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ)
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    {d : ℕ} (epsilon : ℝ) (top : Definition73LinePhaseConfiguration d (M)) :
    backwardPrefixKernel schedule wf.linePathWellFormed presentations epsilon
      (Free).atomCount (free_count_le source wf site schedule last) top =
      (backwardPrefixKernel (freeSchedule source wf site schedule) (fwf).linePathWellFormed
        (freePresentations source wf site presentations) epsilon (Free).atomCount le_rfl
        (LiveLineRestriction.lineRestrict (cTwoLineEmbedding source wf site full kind shape) top)).map
          (historyExtend (cTwoLineEmbedding source wf site full kind shape)
            wf.linePathWellFormed (fwf).linePathWellFormed (Free).atomCount top) := by
  refine backwardPrefixKernel_eq_map_extend
    (cTwoLineEmbedding source wf site full kind shape)
    schedule wf.linePathWellFormed presentations
    (freeSchedule source wf site schedule) (fwf).linePathWellFormed
    (freePresentations source wf site presentations) epsilon (Free).atomCount
    (free_count_le source wf site schedule last) le_rfl ?_ ?_ top
  · intro position
    exact c_two_prefix_owners source wf site full kind shape schedule last presentations position
  · intro position
    exact free_prefix_kind source wf site schedule last position


private theorem exists_last_schedule
    {R : RawIncidence} (base : R.Definition73AtomLinearization) (site : R.Atom)
    (noParent : ∀ parent : R.Atom, ¬ R.Parent parent site) :
    ∃ schedule : R.Definition73AtomLinearization,
      (schedule.indexOf site).val + 1 = R.atomCount := by
  classical
  let rank : Definition73RealAtomTimes R := fun atom =>
    if atom = site then (R.atomCount : ℝ) else ((base.indexOf atom).val : ℝ)
  have order (parent child : R.Atom) (relation : R.Parent parent child) :
      rank child < rank parent := by
    have childNe : child ≠ site := fun equal => noParent parent (equal ▸ relation)
    by_cases parentEq : parent = site
    · simp only [rank, ite_eq_right childNe, ite_eq_left parentEq]
      exact_mod_cast (base.indexOf child).isLt
    · simp only [rank, ite_eq_right childNe, ite_eq_right parentEq]
      have indexed : (base.indexOf child).val < (base.indexOf parent).val :=
        base.indexOf_lt_of_parent relation
      exact_mod_cast indexed
  obtain ⟨schedule, ordered⟩ :=
    RawIncidence.exists_definition73WeakChronologicalLinearization rank order
  have positive : 0 < R.atomCount := by
    have bounded := (base.indexOf site).isLt
    omega
  let last : Fin R.atomCount := ⟨R.atomCount - 1, by omega⟩
  have before : schedule.indexOf site ≤ last := by
    change (schedule.indexOf site).val ≤ R.atomCount - 1
    have bounded := (schedule.indexOf site).isLt
    omega
  have monotone := ordered before
  change rank (schedule.atomAt (schedule.indexOf site)) ≤
    rank (schedule.atomAt last) at monotone
  rw [schedule.atomAt_indexOf] at monotone
  have siteRank : rank site = (R.atomCount : ℝ) := by simp only [rank, ite_true]
  by_cases atLast : schedule.atomAt last = site
  · have index : schedule.indexOf site = last := by
      rw [← atLast, schedule.indexOf_atomAt]
    refine ⟨schedule, ?_⟩
    have value := congrArg Fin.val index
    change (schedule.indexOf site).val = R.atomCount - 1 at value
    omega
  · have smaller : rank (schedule.atomAt last) < (R.atomCount : ℝ) := by
      simp only [rank, ite_eq_right atLast]
      exact_mod_cast (base.indexOf (schedule.atomAt last)).isLt
    rw [siteRank] at monotone
    exact False.elim (not_lt_of_ge monotone smaller)

private theorem exists_first_schedule
    {R : RawIncidence} (base : R.Definition73AtomLinearization) (site : R.Atom)
    (noChild : ∀ child : R.Atom, ¬ R.Parent site child) :
    ∃ schedule : R.Definition73AtomLinearization,
      (schedule.indexOf site).val = 0 := by
  classical
  let rank : Definition73RealAtomTimes R := fun atom =>
    if atom = site then 0 else ((base.indexOf atom).val : ℝ) + 1
  have order (parent child : R.Atom) (relation : R.Parent parent child) :
      rank child < rank parent := by
    have parentNe : parent ≠ site := fun equal => noChild child (equal ▸ relation)
    by_cases childEq : child = site
    · simp only [rank, ite_eq_left childEq, ite_eq_right parentNe]
      positivity
    · simp only [rank, ite_eq_right childEq, ite_eq_right parentNe]
      have indexed : ((base.indexOf child).val : ℝ) <
          ((base.indexOf parent).val : ℝ) := by
        have ordered : (base.indexOf child).val < (base.indexOf parent).val :=
          base.indexOf_lt_of_parent relation
        exact_mod_cast ordered
      linarith
  obtain ⟨schedule, ordered⟩ :=
    RawIncidence.exists_definition73WeakChronologicalLinearization rank order
  have positive : 0 < R.atomCount := by
    have bounded := (base.indexOf site).isLt
    omega
  let first : Fin R.atomCount := ⟨0, positive⟩
  have before : first ≤ schedule.indexOf site := by
    change 0 ≤ (schedule.indexOf site).val
    exact Nat.zero_le _
  have monotone := ordered before
  change rank (schedule.atomAt first) ≤
    rank (schedule.atomAt (schedule.indexOf site)) at monotone
  rw [schedule.atomAt_indexOf] at monotone
  have siteRank : rank site = 0 := by simp only [rank, ite_true]
  by_cases atFirst : schedule.atomAt first = site
  · have index : schedule.indexOf site = first := by
      rw [← atFirst, schedule.indexOf_atomAt]
    exact ⟨schedule, congrArg Fin.val index⟩
  · have greater : 0 < rank (schedule.atomAt first) := by
      simp only [rank, ite_eq_right atFirst]
      positivity
    rw [siteRank] at monotone
    exact False.elim (not_lt_of_ge monotone greater)


private theorem c_two_extreme_schedule
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ) :
    ∃ (side : Side) (schedule : (M).Definition73AtomLinearization),
      (∀ port : (M).Port, (M).portAtom port = site →
        ((M).edgeForm ((M).portEdge port) = .bond ↔ (M).portSide port = side)) ∧
      (side = .bottom → (schedule.indexOf site).val + 1 = (M).atomCount) ∧
      (side = .top → (schedule.indexOf site).val = 0) := by
  obtain ⟨side, bonds⟩ := c_two_original_bond_side source wf site full kind shape
  let base := wf.parentAcyclic.definition73AtomLinearization
  cases side with
  | bottom =>
      have noParent (parent : (M).Atom) : ¬ (M).Parent parent site := by
        rintro ⟨edge, form, _, incidence⟩
        obtain ⟨port, atSite, atTop, edgeRead⟩ :=
          ((M).edgeAtAtomOnSide_iff site .top edge).mp incidence
        have bond : (M).edgeForm ((M).portEdge port) = .bond := edgeRead.symm ▸ form
        have impossible := ((bonds port atSite).mp bond).symm.trans atTop
        cases impossible
      obtain ⟨schedule, last⟩ := exists_last_schedule base site noParent
      exact ⟨.bottom, schedule, bonds, fun _ => last, fun impossible => by cases impossible⟩
  | top =>
      have noChild (child : (M).Atom) : ¬ (M).Parent site child := by
        rintro ⟨edge, form, incidence, _⟩
        obtain ⟨port, atSite, atBottom, edgeRead⟩ :=
          ((M).edgeAtAtomOnSide_iff site .bottom edge).mp incidence
        have bond : (M).edgeForm ((M).portEdge port) = .bond := edgeRead.symm ▸ form
        have impossible := ((bonds port atSite).mp bond).symm.trans atBottom
        cases impossible
      obtain ⟨schedule, first⟩ := exists_first_schedule base site noChild
      exact ⟨.top, schedule, bonds, (fun impossible => by cases impossible), fun _ => first⟩

private def cTwoPhaseLift
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ) (d : ℕ) :
    Definition73LinePhaseConfiguration d (Free) ≃ᵐ Definition73LinePhaseConfiguration d (M) :=
  MeasurableEquiv.piCongrLeft (fun _ : (M).Line => PhasePoint d)
    (cTwoLineEquiv source wf site full kind shape)

private theorem c_two_phase_restrict_lift
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ) {d : ℕ}
    (top : Definition73LinePhaseConfiguration d (Free)) :
    lineRestrict (cTwoLineEmbedding source wf site full kind shape)
      (cTwoPhaseLift source wf site full kind shape d top) = top := by
  funext line
  exact MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : (M).Line => PhasePoint d) (cTwoLineEquiv source wf site full kind shape) top line

private theorem c_two_phase_lift_measurePreserving
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ) (d : ℕ) :
    MeasurePreserving (cTwoPhaseLift source wf site full kind shape d)
      (volume : Measure (Definition73LinePhaseConfiguration d (Free)))
      (volume : Measure (Definition73LinePhaseConfiguration d (M))) :=
  volume_measurePreserving_piCongrLeft
    (fun _ : (M).Line => PhasePoint d) (cTwoLineEquiv source wf site full kind shape)

private def cTwoHistoryLift
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ) {d : ℕ} (count : ℕ) :
    Definition73GrowingHistoryPrefix d (Free) count → Definition73GrowingHistoryPrefix d (M) count :=
  historyExtend (cTwoLineEmbedding source wf site full kind shape)
    wf.linePathWellFormed (fwf).linePathWellFormed count (fun _ => 0)

private theorem c_two_history_extend_eq_lift
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ) {d : ℕ} (count : ℕ)
    (top : Definition73LinePhaseConfiguration d (M))
    (history : Definition73GrowingHistoryPrefix d (Free) count) :
    historyExtend (cTwoLineEmbedding source wf site full kind shape)
      wf.linePathWellFormed (fwf).linePathWellFormed count top history =
        cTwoHistoryLift source wf site full kind shape count history := by
  apply Prod.ext
  · apply (definition73BottomEndToLinePhaseMeasurableEquiv wf.linePathWellFormed.lineEnds d).injective
    dsimp only [cTwoHistoryLift, historyExtend, bottomExtend]
    rw [MeasurableEquiv.apply_symm_apply, MeasurableEquiv.apply_symm_apply]
    funext line
    obtain ⟨small, rfl⟩ := (cTwoLineEquiv source wf site full kind shape).surjective line
    exact (lineExtend_retained _ top _ small).trans (lineExtend_retained _ (fun _ => 0) _ small).symm
  · rfl

private theorem c_two_prefix_lintegral_lift
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ)
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (Q : Definition73GrowingHistoryPrefix d (M) (Free).atomCount → ℝ≥0∞)
    (hQ : Measurable Q) :
    (∫⁻ history, Q history
      ∂actualPrefixMeasure schedule wf.linePathWellFormed presentations epsilon
        (Free).atomCount (free_count_le source wf site schedule last)) =
      ∫⁻ history, Q (cTwoHistoryLift source wf site full kind shape (Free).atomCount history)
        ∂actualPrefixMeasure (freeSchedule source wf site schedule) (fwf).linePathWellFormed
          (freePresentations source wf site presentations) epsilon (Free).atomCount le_rfl := by
  let e := cTwoLineEmbedding source wf site full kind shape
  let smallSchedule := freeSchedule source wf site schedule
  let smallP := freePresentations source wf site presentations
  let lift := cTwoHistoryLift source wf site full kind shape (d := d) (Free).atomCount
  have measurableLift : Measurable lift :=
    measurable_historyExtend e wf.linePathWellFormed (fwf).linePathWellFormed
      (Free).atomCount (fun _ => 0)
  letI : SigmaFinite (volume : Measure (Definition73LinePhaseConfiguration d (M))) := by
    change SigmaFinite (Measure.pi fun _ : (M).Line => (volume : Measure (PhasePoint d)))
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite (volume : Measure (Definition73LinePhaseConfiguration d (Free))) := by
    change SigmaFinite (Measure.pi fun _ : (Free).Line => (volume : Measure (PhasePoint d)))
    exact Measure.pi.sigmaFinite _
  letI := isSFiniteKernel_backwardPrefixKernel (d := d) schedule wf.linePathWellFormed
    presentations epsilon (Free).atomCount (free_count_le source wf site schedule last)
  letI := isSFiniteKernel_backwardPrefixKernel (d := d) smallSchedule (fwf).linePathWellFormed
    smallP epsilon (Free).atomCount le_rfl
  have originalGraph : Measurable
      (fun history : Definition73GrowingHistoryPrefix d (M) (Free).atomCount =>
        (schedule.definition73GrowingLivePhaseReader wf.linePathWellFormed presentations
          (Free).atomCount (free_count_le source wf site schedule last) history, history)) :=
    (schedule.measurable_definition73GrowingLivePhaseReader wf.linePathWellFormed
      presentations (Free).atomCount (free_count_le source wf site schedule last)).prodMk measurable_id
  have smallGraph : Measurable
      (fun history : Definition73GrowingHistoryPrefix d (Free) (Free).atomCount =>
        (smallSchedule.definition73GrowingLivePhaseReader (fwf).linePathWellFormed smallP
          (Free).atomCount le_rfl history, history)) :=
    (smallSchedule.measurable_definition73GrowingLivePhaseReader (fwf).linePathWellFormed
      smallP (Free).atomCount le_rfl).prodMk measurable_id
  have measurableTest : Measurable
      (fun top : Definition73LinePhaseConfiguration d (Free) =>
        ∫⁻ history, Q (lift history)
          ∂backwardPrefixKernel smallSchedule (fwf).linePathWellFormed smallP epsilon
            (Free).atomCount le_rfl top) :=
    (hQ.comp measurableLift).lintegral_kernel
  calc
    _ = ∫⁻ pair, Q pair.2
        ∂(actualPrefixMeasure schedule wf.linePathWellFormed presentations epsilon
          (Free).atomCount (free_count_le source wf site schedule last)).map
          (fun history => (schedule.definition73GrowingLivePhaseReader wf.linePathWellFormed
            presentations (Free).atomCount (free_count_le source wf site schedule last) history, history)) :=
      (lintegral_map (hQ.comp measurable_snd) originalGraph).symm
    _ = ∫⁻ top : Definition73LinePhaseConfiguration d (M), ∫⁻ history, Q history
        ∂backwardPrefixKernel schedule wf.linePathWellFormed presentations epsilon
          (Free).atomCount (free_count_le source wf site schedule last) top := by
      rw [actualPrefixMeasure_joint_eq_backwardPrefixKernel schedule wf.linePathWellFormed
        presentations hd he (Free).atomCount (free_count_le source wf site schedule last)]
      exact Measure.lintegral_compProd (hQ.comp measurable_snd)
    _ = ∫⁻ top : Definition73LinePhaseConfiguration d (M), ∫⁻ history, Q (lift history)
        ∂backwardPrefixKernel smallSchedule (fwf).linePathWellFormed smallP epsilon
          (Free).atomCount le_rfl (lineRestrict e top) := by
      apply lintegral_congr
      intro top
      rw [c_two_backward_prefix_eq_map_extend source wf site full kind shape schedule last
        presentations epsilon top,
        lintegral_map hQ (measurable_historyExtend e wf.linePathWellFormed
          (fwf).linePathWellFormed (Free).atomCount top)]
      apply lintegral_congr
      intro history
      exact congrArg Q (c_two_history_extend_eq_lift source wf site full kind shape
        (Free).atomCount top history)
    _ = ∫⁻ top : Definition73LinePhaseConfiguration d (Free), ∫⁻ history, Q (lift history)
        ∂backwardPrefixKernel smallSchedule (fwf).linePathWellFormed smallP epsilon
          (Free).atomCount le_rfl top := by
      have changeVolume := (c_two_phase_lift_measurePreserving source wf site full kind shape d).lintegral_comp
        (measurableTest.comp (measurable_lineRestrict e))
      calc
        _ = ∫⁻ top : Definition73LinePhaseConfiguration d (Free), ∫⁻ history, Q (lift history)
            ∂backwardPrefixKernel smallSchedule (fwf).linePathWellFormed smallP epsilon
              (Free).atomCount le_rfl
              (lineRestrict e (cTwoPhaseLift source wf site full kind shape d top)) :=
          changeVolume.symm
        _ = _ := by
          apply lintegral_congr
          intro top
          exact congrArg
            (fun live : Definition73LinePhaseConfiguration d (Free) =>
              ∫⁻ history, Q (lift history)
                ∂backwardPrefixKernel smallSchedule (fwf).linePathWellFormed smallP epsilon
                  (Free).atomCount le_rfl live)
            (c_two_phase_restrict_lift source wf site full kind shape top)
    _ = ∫⁻ pair, Q (lift pair.2)
        ∂(volume : Measure (Definition73LinePhaseConfiguration d (Free))) ⊗ₘ
          backwardPrefixKernel smallSchedule (fwf).linePathWellFormed smallP epsilon
            (Free).atomCount le_rfl :=
      (Measure.lintegral_compProd ((hQ.comp measurableLift).comp measurable_snd)).symm
    _ = _ := by
      rw [← actualPrefixMeasure_joint_eq_backwardPrefixKernel smallSchedule (fwf).linePathWellFormed
        smallP hd he (Free).atomCount le_rfl]
      exact lintegral_map ((hQ.comp measurableLift).comp measurable_snd) smallGraph


private def cTwoRawRestore
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (pair : Definition73AllEdgeRealAssociatedVariables d (Free) × Definition73LocalPhaseTimeOutput d) :
    Definition73AllEdgeRealAssociatedVariables d (M) :=
  terminalDecode source wf site schedule last presentations
    (definition73GrowingHistoryAppend (Free).atomCount
      (cTwoHistoryLift source wf site full kind shape (Free).atomCount
        (freeHistoryOfRaw source wf site schedule presentations pair.1), pair.2))

private theorem measurable_cTwoRawRestore
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily) :
    Measurable (cTwoRawRestore source wf site full kind shape (d := d) schedule last presentations) :=
  (measurable_terminalDecode source wf site schedule last presentations).comp
    ((measurable_definition73GrowingHistoryAppend (d := d) («M» := M) (Free).atomCount).comp
      (((measurable_historyExtend (cTwoLineEmbedding source wf site full kind shape)
        wf.linePathWellFormed (fwf).linePathWellFormed (Free).atomCount (fun _ => 0)).comp
          ((measurable_freeHistoryOfRaw source wf site schedule presentations).comp measurable_fst)).prodMk
            measurable_snd))

private def cTwoContactKernel
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ) (d : ℕ)
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    Kernel (Definition73AllEdgeRealAssociatedVariables d (Free)) (Definition73LocalPhaseTimeOutput d) :=
  (definition73PhaseTimeRegularContactKernel d .C).comap
    (fun state => (epsilon, siteInput source site presentations
      (schedule.definition73GrowingLivePhaseReader wf.linePathWellFormed presentations
        (Free).atomCount (free_count_le source wf site schedule last)
        (cTwoHistoryLift source wf site full kind shape (Free).atomCount
          (freeHistoryOfRaw source wf site schedule presentations state)))))
    (measurable_const.prodMk ((measurable_siteInput source site presentations).comp
      ((schedule.measurable_definition73GrowingLivePhaseReader wf.linePathWellFormed presentations
        (Free).atomCount (free_count_le source wf site schedule last)).comp
        ((measurable_historyExtend (cTwoLineEmbedding source wf site full kind shape)
          wf.linePathWellFormed (fwf).linePathWellFormed (Free).atomCount (fun _ => 0)).comp
          (measurable_freeHistoryOfRaw source wf site schedule presentations)))))

instance cTwoContactKernel_sFinite
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ) (d : ℕ)
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    IsSFiniteKernel (cTwoContactKernel source wf site full kind shape d schedule last presentations epsilon) := by
  letI : IsSFiniteKernel (definition73PhaseTimeRegularContactKernel d .C) :=
    isSFiniteKernel_definition73PhaseTimeRegularContactKernel d .C
  unfold cTwoContactKernel
  infer_instance

private theorem c_two_original_source_eq_free_contact
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ)
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (Q : Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞) (hQ : Measurable Q) :
    (∫⁻ original, Q original ∂actualSource source wf d epsilon) =
      ∫⁻ state, ∫⁻ output, Q (cTwoRawRestore source wf site full kind shape schedule last presentations
        (state, output))
        ∂cTwoContactKernel source wf site full kind shape d schedule last presentations epsilon state
        ∂actualSource (generalCutOutputData source wf S true) fwf d epsilon := by
  let decode := cTwoRawRestore source wf site full kind shape (d := d) schedule last presentations
  let originalLive := schedule.definition73GrowingLivePhaseReader (d := d) wf.linePathWellFormed presentations
    (Free).atomCount (free_count_le source wf site schedule last)
  letI : IsSFiniteKernel (definition73PhaseTimeRegularContactKernel d .C) :=
    isSFiniteKernel_definition73PhaseTimeRegularContactKernel d .C
  let localContact : Kernel (Definition73GrowingHistoryPrefix d (M) (Free).atomCount)
      (Definition73LocalPhaseTimeOutput d) :=
    (definition73PhaseTimeRegularContactKernel d .C).comap
      (fun history => (epsilon, siteInput source site presentations (originalLive history)))
      (measurable_const.prodMk ((measurable_siteInput source site presentations).comp
        (schedule.measurable_definition73GrowingLivePhaseReader wf.linePathWellFormed presentations
          (Free).atomCount (free_count_le source wf site schedule last))))
  letI : IsSFiniteKernel localContact := by dsimp only [localContact]; infer_instance
  let H := fun history : Definition73GrowingHistoryPrefix d (M) (Free).atomCount =>
    ∫⁻ output, Q (terminalDecode source wf site schedule last presentations
      (definition73GrowingHistoryAppend (Free).atomCount (history, output))) ∂localContact history
  have hH : Measurable H :=
    (hQ.comp ((measurable_terminalDecode source wf site schedule last presentations).comp
      (measurable_definition73GrowingHistoryAppend (d := d) («M» := M) (Free).atomCount))).lintegral_kernel_prod_right' (κ := localContact)
  have originalLaw := lintegral_regularJoint_eq_prefix_lastC source wf site kind schedule last
    presentations epsilon hQ
  rw [schedule.definition73ScheduledRegularJointMeasure_eq_of_choices
    (canonicalSchedule wf) wf.linePathWellFormed presentations (canonicalFamily wf) epsilon] at originalLaw
  have prefixLaw := c_two_prefix_lintegral_lift source wf site full kind shape schedule last
    presentations hd he H hH
  have freeLaw : actualSource (generalCutOutputData source wf S true) fwf d epsilon =
      (actualPrefixMeasure (freeSchedule source wf site schedule) (fwf).linePathWellFormed
        (freePresentations source wf site presentations) epsilon (Free).atomCount le_rfl).map
        (terminalStateMeasurableEquiv (freeSchedule source wf site schedule)
          (fwf).linePathWellFormed (freePresentations source wf site presentations)) := by
    unfold actualSource
    rw [← (freeSchedule source wf site schedule).definition73ScheduledRegularJointMeasure_eq_of_choices
      (canonicalSchedule fwf) (fwf).linePathWellFormed
      (freePresentations source wf site presentations) (canonicalFamily fwf) epsilon]
    exact regularJointMeasure_eq_terminalPrefix_map _ _ _ epsilon
  have hIntegrand : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d (Free) =>
      ∫⁻ output, Q (decode (state, output))
        ∂cTwoContactKernel source wf site full kind shape d schedule last presentations epsilon state) :=
    (hQ.comp (measurable_cTwoRawRestore source wf site full kind shape schedule last presentations)).lintegral_kernel_prod_right'
  calc
    _ = ∫⁻ history, H history ∂actualPrefixMeasure schedule wf.linePathWellFormed presentations epsilon
        (Free).atomCount (free_count_le source wf site schedule last) := originalLaw
    _ = ∫⁻ history, H (cTwoHistoryLift source wf site full kind shape (Free).atomCount history)
        ∂actualPrefixMeasure (freeSchedule source wf site schedule) (fwf).linePathWellFormed
          (freePresentations source wf site presentations) epsilon (Free).atomCount le_rfl := prefixLaw
    _ = _ := by
      rw [freeLaw, lintegral_map hIntegrand (terminalStateMeasurableEquiv
        (freeSchedule source wf site schedule) (fwf).linePathWellFormed
          (freePresentations source wf site presentations)).measurable]
      apply lintegral_congr
      intro history
      simp only [cTwoContactKernel, Kernel.comap_apply, cTwoRawRestore, decode, H, localContact,
        freeHistoryOfRaw_decode, originalLive]

private theorem c_two_restore_bottom
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (history : Definition73GrowingHistoryPrefix d (Free) (Free).atomCount)
    (output : Definition73LocalPhaseTimeOutput d) (line : (Free).Line) :
    (terminalDecode source wf site schedule last presentations
      (definition73GrowingHistoryAppend (Free).atomCount
        (cTwoHistoryLift source wf site full kind shape (Free).atomCount history, output))).1
        (wf.linePathWellFormed.lineEnds.bottomEndOf (outputOldLine source wf S true line)).val =
      history.1 ((fwf).linePathWellFormed.lineEnds.bottomEndOf line) := by
  let originalBottom := wf.linePathWellFormed.lineEnds.bottomEndOf
    (cTwoLineEmbedding source wf site full kind shape line)
  have read := congrArg
    (fun tuple : Definition73BottomEndPhaseConfiguration d (M) ×
        ((M).Atom → Definition73LocalPhaseTimeOutput d) => tuple.1 originalBottom)
    (terminalDecode_history source wf site schedule last presentations
      (definition73GrowingHistoryAppend (Free).atomCount
        (cTwoHistoryLift source wf site full kind shape (Free).atomCount history, output)))
  have evaluate {N : RawIncidence} (ends : N.LineEndWellFormed)
      (bottom : Definition73BottomEndPhaseConfiguration d N) (owner : N.Line) :
      definition73BottomEndToLinePhaseMeasurableEquiv ends d bottom owner =
        bottom (ends.bottomEndOf owner) := by
    have evaluation := MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : N.Line => PhasePoint d) ends.lineEquivBottomEnd.symm bottom
      (ends.lineEquivBottomEnd owner)
    rw [Equiv.symm_apply_apply] at evaluation
    exact evaluation
  have retained : (cTwoHistoryLift source wf site full kind shape (Free).atomCount history).1
      originalBottom = history.1 ((fwf).linePathWellFormed.lineEnds.bottomEndOf line) := by
    rw [← evaluate wf.linePathWellFormed.lineEnds
      (cTwoHistoryLift source wf site full kind shape (Free).atomCount history).1
        (cTwoLineEmbedding source wf site full kind shape line),
      ← evaluate (fwf).linePathWellFormed.lineEnds history.1 line]
    dsimp only [cTwoHistoryLift, historyExtend, bottomExtend]
    rw [MeasurableEquiv.apply_symm_apply, lineExtend_retained]
  exact read.trans retained

private theorem c_two_restore_output
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (history : Definition73GrowingHistoryPrefix d (Free) (Free).atomCount)
    (output : Definition73LocalPhaseTimeOutput d) (atom : (Free).Atom) :
    (presentations (generalCutOutputAtomEquiv source wf S true atom).val).kernelOutputCoordinates
      (terminalDecode source wf site schedule last presentations
        (definition73GrowingHistoryAppend (Free).atomCount
          (cTwoHistoryLift source wf site full kind shape (Free).atomCount history, output))) =
      history.2 ((freeSchedule source wf site schedule).indexOf atom) := by
  let originalAtom := (generalCutOutputAtomEquiv source wf S true atom).val
  let position := (freeSchedule source wf site schedule).indexOf atom
  have sameIndex : (schedule.indexOf originalAtom).val = position.val := by
    have same := freeSchedule_originalIndex source wf site schedule last position
    simpa only [position, RawIncidence.Definition73AtomLinearization.atomAt_indexOf] using same
  have read := congrArg
    (fun tuple : Definition73BottomEndPhaseConfiguration d (M) ×
        ((M).Atom → Definition73LocalPhaseTimeOutput d) => tuple.2 originalAtom)
    (terminalDecode_history source wf site schedule last presentations
      (definition73GrowingHistoryAppend (Free).atomCount
        (cTwoHistoryLift source wf site full kind shape (Free).atomCount history, output)))
  let originalIndex : Fin ((Free).atomCount + 1) :=
    ⟨(schedule.indexOf originalAtom).val, Nat.lt_of_lt_of_le (schedule.indexOf originalAtom).isLt
      (Nat.le_of_eq (free_count_succ source wf site schedule last).symm)⟩
  have indexEq : originalIndex = position.castSucc := Fin.ext sameIndex
  change (presentations originalAtom).kernelOutputCoordinates _ =
    Fin.snoc (α := fun _ => Definition73LocalPhaseTimeOutput d)
      history.2 output originalIndex at read
  rw [indexEq, Fin.snoc_castSucc] at read
  exact read

private theorem c_two_free_restore_of_diagonal
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d (Free))
    (output : Definition73LocalPhaseTimeOutput d)
    (diagonal : OriginalAffectedBondDiagonal wf.linePathWellFormed S d
      (cTwoRawRestore source wf site full kind shape schedule last presentations (state, output)).1) :
    actualFreeReader source wf site
      (cTwoRawRestore source wf site full kind shape schedule last presentations (state, output)) = state := by
  let history := freeHistoryOfRaw source wf site schedule presentations state
  let decoded := cTwoRawRestore source wf site full kind shape schedule last presentations (state, output)
  let chart := definition73AtomOutputHistoryMeasurableEquiv (fwf).linePathWellFormed
    (freePresentations source wf site presentations) (d := d)
  have targetHistory : chart state =
      (history.1, fun atom => history.2 ((freeSchedule source wf site schedule).indexOf atom)) := by
    rw [← decode_freeHistoryOfRaw source wf site schedule presentations state]
    exact chart.apply_symm_apply
      ((freeSchedule source wf site schedule).definition73GrowingHistoryTerminalMeasurableEquiv.symm history)
  apply chart.injective
  rw [targetHistory]
  apply Prod.ext
  · funext bottom
    let line := (Free).lineOfEdge bottom.val
    have originalRead := free_output_bottom source wf site schedule last decoded line
    have retainedRead := c_two_restore_bottom source wf site full kind shape schedule last
      presentations history output line
    have read : (actualFreeReader source wf site decoded).1
        ((fwf).linePathWellFormed.lineEnds.bottomEndOf line).val =
        history.1 ((fwf).linePathWellFormed.lineEnds.bottomEndOf line) := originalRead.trans retainedRead
    change (actualFreeReader source wf site decoded).1 bottom.val = history.1 bottom
    simpa only [line, RawIncidence.LineEndWellFormed.bottomEndOf_lineOfEdge] using read
  · funext atom
    exact (actualFreeReader_outputCoordinates source wf site presentations decoded diagonal atom).trans
      (c_two_restore_output source wf site full kind shape schedule last presentations history output atom)


/-- A CURRENT actual fixed C-Two cut has no omitted line: the actual
old-line map is a bijection, and its actual original bond side produces
an extremal legal schedule before any analytic parameter or test. -/
theorem q1217_actual_normal_c_two_current_line_geometry
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ) :
    ∃ (e : (Free).Line ≃ (M).Line),
      (∀ line : (Free).Line, e line = outputOldLine source wf S true line) ∧
      ∃ (side : Side) (schedule : (M).Definition73AtomLinearization),
        (∀ port : (M).Port, (M).portAtom port = site →
          ((M).edgeForm ((M).portEdge port) = .bond ↔ (M).portSide port = side)) ∧
        (side = .bottom → (schedule.indexOf site).val + 1 = (M).atomCount) ∧
        (side = .top → (schedule.indexOf site).val = 0) := by
  refine ⟨cTwoLineEquiv source wf site full kind shape, fun _ => rfl, ?_⟩
  exact c_two_extreme_schedule source wf site full kind shape

include wf in
private theorem c_two_last_schedule
    (bottom : ∀ port : (M).Port, (M).portAtom port = site →
      (M).edgeForm ((M).portEdge port) = .bond → (M).portSide port = .bottom) :
    ∃ schedule : (M).Definition73AtomLinearization,
      (schedule.indexOf site).val + 1 = (M).atomCount := by
  have noParent (parent : (M).Atom) : ¬ (M).Parent parent site := by
    rintro ⟨edge, form, _, incidence⟩
    obtain ⟨port, atSite, top, edgeRead⟩ :=
      ((M).edgeAtAtomOnSide_iff site .top edge).mp incidence
    have bond : (M).edgeForm ((M).portEdge port) = .bond := edgeRead.symm ▸ form
    have impossible := (bottom port atSite bond).symm.trans top
    cases impossible
  exact exists_last_schedule (canonicalSchedule wf) site noParent

private theorem c_two_last_fixed_iff_bottom
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ)
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount) :
    ∀ edge : (Fixed).Edge, edge ∈ (Fixed).fixedEndEdges ↔ (Fixed).IsBottomEnd edge := by
  obtain ⟨side, bonds⟩ := c_two_original_bond_side source wf site full kind shape
  obtain ⟨atom, allAtoms, two⟩ := shape
  have balance := (Fixed).pieceDegree_add_card_fixedPiecePortsAt
    (bwf).atomsHaveTwoTopPorts (bwf).atomsHaveTwoBottomPorts Finset.univ Finset.univ atom
  have fixedCard : ((Fixed).fixedPiecePortsAt Finset.univ Finset.univ atom).card = 2 := by
    have degree := two.1
    omega
  obtain ⟨fixedPort, member⟩ := Finset.card_pos.mp (by rw [fixedCard]; omega)
  have fixedForm : (Fixed).edgeForm ((Fixed).portEdge fixedPort) = .nonemptyEnd .fixed := by
    have read := ((Fixed).mem_fixedPiecePortsAt _ _ _ _).mp member
    rw [(Fixed).piecePortForm_of_inside ((Fixed).segmentIntact_univ _) ((Fixed).segmentIntact_univ _)] at read
    exact read.2
  have read := c_two_output_port_read source wf site full kind fixedPort
  have originalBond := read.2.2.mp fixedForm
  have originalBottom := site_bond_bottom source wf site schedule last _ read.1 originalBond
  have sideBottom : side = .bottom := ((bonds _ read.1).mp originalBond).symm.trans originalBottom
  subst side
  have portFixed (port : (Fixed).Port) :
      (Fixed).edgeForm ((Fixed).portEdge port) = .nonemptyEnd .fixed ↔
        (Fixed).portSide port = .bottom := by
    have decoded := c_two_output_port_read source wf site full kind port
    exact decoded.2.2.trans ((bonds _ decoded.1).trans (by rw [decoded.2.1]))
  intro edge
  constructor
  · intro fixed
    have form := ((Fixed).mem_fixedEndEdges edge).mp fixed
    have arity := (bwf).linePathWellFormed.nonemptyEndArity edge .fixed form
    obtain ⟨port, member⟩ := Finset.card_pos.mp (by rw [arity]; omega)
    have edgeRead := ((Fixed).mem_portsOfEdge edge port).mp member
    have atBottom : (Fixed).portSide port = .bottom :=
      (portFixed port).mp (edgeRead.symm ▸ form)
    exact ((Fixed).isBottomEnd_iff edge).mpr
      ⟨((Fixed).mem_endEdges edge).mpr (Or.inr (Or.inl form)),
        Or.inr ⟨port, member, atBottom⟩⟩
  · intro bottom
    rcases ((Fixed).isBottomEnd_iff edge).mp bottom with ⟨_, empty | ⟨port, member, side⟩⟩
    · exact False.elim (ReviewerP814MixedTwoNativeInsertion.fixed_output_no_empty source wf S edge empty)
    · have form := (portFixed port).mpr side
      exact ((Fixed).mem_fixedEndEdges edge).mpr (((Fixed).mem_portsOfEdge edge port).mp member ▸ form)

private def cTwoRecoveredKernel
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ) (d : ℕ)
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    Kernel (Definition73AllEdgeRealAssociatedVariables d (Free))
      (Definition73AllEdgeRealAssociatedVariables d (M)) :=
  ((Kernel.id : Kernel (Definition73AllEdgeRealAssociatedVariables d (Free))
      (Definition73AllEdgeRealAssociatedVariables d (Free))).prod
    (cTwoContactKernel source wf site full kind shape d schedule last presentations epsilon)).map
      (cTwoRawRestore source wf site full kind shape schedule last presentations)

instance cTwoRecoveredKernel_sFinite
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ) (d : ℕ)
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    IsSFiniteKernel (cTwoRecoveredKernel source wf site full kind shape d schedule last presentations epsilon) := by
  unfold cTwoRecoveredKernel
  infer_instance

private theorem c_two_recovered_lintegral
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ) (d : ℕ)
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d (Free))
    (Q : Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞) (hQ : Measurable Q) :
    (∫⁻ output, Q output
      ∂cTwoRecoveredKernel source wf site full kind shape d schedule last presentations epsilon state) =
      ∫⁻ output, Q (cTwoRawRestore source wf site full kind shape schedule last presentations (state, output))
        ∂cTwoContactKernel source wf site full kind shape d schedule last presentations epsilon state := by
  unfold cTwoRecoveredKernel
  rw [Kernel.lintegral_map _ (measurable_cTwoRawRestore source wf site full kind shape
    schedule last presentations) state hQ]
  exact Kernel.lintegral_id_prod
    (hQ.comp (measurable_cTwoRawRestore source wf site full kind shape schedule last presentations)) _ state

set_option maxHeartbeats 1600000 in
private theorem c_two_source_joint
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ)
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (Q : Definition73AllEdgeRealAssociatedVariables d (Free) ×
      Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞) (hQ : Measurable Q) :
    (∫⁻ original, Q (freeReader source wf S d original, original) ∂actualSource source wf d epsilon) =
      ∫⁻ state, ∫⁻ original, Q (state, original)
        ∂cTwoRecoveredKernel source wf site full kind shape d schedule last presentations epsilon state
        ∂actualSource (generalCutOutputData source wf S true) fwf d epsilon := by
  let mu := actualSource (generalCutOutputData source wf S true) fwf d epsilon
  let contact := cTwoContactKernel source wf site full kind shape d schedule last presentations epsilon
  let restore := cTwoRawRestore source wf site full kind shape (d := d) schedule last presentations
  have hRestore : Measurable restore := measurable_cTwoRawRestore source wf site full kind shape
    schedule last presentations
  have mapLaw : (mu ⊗ₘ contact).map restore = actualSource source wf d epsilon := by
    apply Measure.ext_of_lintegral
    intro F hF
    rw [lintegral_map hF hRestore]
    have hTest : Measurable (fun pair => F (restore pair)) := hF.comp hRestore
    rw [Measure.lintegral_compProd hTest]
    exact (c_two_original_source_eq_free_contact source wf site full kind shape schedule last
      presentations hd he F hF).symm
  have diagonal := ae_scheduledRegularJointMeasure_originalAffectedBondDiagonal
    wf.linePathWellFormed S d (canonicalSchedule wf) (canonicalFamily wf) epsilon
  change ∀ᵐ state ∂actualSource source wf d epsilon,
    OriginalAffectedBondDiagonal wf.linePathWellFormed S d state.1 at diagonal
  rw [← mapLaw] at diagonal
  have pulled := ae_of_ae_map hRestore.aemeasurable diagonal
  have reader : ∀ᵐ pair ∂mu ⊗ₘ contact,
      freeReader source wf S d (restore pair) = pair.1 := by
    filter_upwards [pulled] with pair diagonal
    exact c_two_free_restore_of_diagonal source wf site full kind shape schedule last
      presentations pair.1 pair.2 diagonal
  have hObserved : Measurable (fun original : Definition73AllEdgeRealAssociatedVariables d (M) =>
      Q (freeReader source wf S d original, original)) :=
    hQ.comp ((measurable_freeReader source wf S d).prodMk measurable_id)
  calc
    _ = ∫⁻ pair, Q (freeReader source wf S d (restore pair), restore pair) ∂mu ⊗ₘ contact := by
      rw [← mapLaw, lintegral_map hObserved hRestore]
    _ = ∫⁻ pair, Q (pair.1, restore pair) ∂mu ⊗ₘ contact := by
      apply lintegral_congr_ae
      filter_upwards [reader] with pair read
      rw [read]
    _ = ∫⁻ state, ∫⁻ output, Q (state, restore (state, output)) ∂contact state ∂mu :=
      Measure.lintegral_compProd (hQ.comp (measurable_fst.prodMk hRestore))
    _ = _ := by
      apply lintegral_congr
      intro state
      exact (c_two_recovered_lintegral source wf site full kind shape d schedule last
        presentations epsilon state (fun original => Q (state, original))
        (hQ.comp (measurable_const.prodMk measurable_id))).symm


private theorem c_two_recovered_reader_support
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ)
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᵐ state ∂actualSource (generalCutOutputData source wf S true) fwf d epsilon,
      ∀ᵐ original ∂cTwoRecoveredKernel source wf site full kind shape d schedule last presentations epsilon state,
        freeReader source wf S d original = state := by
  let mu := actualSource (generalCutOutputData source wf S true) fwf d epsilon
  let K := cTwoRecoveredKernel source wf site full kind shape d schedule last presentations epsilon
  let graph := fun original : Definition73AllEdgeRealAssociatedVariables d (M) =>
    (freeReader source wf S d original, original)
  have hGraph : Measurable graph := (measurable_freeReader source wf S d).prodMk measurable_id
  have graphLaw : (actualSource source wf d epsilon).map graph = mu ⊗ₘ K := by
    apply Measure.ext_of_lintegral
    intro Q hQ
    rw [lintegral_map hQ hGraph, Measure.lintegral_compProd hQ]
    exact c_two_source_joint source wf site full kind shape schedule last presentations hd he Q hQ
  have reader : ∀ᵐ pair ∂mu ⊗ₘ K, freeReader source wf S d pair.2 = pair.1 := by
    rw [← graphLaw]
    exact (ae_map_iff hGraph.aemeasurable
      (measurableSet_eq_fun ((measurable_freeReader source wf S d).comp measurable_snd)
        measurable_fst)).mpr (Filter.Eventually.of_forall fun _ => rfl)
  exact Measure.ae_ae_of_ae_compProd reader

private theorem c_two_recovered_unit
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ) (d : ℕ)
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d (Free)) :
    (∫⁻ _original, (1 : ℝ≥0∞)
      ∂cTwoRecoveredKernel source wf site full kind shape d schedule last presentations epsilon state) ≤ 1 := by
  rw [c_two_recovered_lintegral source wf site full kind shape d schedule last presentations
    epsilon state (fun _ => 1) measurable_const]
  simp only [lintegral_const, one_mul, cTwoContactKernel, Kernel.comap_apply]
  exact definition73PhaseTimeRegularContactKernel_apply_univ_le_one _ _ _

private theorem c_two_measurable_clock_cap_unit (data : MoleculeData) (d : ℕ)
    (tau : PositiveLayerWidth) (L : ℝ) : Measurable (q1217ActualClockCapUnit data d tau L) := by
  apply measurable_const.indicator
  apply MeasurableSet.inter
  · exact (measurableSet_definition73RealAssociatedTimeDomain data.layers tau).preimage measurable_snd
  · change MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d data.incidence |
      ∀ edge, ‖(state.1 edge).2‖ ≤ L}
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun edge => measurableSet_le
      (((measurable_pi_apply edge).comp measurable_fst).snd.norm) measurable_const

private theorem c_two_clock_cap_reader_absorption
    (full : source.IsFull) {d : ℕ} (tau : PositiveLayerWidth) (L : ℝ)
    (original : Definition73AllEdgeRealAssociatedVariables d (M)) :
    q1217ActualClockCapUnit source d tau L original =
      q1217ActualClockCapUnit (generalCutOutputData source wf S true) d tau L
        (freeReader source wf S d original) * q1217ActualClockCapUnit source d tau L original := by
  let pair := GeneralCutOutputKernelComposition.generalCutJointOutputState source wf S
    (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic S original)
  have recovered : recoverOriginalCutPair source wf S d pair = original :=
    recoverOriginalCutPair_read source wf S d original
  have inherited := recovered_clock_cap_indicator_eq_free_mul source wf S full tau L pair.1 pair.2
  rw [recovered] at inherited
  exact inherited

/-- Genuine CURRENT C-Two bottom source, constructed from the actual
original last transition and the proved free-prefix reconstruction. The
complete joint test retains the literal free reader and every original
coordinate. Its produced AE reader equality also gives the actual copied
fixed tuple via anchored_fixed_tuple_eq_actual_reader_of_free_readback.
The every-input mass estimate belongs to that same kernel. -/
theorem q1217_actual_normal_c_two_bottom_current_joint_source
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ)
    (bottom : ∀ port : (M).Port, (M).portAtom port = site →
      (M).edgeForm ((M).portEdge port) = .bond → (M).portSide port = .bottom)
    {d : ℕ} (dimension : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon) :
    ∃ K : Kernel (Definition73AllEdgeRealAssociatedVariables d (Free))
        (Definition73AllEdgeRealAssociatedVariables d (M)),
      IsSFiniteKernel K ∧
      (∀ state : Definition73AllEdgeRealAssociatedVariables d (Free),
        (∫⁻ _original, (1 : ℝ≥0∞) ∂K state) ≤ 1) ∧
      (∀ᵐ state ∂actualSource (generalCutOutputData source wf S true) fwf d epsilon,
        ∀ᵐ original ∂K state, freeReader source wf S d original = state) ∧
      ∀ Q : Definition73AllEdgeRealAssociatedVariables d (Free) ×
          Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞,
        Measurable Q →
        (∫⁻ original, Q (freeReader source wf S d original, original)
          ∂actualSource source wf d epsilon) =
          ∫⁻ state, ∫⁻ original, Q (state, original) ∂K state
            ∂actualSource (generalCutOutputData source wf S true) fwf d epsilon := by
  obtain ⟨schedule, last⟩ := c_two_last_schedule source wf site bottom
  refine ⟨cTwoRecoveredKernel source wf site full kind shape d schedule last (canonicalFamily wf) epsilon,
    inferInstance, ?_, ?_, ?_⟩
  · exact c_two_recovered_unit source wf site full kind shape d schedule last (canonicalFamily wf) epsilon
  · exact c_two_recovered_reader_support source wf site full kind shape schedule last
      (canonicalFamily wf) dimension positive
  · intro Q hQ
    exact c_two_source_joint source wf site full kind shape schedule last (canonicalFamily wf)
      dimension positive Q hQ

/-- A true CURRENT C-Two bottom step pays coefficient one with arbitrary
measurable retained head weight, the original strict clocks and all-edge
velocity cap. Its actual fixed factor is one; original/free factors are
partitioned exactly. No own-volume source replaces the ancestor joint. -/
theorem q1217_actual_normal_c_two_bottom_current_retained_head_budget
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ)
    (bottom : ∀ port : (M).Port, (M).portAtom port = site →
      (M).edgeForm ((M).portEdge port) = .bond → (M).portSide port = .bottom)
    {d : ℕ} (dimension : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (L : ℝ)
    (W : Definition73AllEdgeRealAssociatedVariables d (Free) → ℝ≥0∞)
    (measurableW : Measurable W) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d (M) epsilon) *
      (∫⁻ original, W (freeReader source wf S d original) *
        q1217ActualClockCapUnit source d tau L original ∂actualSource source wf d epsilon) ≤
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Free) epsilon) *
        (∫⁻ state, W state * q1217ActualClockCapUnit
          (generalCutOutputData source wf S true) d tau L state
          ∂actualSource (generalCutOutputData source wf S true) fwf d epsilon) := by
  obtain ⟨schedule, last⟩ := c_two_last_schedule source wf site bottom
  let K := cTwoRecoveredKernel source wf site full kind shape d schedule last (canonicalFamily wf) epsilon
  let U := q1217ActualClockCapUnit source d tau L
  let V := fun state : Definition73AllEdgeRealAssociatedVariables d (Free) =>
    W state * q1217ActualClockCapUnit (generalCutOutputData source wf S true) d tau L state
  let mass := fun state : Definition73AllEdgeRealAssociatedVariables d (Free) => ∫⁻ output, U output ∂K state
  have hU : Measurable U := c_two_measurable_clock_cap_unit source d tau L
  have hV : Measurable V := measurableW.mul
    (c_two_measurable_clock_cap_unit (generalCutOutputData source wf S true) d tau L)
  have hMass : Measurable mass := hU.lintegral_kernel
  have law := c_two_source_joint source wf site full kind shape schedule last (canonicalFamily wf)
    dimension positive (fun pair => V pair.1 * U pair.2)
    ((hV.comp measurable_fst).mul (hU.comp measurable_snd))
  have sourceLaw :
      (∫⁻ original, W (freeReader source wf S d original) * U original
        ∂actualSource source wf d epsilon) =
      ∫⁻ state, V state * mass state
        ∂actualSource (generalCutOutputData source wf S true) fwf d epsilon := by
    calc
      _ = ∫⁻ original, V (freeReader source wf S d original) * U original
          ∂actualSource source wf d epsilon := by
        apply lintegral_congr
        intro original
        dsimp only [V, U]
        rw [mul_assoc, ← c_two_clock_cap_reader_absorption source wf site full tau L original]
      _ = ∫⁻ state, ∫⁻ output, V state * U output ∂K state
          ∂actualSource (generalCutOutputData source wf S true) fwf d epsilon := law
      _ = _ := by
        apply lintegral_congr
        intro state
        exact lintegral_const_mul (V state) hU
  have unit (state : Definition73AllEdgeRealAssociatedVariables d (Free)) : mass state ≤ 1 := by
    calc
      _ ≤ ∫⁻ _output, (1 : ℝ≥0∞) ∂K state := by
        apply lintegral_mono
        intro output
        change q1217ActualClockCapUnit source d tau L output ≤ 1
        unfold q1217ActualClockCapUnit
        by_cases member : output ∈ {state : Definition73AllEdgeRealAssociatedVariables d (M) |
            state.2 ∈ definition73RealAssociatedTimeDomain source.layers tau ∧
              ∀ edge : (M).Edge, ‖(state.1 edge).2‖ ≤ L}
        · simpa only [Set.indicator_of_mem member] using (le_refl (1 : ℝ≥0∞))
        · simpa only [Set.indicator_of_notMem member] using (show (0 : ℝ≥0∞) ≤ 1 from zero_le)
      _ ≤ 1 := c_two_recovered_unit source wf site full kind shape d schedule last (canonicalFamily wf)
        epsilon state
  have unnormalized :
      (∫⁻ original, W (freeReader source wf S d original) * U original
        ∂actualSource source wf d epsilon) ≤
      ∫⁻ state, V state ∂actualSource (generalCutOutputData source wf S true) fwf d epsilon := by
    rw [sourceLaw]
    apply lintegral_mono
    intro state
    simpa only [mul_one] using mul_le_mul_right (unit state) (V state)
  have fixedFactor : definition73AssociatedEpsilonFactor d (Fixed) epsilon = 1 :=
    ActualTwoFixedBottomSource.associatedEpsilonFactor_eq_one (bwf).linePathWellFormed
      (canonicalFamily bwf) (c_two_last_fixed_iff_bottom source wf site full kind shape schedule last) epsilon
  have factors : definition73AssociatedEpsilonFactor d (M) epsilon =
      definition73AssociatedEpsilonFactor d (Free) epsilon := by
    have partition := generalCutOutput_associatedEpsilonFactor_mul source wf S d positive.ne'
    rw [fixedFactor, mul_one] at partition
    exact partition.symm
  rw [factors]
  exact mul_le_mul_right unnormalized
    (ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Free) epsilon))

end

end Boltzmann.HardSphere
