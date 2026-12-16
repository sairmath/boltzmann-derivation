module

public import Boltzmann.Molecule.ActualNormalCLineSplit
public import Boltzmann.Molecule.CanonicalSelectedCutPortFiber

/-!
# The actual retained-line embedding for a normal-C complement

The unique original bond port at the omitted C chooses one endpoint side.
On that side every free-output end is inherited: an affected end would
have an opposite original bond port, also selected, and the actual
selected-neighbor law would make that cut edge a bond. Original endpoint
uniqueness then rules out two free fragments with the same original owner.
Together with the proved exact image this gives the literal line-sum map.
Original empty lines are retained throughout. No source or kernel identity
is asserted and no injectivity, cardinality, or endpoint oracle is supplied.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNormalCLineInjective

open Classical
open RawIncidence.OvSegment AffectedSegmentPorts GeneralCutRaw GeneralCutArity
open GeneralCutLinePath GeneralCutInheritedEnds
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers
open OriginalSelectedAdjacentPorts CanonicalSelectedCutPortFiber TerminalFixedLine

noncomputable section

private theorem selected_original_edge_same_cut
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (selection : Finset M.Atom) (first last : M.Port)
    (firstSide : M.portSide first = .bottom) (lastSide : M.portSide last = .top)
    (firstSelected : M.portAtom first ∈ selection) (lastSelected : M.portAtom last ∈ selection)
    (same : M.portEdge first = M.portEdge last) :
    (generalCutIncidence path acyclic selection).portEdge first =
      (generalCutIncidence path acyclic selection).portEdge last := by
  let segment := M.maximalOvSegmentOf (M.portEdge first)
  have firstMember : M.portEdge first ∈ segment.val := M.mem_maximalOvSegmentOf _
  have lastMember : M.portEdge last ∈ segment.val := by
    rw [← same]
    exact firstMember
  have adjacent := (original_opposite_ports_same_edge_iff_adjacent path acyclic
    segment first last firstMember lastMember firstSide lastSide).mp same
  apply (selected_port_fiber_iff path acyclic selection segment first last
    firstMember lastMember firstSide lastSide firstSelected lastSelected).mpr
  exact ⟨by omega, fun middle below above => by omega⟩

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "M" => source.incidence
local notation "S" => (Finset.univ.erase site)
local notation "Whole" => MoleculeData.incidence (generalCutData source wf S)
local notation "Free" => MoleculeData.incidence (generalCutOutputData source wf S true)

private theorem exists_original_bond_side
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (generalCutOutputData source wf S false).incidence.PieceIsThree
      Finset.univ Finset.univ) :
    ∃ side : Side, ∀ port : (M).Port, (M).portAtom port = site →
      (M).edgeForm ((M).portEdge port) = .bond → (M).portSide port = side := by
  obtain ⟨_, fixedPort, _, _, _, _, _, _, _, unique, _, _, _, read⟩ :=
    ActualNormalCCarriers.exists_fixed_family_and_carriers source wf full site kind shape
  refine ⟨(generalCutOutputData source wf S false).incidence.portSide fixedPort, ?_⟩
  intro port atSite bond
  let retained : {port : (M).Port // decide ((M).portAtom port ∈ S) = false} :=
    ⟨port, by
      apply decide_eq_false
      rw [atSite]
      exact Finset.notMem_erase site Finset.univ⟩
  let decode := generalCutOutputPortEquiv source wf S false
  let actual := decode.symm retained
  have original : (decode actual).val = port :=
    congrArg Subtype.val (decode.apply_symm_apply retained)
  have sideRead := (read actual).2.1
  have fixedIff := (read actual).2.2.2
  rw [original] at sideRead fixedIff
  exact sideRead.symm.trans
    (congrArg (generalCutOutputData source wf S false).incidence.portSide
      ((unique actual).mp (fixedIff.mpr bond)))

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

/-- The actual complement's old-line projection is injective. Its proof
uses the unique original bond side and genuine inherited endpoints, not
an assumed line count or a disconnected old-owner fiber. -/
theorem outputOldLine_injective
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (generalCutOutputData source wf S false).incidence.PieceIsThree
      Finset.univ Finset.univ) :
    Function.Injective (outputOldLine source wf S true) := by
  obtain ⟨side, bondSide⟩ := exists_original_bond_side source wf site full kind shape
  intro first last same
  obtain ⟨firstEnd, firstSide, firstRead, firstOwner⟩ :=
    free_line_inherited_end source wf site side bondSide first
  obtain ⟨lastEnd, lastSide, lastRead, lastOwner⟩ :=
    free_line_inherited_end source wf site side bondSide last
  have ends : firstEnd = lastEnd := Subtype.ext
    (original_end_unique source wf side firstEnd.val lastEnd.val firstSide lastSide
      (firstOwner.trans (same.trans lastOwner.symm)))
  apply (generalCutOutputRealization source wf S true).lineEquiv.symm.injective
  apply Subtype.ext
  exact firstRead.symm.trans ((congrArg
    (fun original => (Whole).lineOfEdge
      (generalCutRetainedEnd wf.linePathWellFormed wf.parentAcyclic S original)) ends).trans lastRead)

/-- The free carrier plus the actual C-only strand is the complete original
line carrier. The free summand is literally `outputOldLine`; the extra line
has the actual two original free endpoints from the same chosen presentation. -/
theorem exists_lineSumEquiv
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (generalCutOutputData source wf S false).incidence.PieceIsThree
      Finset.univ Finset.univ) :
    ∃ (p : (M).Definition73AtomBranchPresentation site)
      (equiv : (Free).Line ⊕ Unit ≃ (M).Line),
      (∀ line : (Free).Line, equiv (Sum.inl line) = outputOldLine source wf S true line) ∧
      equiv (Sum.inr ()) = (M).lineOfEdge ((M).portEdge p.bottomSecond) ∧
      (M).edgeForm ((M).portEdge p.bottomSecond) = .nonemptyEnd .free ∧
      (M).edgeForm ((M).portEdge p.topSecond) = .nonemptyEnd .free ∧
      (M).edgesOfLine ((M).lineOfEdge ((M).portEdge p.bottomSecond)) =
        {(M).portEdge p.bottomSecond, (M).portEdge p.topSecond} := by
  obtain ⟨p, _firstBond, bottomFree, topFree, fiber, image⟩ :=
    ActualNormalCLineSplit.exists_exact_missing_line_image source wf full site kind shape
  let missing := (M).lineOfEdge ((M).portEdge p.bottomSecond)
  let map : (Free).Line ⊕ Unit → (M).Line :=
    Sum.elim (outputOldLine source wf S true) (fun _ => missing)
  have notMissing (line : (Free).Line) : outputOldLine source wf S true line ≠ missing :=
    (image _).mp ⟨line, rfl⟩
  have injective : Function.Injective map := by
    intro first last same
    cases first with
    | inl first =>
        cases last with
        | inl last =>
            exact congrArg Sum.inl (outputOldLine_injective source wf site full kind shape same)
        | inr last => exact False.elim (notMissing first same)
    | inr first =>
        cases last with
        | inl last => exact False.elim (notMissing last same.symm)
        | inr last => exact congrArg Sum.inr (Subsingleton.elim first last)
  have surjective : Function.Surjective map := by
    intro line
    by_cases equal : line = missing
    · exact ⟨Sum.inr (), equal.symm⟩
    · obtain ⟨original, same⟩ := (image line).mpr equal
      exact ⟨Sum.inl original, same⟩
  exact ⟨p, Equiv.ofBijective map ⟨injective, surjective⟩,
    fun _ => rfl, rfl, bottomFree, topFree, fiber⟩

end

end Boltzmann.Molecule.ActualNormalCLineInjective
