module

public import Boltzmann.Molecule.Definition814TerminalFixedLineEmbedding
public import Boltzmann.Molecule.Definition814TerminalFreeLineEmbedding
public import Boltzmann.Molecule.Definition814TerminalCutTopCoordinates

/-!
# Actual terminal free anchors and their same-class fixed copies

The actual free anchor has a selected incident port. Every affected free
port of a terminal singleton cut is bottom. Thus this anchor is a bottom
end: a bond would have a top port by the constructed cut's well-formedness.
This argument needs terminality but not the all-C assumption.

For a new actual fixed top, its exact fixed-copy decoder and the exact
free-anchor decoder have the SAME original affected-class label. The
original old-line owners therefore agree. The all-C premise is used only
to provide the existing actual fixed-line embedding. No anchor direction,
owner equality, contact, fullness or measure premise is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TerminalActualAnchorGeometry

open Classical
open RawIncidence.OvSegment
open AffectedSegmentPorts GeneralCutRaw GeneralCutAnchors GeneralCutFixedData
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutAnchorFree
open TerminalFreeTopInheritance TerminalFixedLine
open TerminalFreeLineEmbedding TerminalFixedLineEmbedding
open RetainedFixedTopDisintegration TerminalCutTopCoordinates

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization)
  (last : Fin data.incidence.atomCount)
  (hlast : last.val + 1 = data.incidence.atomCount)

local notation "hp" => wellFormed.linePathWellFormed
local notation "ha" => wellFormed.parentAcyclic
local notation "chosen" => ({schedule.atomAt last} : Finset data.incidence.Atom)
local notation "Whole" => MoleculeData.incidence (generalCutData data wellFormed chosen)
local notation "Free" => MoleculeData.incidence (generalCutOutputData data wellFormed chosen true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData data wellFormed chosen false)

private theorem anchorFree_decoded
    (edgeClass : AffectedOriginalClass hp chosen) :
    ((generalCutOutputRealization data wellFormed chosen true).edgeEquiv.symm
      (generalCutAnchorFreeStar data wellFormed chosen edgeClass).val).val =
        (generalCutAnchorWholeStar data wellFormed chosen edgeClass).val := by
  have named := congrArg (fun edge : Definition73StarEdge Whole => edge.val)
    (generalCutAnchorFreeStar_whole data wellFormed chosen edgeClass)
  rw [generalCutOutputStarSumEquiv_inl_val, generalCutOutputEdgeEquiv_val] at named
  exact named

include hlast in
private theorem anchorWhole_isBottomEnd
    (edgeClass : AffectedOriginalClass hp chosen) :
    (Whole).IsBottomEnd (generalCutAnchorWholeStar data wellFormed chosen edgeClass).val := by
  let edge := (generalCutAnchorWholeStar data wellFormed chosen edgeClass).val
  have free : GeneralCutEdgeFree data wellFormed chosen edge :=
    generalCutAnchorWholeStar_free data wellFormed chosen edgeClass
  obtain ⟨port, incident, _⟩ := generalCutAnchor_selected_port data wellFormed chosen edgeClass
  have incidentAnchor : (Whole).portEdge port = edge := incident
  have bottom : (Whole).portSide port = .bottom :=
    affected_free_port_bottom data wellFormed schedule last hlast edgeClass
      (Sum.inl (affectedAnchorOutput hp ha chosen edgeClass)) port incident free
  have notBond : (Whole).edgeForm edge ≠ .bond := by
    intro bond
    have count := (generalCutData_wellFormed data wellFormed chosen).linePathWellFormed.bondOrientation.topPort_card
      edge bond
    have positive : 0 < ((Whole).portsOfEdgeOnSide edge .top).card := by
      rw [count]
      exact Nat.zero_lt_one
    obtain ⟨other, member⟩ := Finset.card_pos.mp positive
    have otherData := ((Whole).mem_portsOfEdgeOnSide edge .top other).mp member
    have otherBottom := affected_free_port_bottom data wellFormed schedule last hlast edgeClass
      (Sum.inl (affectedAnchorOutput hp ha chosen edgeClass)) other otherData.1 free
    have otherTop : data.incidence.portSide other = .top := otherData.2
    rw [otherBottom] at otherTop
    cases otherTop
  apply ((Whole).isBottomEnd_iff edge).mpr
  have endEdge : edge ∈ (Whole).endEdges := by
    rw [(Whole).mem_endEdges]
    cases form : (Whole).edgeForm edge with
    | bond => exact False.elim (notBond form)
    | emptyEnd => exact Or.inr (Or.inr rfl)
    | nonemptyEnd kind =>
      cases kind with
      | fixed => exact Or.inr (Or.inl rfl)
      | free => exact Or.inl rfl
  refine ⟨endEdge, Or.inr ?_⟩
  exact ⟨port, ((Whole).mem_portsOfEdge edge port).mpr incidentAnchor, bottom⟩

include hlast in
/-- The actual standalone free anchor is a BOTTOM end. The argument
also covers original O atoms; all-C is not needed for this orientation. -/
theorem terminalAnchorFree_isBottomEnd
    (edgeClass : AffectedOriginalClass hp chosen) :
    (Free).IsBottomEnd (generalCutAnchorFreeStar data wellFormed chosen edgeClass).val := by
  let restriction := generalCutOutputRealization data wellFormed chosen true
  let wholeBottom : (Whole).BottomEnd :=
    ⟨(generalCutAnchorWholeStar data wellFormed chosen edgeClass).val,
      anchorWhole_isBottomEnd data wellFormed schedule last hlast edgeClass⟩
  let retained : ComponentRestrictionBottomEnd (generalCutData data wellFormed chosen)
      (generalCutOutputComponents data wellFormed chosen true) :=
    ⟨wholeBottom,
      (generalCutOutput_component_mem_iff data wellFormed chosen true _).mpr
        (decide_eq_true (generalCutAnchorWholeStar_free data wellFormed chosen edgeClass))⟩
  have sameEdge : (restriction.bottomEndEquiv retained).val =
      (generalCutAnchorFreeStar data wellFormed chosen edgeClass).val := by
    rw [restriction.bottomEndEquiv_edge]
    apply restriction.edgeEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    apply Subtype.ext
    exact (anchorFree_decoded data wellFormed schedule last edgeClass).symm
  rw [← sameEdge]
  exact (restriction.bottomEndEquiv retained).property

/-- A literal new fixed top and its SAME-class actual free anchor have
the same ORIGINAL line owner. The precise output top, original class and
local copy identities remain visible in the hypothesis and conclusion. -/
theorem terminalNewFixedTop_anchor_oldLine
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
    (edge : FixedTopEdge (Fixed))
    (edgeClass : AffectedOriginalClass hp chosen)
    (copy : AffectedFixedCopy hp ha chosen edgeClass)
    (newCopy : generalCutFixedEdgeEquiv hp ha chosen
      (outputFixedTopWholeEdge data wellFormed chosen false edge) =
        Sum.inr ⟨edgeClass, copy⟩) :
    terminalFixedLineEmbedding data wellFormed schedule last hlast allC
        ((Fixed).lineOfEdge edge.val.val) =
      terminalFreeLineEmbedding data wellFormed schedule last hlast
        ((Free).lineOfEdge (generalCutAnchorFreeStar data wellFormed chosen edgeClass).val) := by
  have encoded := congrArg (generalCutFixedEdgeEquiv hp ha chosen).symm newCopy
  rw [Equiv.symm_apply_apply] at encoded
  have fixedDecoded :
      ((generalCutOutputRealization data wellFormed chosen false).edgeEquiv.symm
        edge.val.val).val =
      generalCutEdgeNaming hp ha chosen (Sum.inr ⟨edgeClass, Sum.inr copy⟩) := by
    have literal := congrArg (fun wholeEdge : Definition73FixedEdge Whole => wholeEdge.val) encoded
    rw [generalCutFixedEdgeEquiv_symm_new_val] at literal
    exact literal
  change outputOldLine data wellFormed chosen false ((Fixed).lineOfEdge edge.val.val) =
    outputOldLine data wellFormed chosen true
      ((Free).lineOfEdge (generalCutAnchorFreeStar data wellFormed chosen edgeClass).val)
  rw [outputOldLine_lineOfEdge, outputOldLine_lineOfEdge, fixedDecoded,
    anchorFree_decoded, generalCutAnchorWholeStar_val,
    generalCutRaw_lineOfEdge_named, generalCutRaw_lineOfEdge_named]
  rfl

end

end Boltzmann.Molecule.TerminalActualAnchorGeometry
