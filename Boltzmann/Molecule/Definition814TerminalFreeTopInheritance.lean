module

public import Boltzmann.Molecule.Definition814AllCSegmentSingleton
public import Boltzmann.Molecule.Definition83GeneralCutComponents

/-!
# Inherited top ends of an actual terminal free output

A last scheduled atom cannot be a child along any original bond. Therefore
every original bond port at that atom is bottom. An affected edge allocated
free can consequently have no top port. All top ends of the actual free
output are the literal inherited original top ends, including empty lines.

This is an exact finite-incidence result for arbitrary C/O molecules.
There is no all-C, fullness, fixed-end, probability or measure premise.
It supplies actual output-carrier completeness for later native top
coordinate transport; it does not itself identify singular measures.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TerminalFreeTopInheritance

open Classical
open AllCSegmentSingleton
open RawIncidence.OvSegment
open AffectedSegmentPorts GeneralCutRaw GeneralCutArity GeneralCutLinePath
open GeneralCutInheritedEnds
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization)
  (last : Fin data.incidence.atomCount)
  (hlast : last.val + 1 = data.incidence.atomCount)

local notation "selection" => ({schedule.atomAt last} : Finset data.incidence.Atom)
local notation "Whole" => MoleculeData.incidence (generalCutData data wellFormed selection)
local notation "Free" => MoleculeData.incidence (generalCutOutputData data wellFormed selection true)

include hlast

/-- Allocation to the actual free side forces an incident affected port
to be at the selected terminal atom. Its original bond side is bottom. -/
theorem affected_free_port_bottom
    (edgeClass : AffectedOriginalClass wellFormed.linePathWellFormed selection)
    (edge : AffectedClassCutEdge wellFormed.linePathWellFormed wellFormed.parentAcyclic
      selection edgeClass)
    (port : data.incidence.Port)
    (incident : (Whole).portEdge port =
      generalCutEdgeNaming wellFormed.linePathWellFormed wellFormed.parentAcyclic selection
        (Sum.inr ⟨edgeClass, edge⟩))
    (free : GeneralCutEdgeFree data wellFormed selection
      (generalCutEdgeNaming wellFormed.linePathWellFormed wellFormed.parentAcyclic selection
        (Sum.inr ⟨edgeClass, edge⟩))) :
    data.incidence.portSide port = .bottom := by
  obtain ⟨localPort, samePort, _⟩ :=
    (generalCutRaw_affected_fiber wellFormed.linePathWellFormed wellFormed.parentAcyclic
      selection edgeClass edge port).mp incident
  have atLast : data.incidence.portAtom port = schedule.atomAt last :=
    Finset.mem_singleton.mp
      ((generalCutEdgeFree_iff_of_port data wellFormed selection _ port incident).mp free)
  obtain ⟨bond, portEdgeEq⟩ := localPort.property
  have originalBond : data.incidence.edgeForm (data.incidence.portEdge port) = .bond := by
    rw [← samePort, portEdgeEq]
    exact bond.val.property
  exact terminal_bond_port_bottom wellFormed.linePathWellFormed.bondOrientation
    schedule last hlast port atLast originalBond

/-- Every free whole-cut top is an inherited original top, with its
literal endpoint embedding rather than an arbitrary equivalent carrier. -/
theorem free_top_inherited (edge : (Whole).Edge)
    (top : (Whole).IsTopEnd edge)
    (free : GeneralCutEdgeFree data wellFormed selection edge) :
    ∃ original : data.incidence.TopEnd,
      (generalCutTopEndEmbedding wellFormed.linePathWellFormed wellFormed.parentAcyclic
        selection original).val = edge := by
  obtain ⟨untouched | ⟨edgeClass, localEdge⟩, rfl⟩ :=
    (generalCutEdgeNaming wellFormed.linePathWellFormed wellFormed.parentAcyclic selection).surjective edge
  · have originalTop : data.incidence.IsTopEnd untouched.val := by
      rw [data.incidence.isTopEnd_iff, data.incidence.mem_endEdges]
      change (generalCutRaw wellFormed.linePathWellFormed wellFormed.parentAcyclic selection).IsTopEnd
        (generalCutEdgeNaming wellFormed.linePathWellFormed wellFormed.parentAcyclic
          selection (Sum.inl untouched)) at top
      rw [RawIncidence.isTopEnd_iff, RawIncidence.mem_endEdges,
        generalCutRaw_untouched_edgeForm, generalCutRaw_untouched_ports] at top
      exact top
    exact ⟨⟨untouched.val, originalTop⟩, rfl⟩
  · have topData := ((Whole).isTopEnd_iff _).mp top
    rcases topData.2 with empty | ⟨port, member, portTop⟩
    · exact False.elim ((generalCutRaw_affected_not_empty wellFormed.linePathWellFormed
        wellFormed.parentAcyclic selection edgeClass localEdge) empty)
    · have incident := ((Whole).mem_portsOfEdge _ port).mp member
      have portBottom := affected_free_port_bottom data wellFormed schedule last hlast
        edgeClass localEdge port incident free
      change data.incidence.portSide port = .top at portTop
      rw [portBottom] at portTop
      cases portTop

/-- Actual standalone free-output top readback through its component
realization. Empty inherited top/bottom ends are retained without a port. -/
theorem freeOutput_top_inherited (top : (Free).TopEnd) :
    ∃ original : data.incidence.TopEnd,
      ((generalCutOutputRealization data wellFormed selection true).topEndEquiv.symm
        top).val =
      generalCutTopEndEmbedding wellFormed.linePathWellFormed wellFormed.parentAcyclic
        selection original := by
  let restriction := generalCutOutputRealization data wellFormed selection true
  let retained := restriction.topEndEquiv.symm top
  have selectedComponent : (Whole).moleculeComponentOfEdge retained.val.val ∈
      generalCutOutputComponents data wellFormed selection true := retained.property
  have free : GeneralCutEdgeFree data wellFormed selection retained.val.val :=
    of_decide_eq_true ((generalCutOutput_component_mem_iff data wellFormed selection
      true retained.val.val).mp selectedComponent)
  obtain ⟨original, sameEdge⟩ := free_top_inherited data wellFormed schedule last
    hlast retained.val.val retained.val.property free
  exact ⟨original, Subtype.ext sameEdge.symm⟩

end

end Boltzmann.Molecule.TerminalFreeTopInheritance
