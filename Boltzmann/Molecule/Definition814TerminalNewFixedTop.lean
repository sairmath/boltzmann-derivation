module

public import Boltzmann.Molecule.Definition814AllCSegmentSingleton
public import Boltzmann.Molecule.Definition83GeneralCutComponents

/-!
# No new bottom end in the actual fixed output of a terminal all-C cut

This is finite incidence geometry for the actual general-cut construction.
Every affected class is one original bond. Its selected terminal endpoint
is incident through a bottom port, so every unselected original port of
that class is top. Therefore an affected edge in the fixed output cannot
be a bottom end. All such bottom ends are literal inherited original ends.

The proof does not assume the desired inherited-bottom classification,
an injective line projection, fullness, fixed-end status, or any measure
identity. Empty edges remain allocated to the free output by the existing
actual component allocation; no atom-free line is silently retained fixed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TerminalNewFixedTop

open Classical
open AllCSegmentSingleton
open RawIncidence.OvSegment
open AffectedSegmentPorts GeneralCutRaw GeneralCutArity GeneralCutLinePath
open GeneralCutInheritedEnds
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents

noncomputable section

variable {M : RawIncidence}

/-- An unselected actual original port in an affected all-C class is
top, by the original bond's endpoint identity and terminal schedule rank.
No normalization of the ordered local q=1 carrier is needed. -/
theorem affected_unselected_port_top
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization) (last : Fin M.atomCount)
    (hlast : last.val + 1 = M.atomCount)
    (allC : ∀ atom : M.Atom, M.atomKind atom = .C)
    (edgeClass : AffectedOriginalClass hpath {schedule.atomAt last})
    (port : OriginalBondPort (canonicalOriginalSegment hpath edgeClass.val))
    (unselected : M.portAtom port.val ≠ schedule.atomAt last) :
    M.portSide port.val = .top := by
  let segment := canonicalOriginalSegment hpath edgeClass.val
  obtain ⟨selectedAtom, segmentMember, selected⟩ := edgeClass.property.1
  have selectedEq : selectedAtom = schedule.atomAt last := Finset.mem_singleton.mp selected
  obtain ⟨selectedPort, selectedAtomEq, selectedEdgeEq⟩ :=
    (mem_segmentAtoms_iff_portEdge allC segment.firstEdge selectedAtom).mp segmentMember
  obtain ⟨bond, portEdgeEq⟩ := port.property
  have bondMember : bond.val.val ∈ segment.edges :=
    (mem_bondsInSegment segment bond.val).mp bond.property
  rw [segment_edges_singleton allC segment, List.mem_singleton] at bondMember
  have sameEdge : M.portEdge port.val = M.portEdge selectedPort :=
    portEdgeEq.trans (bondMember.trans selectedEdgeEq.symm)
  have bondForm : M.edgeForm (M.portEdge selectedPort) = .bond := by
    rw [← sameEdge, portEdgeEq]
    exact bond.val.property
  exact other_terminal_bond_port_top hpath.bondOrientation schedule last hlast
    selectedPort port.val (selectedAtomEq.trans selectedEq) unselected bondForm sameEdge

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization)
  (last : Fin data.incidence.atomCount)
  (hlast : last.val + 1 = data.incidence.atomCount)
  (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)

local notation "selection" => ({schedule.atomAt last} : Finset data.incidence.Atom)
local notation "Whole" => MoleculeData.incidence (generalCutData data wellFormed selection)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData data wellFormed selection false)

include hlast allC

/-- Every actual port on an affected edge allocated to the fixed output
is a top port; allocation is proved from the SAME incident original atom. -/
theorem affected_nonfree_port_top
    (edgeClass : AffectedOriginalClass wellFormed.linePathWellFormed selection)
    (edge : AffectedClassCutEdge wellFormed.linePathWellFormed wellFormed.parentAcyclic
      selection edgeClass)
    (port : data.incidence.Port)
    (incident : (Whole).portEdge port =
      generalCutEdgeNaming wellFormed.linePathWellFormed wellFormed.parentAcyclic selection
        (Sum.inr ⟨edgeClass, edge⟩))
    (nonfree : ¬ GeneralCutEdgeFree data wellFormed selection
      (generalCutEdgeNaming wellFormed.linePathWellFormed wellFormed.parentAcyclic selection
        (Sum.inr ⟨edgeClass, edge⟩))) :
    data.incidence.portSide port = .top := by
  obtain ⟨localPort, samePort, _⟩ :=
    (generalCutRaw_affected_fiber wellFormed.linePathWellFormed wellFormed.parentAcyclic
      selection edgeClass edge port).mp incident
  have unselected : data.incidence.portAtom port ≠ schedule.atomAt last := by
    intro sameAtom
    apply nonfree
    apply (generalCutEdgeFree_iff_of_port data wellFormed selection _ port incident).mpr
    exact Finset.mem_singleton.mpr sameAtom
  have unselectedLocal : data.incidence.portAtom localPort.val ≠ schedule.atomAt last := by
    simpa only [samePort] using unselected
  simpa only [samePort] using affected_unselected_port_top wellFormed.linePathWellFormed
    schedule last hlast allC edgeClass localPort unselectedLocal

/-- A whole-cut bottom allocated fixed is necessarily the SAME inherited
original bottom. This derives the classification directly from actual
incidence; no endpoint-lifting hypothesis is supplied. -/
theorem nonfree_bottom_inherited (edge : (Whole).Edge)
    (bottom : (Whole).IsBottomEnd edge)
    (nonfree : ¬ GeneralCutEdgeFree data wellFormed selection edge) :
    ∃ original : data.incidence.BottomEnd,
      (generalCutBottomEndEmbedding wellFormed.linePathWellFormed wellFormed.parentAcyclic
        selection original).val = edge := by
  obtain ⟨untouched | ⟨edgeClass, localEdge⟩, rfl⟩ :=
    (generalCutEdgeNaming wellFormed.linePathWellFormed wellFormed.parentAcyclic selection).surjective edge
  · have originalBottom : data.incidence.IsBottomEnd untouched.val := by
      rw [data.incidence.isBottomEnd_iff, data.incidence.mem_endEdges]
      change (generalCutRaw wellFormed.linePathWellFormed wellFormed.parentAcyclic selection).IsBottomEnd (generalCutEdgeNaming wellFormed.linePathWellFormed
          wellFormed.parentAcyclic selection (Sum.inl untouched)) at bottom
      rw [RawIncidence.isBottomEnd_iff, RawIncidence.mem_endEdges,
        generalCutRaw_untouched_edgeForm, generalCutRaw_untouched_ports] at bottom
      exact bottom
    exact ⟨⟨untouched.val, originalBottom⟩, rfl⟩
  · have bottomData := ((Whole).isBottomEnd_iff _).mp bottom
    rcases bottomData.2 with empty | ⟨port, member, portBottom⟩
    · exact False.elim ((generalCutRaw_affected_not_empty wellFormed.linePathWellFormed
        wellFormed.parentAcyclic selection edgeClass localEdge) empty)
    · have incident := ((Whole).mem_portsOfEdge _ port).mp member
      have portTop := affected_nonfree_port_top data wellFormed schedule last hlast allC
        edgeClass localEdge port incident nonfree
      change data.incidence.portSide port = .bottom at portBottom
      rw [portTop] at portBottom
      cases portBottom

/-- The exact consumer on the independently constructed standalone fixed
output. Its bottom endpoint decoder is the actual component realization;
the original end and its full literal identity are retained. -/
theorem fixedOutput_bottom_inherited (bottom : (Fixed).BottomEnd) :
    ∃ original : data.incidence.BottomEnd,
      ((generalCutOutputRealization data wellFormed selection false).bottomEndEquiv.symm
        bottom).val =
      generalCutBottomEndEmbedding wellFormed.linePathWellFormed wellFormed.parentAcyclic
        selection original := by
  let restriction := generalCutOutputRealization data wellFormed selection false
  let retained := restriction.bottomEndEquiv.symm bottom
  have selectedComponent : (Whole).moleculeComponentOfEdge retained.val.val ∈
      generalCutOutputComponents data wellFormed selection false := retained.property
  have nonfree : ¬ GeneralCutEdgeFree data wellFormed selection retained.val.val :=
    of_decide_eq_false ((generalCutOutput_component_mem_iff data wellFormed selection
      false retained.val.val).mp selectedComponent)
  obtain ⟨original, sameEdge⟩ := nonfree_bottom_inherited data wellFormed schedule last
    hlast allC retained.val.val retained.val.property nonfree
  exact ⟨original, Subtype.ext sameEdge.symm⟩

end

end Boltzmann.Molecule.TerminalNewFixedTop
