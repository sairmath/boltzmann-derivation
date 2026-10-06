module

public import Boltzmann.Molecule.Definition814AllCSegmentSingleton
public import Boltzmann.Molecule.Definition83GeneralCutComponents

/-!
# Inherited complementary tops of the actual fixed output

For an all-C original molecule every original segment has at most one
bond. In the existing ordered cut incidence, any unselected original port
then belongs to its actual fixed copy: the nonfixed internal-top case is
impossible. Consequently every nonfixed top of the actual fixed output
is an inherited nonfixed original top, with its actual allocation retained.

This finite statement holds for every selection, so terminal singleton
cuts specialize it directly. It does not need fullness, an original
fixed-ends-are-top premise, a line-injection premise, or a measure identity.
It identifies actual endpoint carriers, not merely their cardinalities.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TerminalFixedComplementTopInheritance

open Classical AllCSegmentSingleton
open RawIncidence.OvSegment
open AffectedSegmentPorts OriginalPortBridge OriginalCutIncidence OriginalCutArity
open GeneralCutRaw GeneralCutArity GeneralCutLinePath GeneralCutInheritedEnds
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open Definition812OrderedCut

noncomputable section

variable {M : RawIncidence}

private theorem allC_bondCount_le_one
    (allC : ∀ atom : M.Atom, M.atomKind atom = .C) (segment : M.OvSegment) :
    (bondEdgesHighToLow segment).length ≤ 1 := by
  rw [bondEdgesHighToLow, segment_edges_singleton allC segment]
  by_cases bond : M.edgeForm segment.firstEdge = .bond <;> simp [bond]

private theorem ordered_unselected_port_fixed {q : ℕ} (bound : q ≤ 1)
    (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty)
    (port : Incidence.OrderedPort q) (unselected : port.val.1 ∉ A) :
    EdgeFormData.edgeForm A nonempty (Incidence.portEdge A nonempty port) =
      .nonemptyEnd .fixed := by
  rcases port with ⟨⟨atom, side⟩, valid⟩
  cases side with
  | bottom =>
    change EdgeFormData.edgeForm A nonempty
      (Incidence.portEdge A nonempty (Incidence.bottomPort atom valid)) = _
    rw [Incidence.portEdge_unselected_bottom A nonempty atom unselected valid]
    rfl
  | top =>
    have positive : 0 < atom.val := valid
    have notBounded : ¬ atom.val < q := by omega
    change EdgeFormData.edgeForm A nonempty
      (Incidence.portEdge A nonempty (Incidence.topPort atom valid)) = _
    rw [Incidence.portEdge_unselected_bottom_endpoint_top A nonempty atom
      unselected positive notBounded]
    rfl

/-- Every unselected actual bond-associated port of an affected all-C
class is routed by the EXISTING incidence to an actual fixed-form edge.
The only extra free case in that definition is ruled out by the proved
one-bond bound, not by assuming the desired form. -/
theorem affected_unselected_port_fixed
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (selection : Finset M.Atom)
    (allC : ∀ atom : M.Atom, M.atomKind atom = .C)
    (edgeClass : AffectedOriginalClass hpath selection)
    (port : OriginalBondPort (canonicalOriginalSegment hpath edgeClass.val))
    (unselected : M.portAtom port.val ∉ selection) :
    originalBondCutEdgeForm hpath hacyclic
        (canonicalOriginalSegment hpath edgeClass.val)
        (canonicalOriginalSegment_isMaximal hpath edgeClass.val)
        (affectedClass_atoms_nonempty hpath selection edgeClass)
        selection (affectedClass_selected_nonempty hpath selection edgeClass)
        (affectedClassPortEdge hpath hacyclic selection edgeClass port) =
      .nonemptyEnd .fixed := by
  let segment := canonicalOriginalSegment hpath edgeClass.val
  let hmax := canonicalOriginalSegment_isMaximal hpath edgeClass.val
  let nonemptyAtoms := affectedClass_atoms_nonempty hpath selection edgeClass
  let selected := affectedClass_selected_nonempty hpath selection edgeClass
  let A := originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms selection
  let nonempty := originalSelectedIndices_nonempty hpath hacyclic segment hmax
    nonemptyAtoms selection selected
  let ordered := (orderedOriginalBondPortEquiv hpath segment).symm port
  have unselectedIndex : ordered.val.1 ∉ A := by
    intro member
    have originalMember := (mem_originalSelectedIndices hpath hacyclic segment hmax
      nonemptyAtoms selection ordered.val.1).mp member
    rw [orderedOriginalBondPortEquiv_symm_atom hpath hacyclic segment hmax
      nonemptyAtoms port] at originalMember
    exact unselected originalMember
  change EdgeFormData.edgeForm A nonempty (Incidence.portEdge A nonempty ordered) = _
  exact ordered_unselected_port_fixed (allC_bondCount_le_one allC segment)
    A nonempty ordered unselectedIndex

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom)
  (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)

local notation "Whole" => MoleculeData.incidence (generalCutData data wellFormed selection)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData data wellFormed selection false)

include allC

/-- An actual affected edge with a fixed-output incident port has the
derived fixed edge form. Output allocation and edge form are not conflated. -/
theorem affected_nonfree_incident_edge_fixed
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
    (Whole).edgeForm
      (generalCutEdgeNaming wellFormed.linePathWellFormed wellFormed.parentAcyclic selection
        (Sum.inr ⟨edgeClass, edge⟩)) = .nonemptyEnd .fixed := by
  obtain ⟨localPort, samePort, localIncident⟩ :=
    (generalCutRaw_affected_fiber wellFormed.linePathWellFormed wellFormed.parentAcyclic
      selection edgeClass edge port).mp incident
  have unselected : data.incidence.portAtom localPort.val ∉ selection := by
    intro selected
    apply nonfree
    apply (generalCutEdgeFree_iff_of_port data wellFormed selection _ port incident).mpr
    simpa only [samePort] using selected
  change (generalCutRaw wellFormed.linePathWellFormed wellFormed.parentAcyclic selection).edgeForm
    (generalCutEdgeNaming wellFormed.linePathWellFormed wellFormed.parentAcyclic selection
      (Sum.inr ⟨edgeClass, edge⟩)) = _
  rw [generalCutRaw_edgeForm_named]
  change originalBondCutEdgeForm wellFormed.linePathWellFormed wellFormed.parentAcyclic
    (canonicalOriginalSegment wellFormed.linePathWellFormed edgeClass.val)
    (canonicalOriginalSegment_isMaximal wellFormed.linePathWellFormed edgeClass.val)
    (affectedClass_atoms_nonempty wellFormed.linePathWellFormed selection edgeClass)
    selection (affectedClass_selected_nonempty wellFormed.linePathWellFormed selection edgeClass)
    edge = _
  rw [← localIncident]
  exact affected_unselected_port_fixed wellFormed.linePathWellFormed wellFormed.parentAcyclic
    selection allC edgeClass localPort unselected

/-- Every nonfixed whole-cut top allocated fixed is the SAME inherited
nonfixed original top. This classification is derived from actual forms
and port fibers, with no endpoint-surjectivity premise. -/
theorem nonfree_nonfixed_top_inherited (edge : (Whole).Edge)
    (top : (Whole).IsTopEnd edge)
    (nonfree : ¬ GeneralCutEdgeFree data wellFormed selection edge)
    (nonfixed : edge ∉ (Whole).fixedEndEdges) :
    ∃ original : data.incidence.TopEnd,
      original.val ∉ data.incidence.fixedEndEdges ∧
      (generalCutTopEndEmbedding wellFormed.linePathWellFormed wellFormed.parentAcyclic
        selection original).val = edge := by
  obtain ⟨untouched | ⟨edgeClass, localEdge⟩, rfl⟩ :=
    (generalCutEdgeNaming wellFormed.linePathWellFormed wellFormed.parentAcyclic selection).surjective edge
  · have originalTop : data.incidence.IsTopEnd untouched.val := by
      rw [data.incidence.isTopEnd_iff, data.incidence.mem_endEdges]
      change (generalCutRaw wellFormed.linePathWellFormed wellFormed.parentAcyclic selection).IsTopEnd (generalCutEdgeNaming wellFormed.linePathWellFormed
          wellFormed.parentAcyclic selection (Sum.inl untouched)) at top
      rw [RawIncidence.isTopEnd_iff, RawIncidence.mem_endEdges,
        generalCutRaw_untouched_edgeForm, generalCutRaw_untouched_ports] at top
      exact top
    have originalNonfixed : untouched.val ∉ data.incidence.fixedEndEdges := by
      intro fixed
      apply nonfixed
      rw [RawIncidence.mem_fixedEndEdges]
      change (generalCutRaw wellFormed.linePathWellFormed wellFormed.parentAcyclic selection).edgeForm
        (generalCutEdgeNaming wellFormed.linePathWellFormed wellFormed.parentAcyclic selection
          (Sum.inl untouched)) = _
      rw [generalCutRaw_untouched_edgeForm]
      exact (data.incidence.mem_fixedEndEdges untouched.val).mp fixed
    exact ⟨⟨untouched.val, originalTop⟩, originalNonfixed, rfl⟩
  · have topData := ((Whole).isTopEnd_iff _).mp top
    rcases topData.2 with empty | ⟨port, member, _⟩
    · exact False.elim ((generalCutRaw_affected_not_empty wellFormed.linePathWellFormed
        wellFormed.parentAcyclic selection edgeClass localEdge) empty)
    · have incident := ((Whole).mem_portsOfEdge _ port).mp member
      have fixed := affected_nonfree_incident_edge_fixed data wellFormed selection allC
        edgeClass localEdge port incident nonfree
      exact False.elim (nonfixed (((Whole).mem_fixedEndEdges _).mpr fixed))

/-- Exact completeness of the ACTUAL fixed output's complementary-top
carrier. The inherited original top stays nonfixed, and the actual
whole-cut allocation is retained for the original native-volume split. -/
theorem fixedOutput_nonfixedTop_inherited (top : (Fixed).TopEnd)
    (nonfixed : top.val ∉ (Fixed).fixedEndEdges) :
    ∃ original : data.incidence.TopEnd,
      original.val ∉ data.incidence.fixedEndEdges ∧
      ((generalCutOutputRealization data wellFormed selection false).topEndEquiv.symm
        top).val =
        generalCutTopEndEmbedding wellFormed.linePathWellFormed wellFormed.parentAcyclic
          selection original ∧
      ¬ GeneralCutEdgeFree data wellFormed selection
        (generalCutTopEndEmbedding wellFormed.linePathWellFormed wellFormed.parentAcyclic
          selection original).val := by
  let restriction := generalCutOutputRealization data wellFormed selection false
  let retained := restriction.topEndEquiv.symm top
  have selectedComponent : (Whole).moleculeComponentOfEdge retained.val.val ∈
      generalCutOutputComponents data wellFormed selection false := retained.property
  have nonfree : ¬ GeneralCutEdgeFree data wellFormed selection retained.val.val :=
    of_decide_eq_false ((generalCutOutput_component_mem_iff data wellFormed selection
      false retained.val.val).mp selectedComponent)
  have formEq : (Fixed).edgeForm top.val = (Whole).edgeForm retained.val.val := by
    calc
      _ = (Fixed).edgeForm (restriction.topEndEquiv retained).val := by
        rw [Equiv.apply_symm_apply]
      _ = _ := by
        rw [restriction.topEndEquiv_edge]
        exact restriction.edgeForm_map _
  have nonfixedWhole : retained.val.val ∉ (Whole).fixedEndEdges := by
    intro fixed
    apply nonfixed
    rw [RawIncidence.mem_fixedEndEdges, formEq]
    exact ((Whole).mem_fixedEndEdges retained.val.val).mp fixed
  obtain ⟨original, originalNonfixed, sameEdge⟩ := nonfree_nonfixed_top_inherited
    data wellFormed selection allC retained.val.val retained.val.property nonfree nonfixedWhole
  refine ⟨original, originalNonfixed, Subtype.ext sameEdge.symm, ?_⟩
  simpa only [sameEdge] using nonfree

end

end Boltzmann.Molecule.TerminalFixedComplementTopInheritance
