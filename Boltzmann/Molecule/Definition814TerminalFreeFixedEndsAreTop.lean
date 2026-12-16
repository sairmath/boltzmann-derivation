module

public import Boltzmann.Molecule.Definition812GeneralCutOutputCarriers
public import Boltzmann.Molecule.Definition812GeneralCutFixedCarrier

/-!
# Actual free-output fixed ends are inherited original fixed ends

Every new local fixed copy has its independently constructed ORIGINAL
incident port at an unselected atom. It is therefore allocated to the
fixed output, never to the free output. Every actual free-output fixed
end is consequently an inherited original fixed end with the same side.

If original fixed ends are all top, the ACTUAL free output has this same
property. This works for arbitrary selections and arbitrary C/O mixtures;
terminality and all-C are not necessary for this side of the cut.
Original empty ends are not fixed ends and remain allocated free by the
existing construction. No fullness or nonempty output carrier is needed.

This supplies a finite prerequisite for the top-only star/raw fiber
inverse. It neither assumes a fixed-slice law nor restricts an ambient
almost-everywhere identity to a singular slice.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TerminalFreeFixedEndsAreTop

open Classical
open RawIncidence.OvSegment
open AffectedSegmentPorts OriginalPortBridge OriginalCutIncidence
open GeneralCutRaw GeneralCutLinePath GeneralCutInheritedEnds GeneralCutFixedData
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers
open Definition812OrderedCut

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "hp" => wellFormed.linePathWellFormed
local notation "ha" => wellFormed.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wellFormed selection)
local notation "Free" => MoleculeData.incidence (generalCutOutputData data wellFormed selection true)

/-- An actual new fixed copy is incident to its actual unselected original
atom, so its free allocation is impossible. Neither its name nor its
fixed edge form is used as a substitute for this allocation proof. -/
theorem generalCut_newFixed_not_free
    (edgeClass : AffectedOriginalClass hp selection)
    (copy : AffectedFixedCopy hp ha selection edgeClass) :
    ¬ GeneralCutEdgeFree data wellFormed selection
      (generalCutEdgeNaming hp ha selection (Sum.inr ⟨edgeClass, Sum.inr copy⟩)) := by
  let segment := canonicalOriginalSegment hp edgeClass.val
  let maximal := canonicalOriginalSegment_isMaximal hp edgeClass.val
  let atomsNonempty := affectedClass_atoms_nonempty hp selection edgeClass
  let selected := affectedClass_selected_nonempty hp selection edgeClass
  let indices := originalSelectedIndices hp ha segment maximal atomsNonempty selection
  let indicesNonempty := originalSelectedIndices_nonempty hp ha segment maximal
    atomsNonempty selection selected
  let ordered := Incidence.fixedCopyPort indices indicesNonempty copy
  let original := orderedOriginalBondPortEquiv hp segment ordered
  have incident : (Whole).portEdge original.val =
      generalCutEdgeNaming hp ha selection (Sum.inr ⟨edgeClass, Sum.inr copy⟩) := by
    change (generalCutRaw hp ha selection).portEdge original.val = _
    rw [generalCutRaw_portEdge_affected hp ha selection ⟨edgeClass, original⟩]
    apply congrArg (generalCutEdgeNaming hp ha selection)
    apply congrArg Sum.inr
    apply congrArg (fun edge => Sigma.mk edgeClass edge)
    change originalBondCutPortEdge hp ha segment maximal atomsNonempty selection selected
      (orderedOriginalBondPortEquiv hp segment ordered) = Sum.inr copy
    rw [originalBondCutPortEdge_apply_ordered]
    exact Incidence.portEdge_fixedCopyPort indices indicesNonempty copy
  have owner : ordered.val.1 = copy.val :=
    (EdgeFormData.fixedCopy_orientation indices indicesNonempty copy).2.2.1
  intro free
  have selectedAtom : data.incidence.portAtom original.val ∈ selection :=
    (generalCutEdgeFree_iff_of_port data wellFormed selection _ original.val incident).mp free
  change data.incidence.portAtom
    (orderedOriginalBondPortEquiv hp segment ordered).val ∈ selection at selectedAtom
  rw [orderedOriginalBondPortEquiv_atom hp ha segment maximal atomsNonempty, owner] at selectedAtom
  exact copy.property ((mem_originalSelectedIndices hp ha segment maximal atomsNonempty
    selection copy.val).mpr selectedAtom)

/-- A whole-cut fixed edge allocated free has its literal inherited fixed
identity. Actual new fixed copies were excluded by their incident atoms,
not by adding an output classification premise. -/
theorem generalCut_free_fixed_inherited (edge : (Whole).Edge)
    (fixed : edge ∈ (Whole).fixedEndEdges)
    (free : GeneralCutEdgeFree data wellFormed selection edge) :
    ∃ original : Definition73FixedEdge data.incidence,
      generalCutEdgeNaming hp ha selection
        (Sum.inl (originalFixedUntouched hp selection original)) = edge := by
  let fixedEdge : Definition73FixedEdge (Whole) := ⟨edge, fixed⟩
  obtain ⟨original | ⟨edgeClass, copy⟩, equal⟩ :=
    (generalCutFixedEdgeEquiv hp ha selection).symm.surjective fixedEdge
  · refine ⟨original, ?_⟩
    have same := congrArg Subtype.val equal
    rw [generalCutFixedEdgeEquiv_symm_original_val] at same
    exact same
  · have same := congrArg Subtype.val equal
    rw [generalCutFixedEdgeEquiv_symm_new_val] at same
    exact False.elim (generalCut_newFixed_not_free data wellFormed selection edgeClass copy
      (same.symm ▸ free))

/-- The ACTUAL standalone free output retains the original top-only
fixed-boundary condition. The result applies to every atom selection,
including empty selections and arbitrary original C/O kinds. -/
theorem generalCutFree_fixedEndsAreTop
    (fixedAreTop : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
    (edge : (Free).Edge) (fixed : edge ∈ (Free).fixedEndEdges) :
    (Free).IsTopEnd edge := by
  let restriction := generalCutOutputRealization data wellFormed selection true
  let retained := restriction.edgeEquiv.symm edge
  have wholeFixed : retained.val ∈ (Whole).fixedEndEdges := by
    change (generalCutOutputEdgeEquiv data wellFormed selection true edge).val ∈ _
    exact (generalCutOutputEdgeEquiv_fixed_iff data wellFormed selection true edge).mp fixed
  have wholeFree : GeneralCutEdgeFree data wellFormed selection retained.val :=
    of_decide_eq_true (generalCutOutputEdgeEquiv_allocation
      data wellFormed selection true edge)
  obtain ⟨original, inherited⟩ := generalCut_free_fixed_inherited
    data wellFormed selection retained.val wholeFixed wholeFree
  have originalTop : data.incidence.IsTopEnd original.val :=
    fixedAreTop original.val original.property
  have wholeTop : (Whole).IsTopEnd retained.val := by
    rw [← inherited]
    change (Whole).IsTopEnd
      (generalCutTopEndEmbedding hp ha selection ⟨original.val, originalTop⟩).val
    exact (generalCutTopEndEmbedding hp ha selection ⟨original.val, originalTop⟩).property
  let top : ComponentRestrictionTopEnd (generalCutData data wellFormed selection)
      (generalCutOutputComponents data wellFormed selection true) :=
    ⟨⟨retained.val, wholeTop⟩,
      ((generalCutData data wellFormed selection).mem_edgesInMoleculeComponents_iff
        (generalCutOutputComponents data wellFormed selection true) retained.val).mp
          retained.property⟩
  have same : (restriction.topEndEquiv top).val = edge := by
    rw [restriction.topEndEquiv_edge]
    change restriction.edgeEquiv retained = edge
    exact restriction.edgeEquiv.apply_symm_apply edge
  rw [← same]
  exact (restriction.topEndEquiv top).property

end

end Boltzmann.Molecule.TerminalFreeFixedEndsAreTop
