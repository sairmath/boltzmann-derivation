module

public import Boltzmann.Molecule.ActualBothChildClassAllocation
public import Boltzmann.Molecule.ComponentRestrictionDeletedClusters

/-!
# Actual canonical child classes on either side of a cut

For either actual child, the affected witnesses and canonical ALL-bond
equivalence of a newly affected original class are derived from C1918's
sidewise geometry, existing cut_sameClass_iff and component restriction.
The inverse uses a real child bond port. Empty components and all fixed
phases stay untouched. No supplied alignment, source law or whole-tree
closure is asserted; the existing connectivity induction is reused.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualBothChildNewClass

open Classical
open RawIncidence.OvSegment AffectedSegmentPorts
open RawIncidence.OvSegment.GeneralCutRaw
open RawIncidence.OvSegment.GeneralCutLinePath
open RawIncidence.OvSegment.GeneralCutStarData
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputVolume
open ActualCutStarVectorSplit ActualBothChildClassAllocation

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (selection : Finset data.incidence.Atom) (side : Bool)

local notation "M" => data.incidence
local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wf selection)
local notation "F" => MoleculeData.incidence (generalCutOutputData data wf selection side)

variable (childSelection : Finset (MoleculeData.incidence (generalCutOutputData data wf selection side)).Atom)

private abbrev restriction := generalCutOutputRealization data wf selection side
private abbrev childName (atom : (F).Atom) : (M).Atom :=
  (generalCutOutputAtomEquiv data wf selection side atom).val
private abbrev originalPort (port : (F).Port) : (M).Port :=
  ((restriction data wf selection side).portEquiv.symm port).val

private theorem originalPort_atom (port : (F).Port) :
    (M).portAtom (originalPort data wf selection side port) =
      childName data wf selection side ((F).portAtom port) := by
  let r := restriction data wf selection side
  have same : (r.portEquiv.symm port).atom = r.atomEquiv.symm ((F).portAtom port) := by
    apply r.atomEquiv.injective
    rw [← r.portAtom_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact congrArg Subtype.val same

private theorem originalPort_edge (port : (F).Port) :
    ((restriction data wf selection side).edgeEquiv.symm ((F).portEdge port)).val =
      (Whole).portEdge (originalPort data wf selection side port) := by
  let r := restriction data wf selection side
  have same : (r.portEquiv.symm port).edge = r.edgeEquiv.symm ((F).portEdge port) := by
    apply r.edgeEquiv.injective
    rw [← r.portEdge_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact (congrArg Subtype.val same).symm

private abbrev sourceBondPort (edgeClass : (NewlyAffectedClass data wf selection side childSelection))
    (bond : OriginalBond (canonicalOriginalSegment hp edgeClass.val.val)) : (M).Port :=
  (hp).bondOrientation.portOnSide bond.val .bottom

private theorem sourceBondPort_edge (edgeClass : (NewlyAffectedClass data wf selection side childSelection))
    (bond : OriginalBond (canonicalOriginalSegment hp edgeClass.val.val)) :
    (M).portEdge (sourceBondPort data wf selection side childSelection edgeClass bond) = bond.val.val :=
  (hp).bondOrientation.portEdge_portOnSide bond.val .bottom

private theorem sourceBondPort_class (edgeClass : (NewlyAffectedClass data wf selection side childSelection))
    (bond : OriginalBond (canonicalOriginalSegment hp edgeClass.val.val)) :
    (M).maximalOvSegmentOf
      ((M).portEdge (sourceBondPort data wf selection side childSelection edgeClass bond)) =
        edgeClass.val.val :=
  original_class_of_canonical_bond_port hp edgeClass.val.val
    ⟨sourceBondPort data wf selection side childSelection edgeClass bond,
      ⟨bond, sourceBondPort_edge data wf selection side childSelection edgeClass bond⟩⟩

private theorem outputBond_whole_port (edgeClass : (NewlyAffectedClass data wf selection side childSelection))
    (bond : OriginalBond (canonicalOriginalSegment hp edgeClass.val.val)) :
    ((restriction data wf selection side).edgeEquiv.symm
      (newlyAffectedBondOutput data wf selection side childSelection edgeClass bond).val).val =
        (Whole).portEdge (sourceBondPort data wf selection side childSelection edgeClass bond) := by
  let untouched := newlyAffectedBondUntouched data wf selection side childSelection edgeClass bond
  let whole : Definition73StarEdge (generalCutIncidence hp ha selection) :=
    generalCutStarNamedEquiv hp ha selection ⟨Sum.inl untouched.val, untouched.property⟩
  have labels : outputOriginalStar data wf selection side
      (newlyAffectedBondOutput data wf selection side childSelection edgeClass bond) =
      generalCutStarEdgeEquiv hp ha selection whole := by
    apply Subtype.ext
    exact (newlyAffectedBondOutput_original data wf selection side childSelection edgeClass bond).trans
      (generalCutStarEdgeEquiv_untouched hp ha selection untouched.val untouched.property).symm
  have wholeEq : ((restriction data wf selection side).edgeEquiv.symm
      (newlyAffectedBondOutput data wf selection side childSelection edgeClass bond).val).val =
      generalCutEdgeNaming hp ha selection (Sum.inl untouched.val) := by
    cases side <;>
      exact congrArg Subtype.val ((generalCutStarEdgeEquiv hp ha selection).injective labels)
  have portEq := (generalCutRaw_untouched_fiber hp ha selection untouched.val
    (sourceBondPort data wf selection side childSelection edgeClass bond)).mpr
      (sourceBondPort_edge data wf selection side childSelection edgeClass bond)
  exact wholeEq.trans portEq.symm

private def rootBond (edgeClass : (NewlyAffectedClass data wf selection side childSelection)) :
    OriginalBond (canonicalOriginalSegment hp edgeClass.val.val) :=
  bondIndexEquiv (canonicalOriginalSegment hp edgeClass.val.val)
    ⟨0, OriginalUnionClassMeasure.bondCount_positive hp selection (originalChildSelection data wf selection side childSelection) ha edgeClass.val⟩

private abbrev rootPort (edgeClass : (NewlyAffectedClass data wf selection side childSelection)) : (M).Port :=
  sourceBondPort data wf selection side childSelection edgeClass
    (rootBond data wf selection side childSelection edgeClass)

private abbrev rootOutput (edgeClass : (NewlyAffectedClass data wf selection side childSelection)) : Definition73StarEdge F :=
  newlyAffectedBondOutput data wf selection side childSelection edgeClass
    (rootBond data wf selection side childSelection edgeClass)

/-- The actual chosen output's maximal class containing the original chain's
genuine first bond. No child class or compatibility witness is supplied. -/
def childClass (edgeClass : (NewlyAffectedClass data wf selection side childSelection)) : (F).MaximalOvSegment :=
  (F).maximalOvSegmentOf (rootOutput data wf selection side childSelection edgeClass).val

private theorem cut_ports_same_iff (edgeClass : (NewlyAffectedClass data wf selection side childSelection)) (port : (M).Port) :
    (Whole).SameMaximalOvSegment
      ((Whole).portEdge (rootPort data wf selection side childSelection edgeClass))
      ((Whole).portEdge port) ↔
    (M).SameMaximalOvSegment
      ((M).portEdge (rootPort data wf selection side childSelection edgeClass)) ((M).portEdge port) := by
  exact ActualNestedConsumedMask.cut_sameClass_iff hp ha selection
    (rootPort data wf selection side childSelection edgeClass) port
    (by rw [sourceBondPort_class]; exact edgeClass.property)

private theorem child_same_iff_original_port (edgeClass : (NewlyAffectedClass data wf selection side childSelection)) (port : (F).Port) :
    (F).SameMaximalOvSegment (rootOutput data wf selection side childSelection edgeClass).val
      ((F).portEdge port) ↔
    (M).SameMaximalOvSegment
      ((M).portEdge (rootPort data wf selection side childSelection edgeClass))
      ((M).portEdge (originalPort data wf selection side port)) := by
  let r := restriction data wf selection side
  constructor
  · intro same
    have reflected := r.sameMaximalOvSegment_reflect same
    rw [outputBond_whole_port, originalPort_edge] at reflected
    exact (cut_ports_same_iff data wf selection side childSelection edgeClass _).mp reflected
  · intro same
    have lifted := (cut_ports_same_iff data wf selection side childSelection edgeClass _).mpr same
    rw [← outputBond_whole_port data wf selection side childSelection edgeClass
      (rootBond data wf selection side childSelection edgeClass),
      ← originalPort_edge data wf selection side port] at lifted
    have mapped := r.sameMaximalOvSegment_map
      (r.edgeEquiv.symm (rootOutput data wf selection side childSelection edgeClass).val).property
      (r.edgeEquiv.symm ((F).portEdge port)).property lifted
    change (F).SameMaximalOvSegment
      (r.edgeEquiv (r.edgeEquiv.symm (rootOutput data wf selection side childSelection edgeClass).val))
      (r.edgeEquiv (r.edgeEquiv.symm ((F).portEdge port))) at mapped
    simpa only [Equiv.apply_symm_apply] using mapped

private theorem source_same_root (edgeClass : (NewlyAffectedClass data wf selection side childSelection))
    {edge : (M).Edge} (member : edge ∈ (canonicalOriginalSegment hp edgeClass.val.val).edges) :
    (M).SameMaximalOvSegment
      ((M).portEdge (rootPort data wf selection side childSelection edgeClass)) edge := by
  rw [sourceBondPort_edge]
  exact ((M).sameMaximalOvSegment_symm
    ((canonicalOriginalSegment hp edgeClass.val.val).sameMaximalOvSegment_firstEdge_of_mem
      ((mem_bondsInSegment _ _).mp (rootBond data wf selection side childSelection edgeClass).property))).trans
      ((canonicalOriginalSegment hp edgeClass.val.val).sameMaximalOvSegment_firstEdge_of_mem member)

private theorem original_member_of_same_root (edgeClass : (NewlyAffectedClass data wf selection side childSelection)) {edge : (M).Edge}
    (same : (M).SameMaximalOvSegment
      ((M).portEdge (rootPort data wf selection side childSelection edgeClass)) edge) :
    edge ∈ (canonicalOriginalSegment hp edgeClass.val.val).edges := by
  apply List.mem_toFinset.mp
  rw [canonicalOriginalSegment_edges, ← sourceBondPort_class data wf selection side childSelection
    edgeClass (rootBond data wf selection side childSelection edgeClass)]
  exact ((M).mem_maximalOvSegmentEdges _ _).mpr same

private theorem child_bonds_same (edgeClass : (NewlyAffectedClass data wf selection side childSelection))
    (bond : OriginalBond (canonicalOriginalSegment hp edgeClass.val.val)) :
    (F).SameMaximalOvSegment (rootOutput data wf selection side childSelection edgeClass).val
      (newlyAffectedBondOutput data wf selection side childSelection edgeClass bond).val := by
  let r := restriction data wf selection side
  have original := source_same_root data wf selection side childSelection edgeClass
    ((mem_bondsInSegment _ bond.val).mp bond.property)
  rw [← sourceBondPort_edge data wf selection side childSelection edgeClass bond] at original
  have whole := (cut_ports_same_iff data wf selection side childSelection edgeClass _).mpr original
  rw [← outputBond_whole_port data wf selection side childSelection edgeClass
    (rootBond data wf selection side childSelection edgeClass),
    ← outputBond_whole_port data wf selection side childSelection edgeClass bond] at whole
  have mapped := r.sameMaximalOvSegment_map
    (r.edgeEquiv.symm (rootOutput data wf selection side childSelection edgeClass).val).property
    (r.edgeEquiv.symm (newlyAffectedBondOutput data wf selection side childSelection edgeClass bond).val).property
    whole
  change (F).SameMaximalOvSegment
    (r.edgeEquiv (r.edgeEquiv.symm (rootOutput data wf selection side childSelection edgeClass).val))
    (r.edgeEquiv (r.edgeEquiv.symm
      (newlyAffectedBondOutput data wf selection side childSelection edgeClass bond).val)) at mapped
  simpa only [Equiv.apply_symm_apply] using mapped

private theorem canonical_atoms {N : RawIncidence} (hN : N.LinePathWellFormed) (edge : N.Edge) :
    N.segmentAtoms (canonicalOriginalSegment hN (N.maximalOvSegmentOf edge)).firstEdge =
      N.segmentAtoms edge := by
  apply N.segmentAtoms_congr
  apply (canonicalOriginalSegment hN (N.maximalOvSegmentOf edge)).sameMaximalOvSegment_firstEdge_of_mem
  apply List.mem_toFinset.mp
  rw [canonicalOriginalSegment_edges]
  exact N.mem_maximalOvSegmentOf edge

private theorem childName_injective : Function.Injective (childName data wf selection side) := by
  intro first second same
  exact (generalCutOutputAtomEquiv data wf selection side).injective (Subtype.ext same)

private theorem child_selection_iff (atom : (F).Atom) :
    childName data wf selection side atom ∈ (originalChildSelection data wf selection side childSelection) ↔ atom ∈ childSelection := by
  constructor
  · intro member
    obtain ⟨other, selected, equal⟩ := Finset.mem_image.mp member
    exact (childName_injective data wf selection side equal) ▸ selected
  · intro member
    exact Finset.mem_image.mpr ⟨atom, member, rfl⟩

private theorem child_atom_witness (edgeClass : (NewlyAffectedClass data wf selection side childSelection)) (atom : (M).Atom)
    (incident : atom ∈ (M).segmentAtoms (canonicalOriginalSegment hp edgeClass.val.val).firstEdge) :
    ∃ child : (F).Atom,
      child ∈ (F).segmentAtoms (rootOutput data wf selection side childSelection edgeClass).val ∧
      childName data wf selection side child = atom := by
  obtain ⟨port, atAtom, same⟩ := ((M).mem_segmentAtoms _ atom).mp incident
  have parentSide := newlyAffected_all_atoms_side data wf selection side childSelection
    edgeClass atom incident
  let named : (F).Port := (generalCutOutputPortEquiv data wf selection side).symm
    ⟨port, by rw [atAtom]; exact parentSide⟩
  have portRead : originalPort data wf selection side named = port :=
    congrArg Subtype.val ((generalCutOutputPortEquiv data wf selection side).apply_symm_apply _)
  have atomRead : childName data wf selection side ((F).portAtom named) = atom := by
    rw [← originalPort_atom, portRead, atAtom]
  refine ⟨(F).portAtom named, ?_, atomRead⟩
  apply ((F).mem_segmentAtoms _ _).mpr
  refine ⟨named, rfl, ?_⟩
  apply (child_same_iff_original_port data wf selection side childSelection edgeClass named).mpr
  rw [portRead]
  rw [sourceBondPort_edge]
  exact ((M).sameMaximalOvSegment_symm
    ((canonicalOriginalSegment hp edgeClass.val.val).sameMaximalOvSegment_firstEdge_of_mem
      ((mem_bondsInSegment _ _).mp (rootBond data wf selection side childSelection edgeClass).property))).trans same

/-- The constructed actual child class is genuinely affected by the child
selection; its selected and unselected atoms are the original witnesses. -/
theorem childClass_affected (edgeClass : (NewlyAffectedClass data wf selection side childSelection)) :
    OriginalClassAffected (generalCutOutputData_wellFormed data wf selection side).linePathWellFormed childSelection
      (childClass data wf selection side childSelection edgeClass) := by
  have affected : OriginalClassAffected hp (originalChildSelection data wf selection side childSelection) edgeClass.val.val :=
    edgeClass.val.property.resolve_left edgeClass.property
  obtain ⟨selected, selectedIncident, selectedMember⟩ := affected.1
  obtain ⟨outside, outsideIncident, outsideMember⟩ := affected.2
  obtain ⟨childSelected, childSelectedIncident, selectedRead⟩ :=
    child_atom_witness data wf selection side childSelection edgeClass selected selectedIncident
  obtain ⟨childOutside, childOutsideIncident, outsideRead⟩ :=
    child_atom_witness data wf selection side childSelection edgeClass outside outsideIncident
  unfold OriginalClassAffected childClass
  rw [canonical_atoms]
  refine ⟨⟨childSelected, childSelectedIncident, ?_⟩,
    ⟨childOutside, childOutsideIncident, ?_⟩⟩
  · apply (child_selection_iff data wf selection side childSelection childSelected).mp
    rwa [selectedRead]
  · intro member
    apply outsideMember
    have original := (child_selection_iff data wf selection side childSelection childOutside).mpr member
    rwa [outsideRead] at original

/-- The child-affected witness is constructed, not a new external field. -/
def affectedChildClass (edgeClass : (NewlyAffectedClass data wf selection side childSelection)) :
    AffectedOriginalClass (generalCutOutputData_wellFormed data wf selection side).linePathWellFormed childSelection :=
  ⟨childClass data wf selection side childSelection edgeClass,
    childClass_affected data wf selection side childSelection edgeClass⟩

/-- Every original bond is literally a bond in the canonical representative
of the constructed ACTUAL child class. -/
private def originalBondToChild (edgeClass : (NewlyAffectedClass data wf selection side childSelection))
    (bond : OriginalBond (canonicalOriginalSegment hp edgeClass.val.val)) :
    OriginalBond (canonicalOriginalSegment (generalCutOutputData_wellFormed data wf selection side).linePathWellFormed
      (childClass data wf selection side childSelection edgeClass)) := by
  refine ⟨⟨(newlyAffectedBondOutput data wf selection side childSelection edgeClass bond).val,
    newlyAffectedBondOutput_form data wf selection side childSelection edgeClass bond⟩, ?_⟩
  apply (mem_bondsInSegment _ _).mpr
  apply List.mem_toFinset.mp
  rw [canonicalOriginalSegment_edges]
  exact ((F).mem_maximalOvSegmentEdges _ _).mpr
    (child_bonds_same data wf selection side childSelection edgeClass bond)

private theorem originalBondToChild_injective
    (edgeClass : NewlyAffectedClass data wf selection side childSelection) :
    Function.Injective (originalBondToChild data wf selection side childSelection edgeClass) := by
  intro first second same
  have outputs : newlyAffectedBondOutput data wf selection side childSelection edgeClass first =
      newlyAffectedBondOutput data wf selection side childSelection edgeClass second := by
    apply Subtype.ext
    exact congrArg (fun bond : OriginalBond (canonicalOriginalSegment
      (generalCutOutputData_wellFormed data wf selection side).linePathWellFormed
      (childClass data wf selection side childSelection edgeClass)) => bond.val.val) same
  have labels := congrArg
    (fun edge => (outputOriginalStar data wf selection side edge).val) outputs
  rw [newlyAffectedBondOutput_original, newlyAffectedBondOutput_original] at labels
  exact Subtype.ext (Subtype.ext labels)

private theorem originalBondToChild_surjective
    (edgeClass : NewlyAffectedClass data wf selection side childSelection) :
    Function.Surjective (originalBondToChild data wf selection side childSelection edgeClass) := by
  intro childBond
  let r := restriction data wf selection side
  let port : (F).Port :=
    (generalCutOutputData_wellFormed data wf selection side).linePathWellFormed.bondOrientation.portOnSide
      childBond.val .bottom
  have portEdge : (F).portEdge port = childBond.val.val :=
    (generalCutOutputData_wellFormed data wf selection side).linePathWellFormed.bondOrientation.portEdge_portOnSide
      childBond.val .bottom
  have childMember : childBond.val.val ∈
      (childClass data wf selection side childSelection edgeClass).val := by
    rw [← canonicalOriginalSegment_edges
      (generalCutOutputData_wellFormed data wf selection side).linePathWellFormed]
    exact List.mem_toFinset.mpr ((mem_bondsInSegment _ childBond.val).mp childBond.property)
  have childSame : (F).SameMaximalOvSegment
      (rootOutput data wf selection side childSelection edgeClass).val ((F).portEdge port) := by
    rw [portEdge]
    exact ((F).mem_maximalOvSegmentEdges _ _).mp childMember
  have originalSame :=
    (child_same_iff_original_port data wf selection side childSelection edgeClass port).mp childSame
  have originalMember := original_member_of_same_root data wf selection side childSelection edgeClass
    originalSame
  have originalClass : (M).maximalOvSegmentOf
      ((M).portEdge (originalPort data wf selection side port)) = edgeClass.val.val := by
    have classes : (M).maximalOvSegmentOf
        ((M).portEdge (rootPort data wf selection side childSelection edgeClass)) =
        (M).maximalOvSegmentOf ((M).portEdge (originalPort data wf selection side port)) :=
      Subtype.ext (((M).maximalOvSegmentEdges_eq_iff _ _).mpr originalSame)
    exact classes.symm.trans (sourceBondPort_class data wf selection side childSelection edgeClass
      (rootBond data wf selection side childSelection edgeClass))
  have unaffected : ¬ OriginalPortAffected hp selection (originalPort data wf selection side port) := by
    intro affected
    apply edgeClass.property
    have classAffected := affected.2
    rwa [originalClass] at classAffected
  have inheritedForm : (F).edgeForm ((F).portEdge port) =
      (M).edgeForm ((M).portEdge (originalPort data wf selection side port)) := by
    have form := r.edgeForm_map (r.edgeEquiv.symm ((F).portEdge port))
    rw [Equiv.apply_symm_apply, originalPort_edge] at form
    change (F).edgeForm ((F).portEdge port) =
      (generalCutRaw hp ha selection).edgeForm
        ((generalCutRaw hp ha selection).portEdge (originalPort data wf selection side port)) at form
    rw [generalCutRaw_portEdge_untouched hp ha selection
      (originalPort data wf selection side port) unaffected,
      generalCutRaw_untouched_edgeForm] at form
    exact form
  let bond : OriginalBond (canonicalOriginalSegment hp edgeClass.val.val) :=
    ⟨⟨(M).portEdge (originalPort data wf selection side port), by
      rw [← inheritedForm, portEdge]
      exact childBond.val.property⟩,
      (mem_bondsInSegment _ _).mpr originalMember⟩
  refine ⟨bond, Subtype.ext (Subtype.ext ?_)⟩
  change (newlyAffectedBondOutput data wf selection side childSelection edgeClass bond).val = childBond.val.val
  apply r.edgeEquiv.symm.injective
  apply Subtype.ext
  rw [outputBond_whole_port, ← portEdge, originalPort_edge]
  let untouched := newlyAffectedBondUntouched data wf selection side childSelection edgeClass bond
  have firstNamed := (generalCutRaw_untouched_fiber hp ha selection untouched.val
    (sourceBondPort data wf selection side childSelection edgeClass bond)).mpr
      (sourceBondPort_edge data wf selection side childSelection edgeClass bond)
  have secondNamed := (generalCutRaw_untouched_fiber hp ha selection untouched.val
    (originalPort data wf selection side port)).mpr rfl
  exact firstNamed.trans secondNamed.symm

/-- A genuine equivalence with the child's CANONICAL original-bond carrier.
Forward allocation is the actual chosen-side label; inverse allocation is
read from a real child bond port, with whole-cut class reflection proved. -/
def originalBondChildEquiv (edgeClass : NewlyAffectedClass data wf selection side childSelection) :
    OriginalBond (canonicalOriginalSegment hp edgeClass.val.val) ≃
      OriginalBond (canonicalOriginalSegment
        (generalCutOutputData_wellFormed data wf selection side).linePathWellFormed
        (childClass data wf selection side childSelection edgeClass)) :=
  Equiv.ofBijective (originalBondToChild data wf selection side childSelection edgeClass)
    ⟨originalBondToChild_injective data wf selection side childSelection edgeClass,
      originalBondToChild_surjective data wf selection side childSelection edgeClass⟩

/-- The actual canonical child bond reads the SAME original bond label. -/
theorem originalBondChildEquiv_original
    (edgeClass : NewlyAffectedClass data wf selection side childSelection)
    (bond : OriginalBond (canonicalOriginalSegment hp edgeClass.val.val)) :
    (outputOriginalStar data wf selection side
      ⟨(originalBondChildEquiv data wf selection side childSelection edgeClass bond).val.val,
        ((F).mem_starEdges _).mpr
          (Or.inl (originalBondChildEquiv data wf selection side childSelection edgeClass bond).val.property)⟩).val =
      bond.val.val :=
  newlyAffectedBondOutput_original data wf selection side childSelection edgeClass bond

end

end Boltzmann.Molecule.ActualBothChildNewClass
