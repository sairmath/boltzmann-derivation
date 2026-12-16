module

public import Boltzmann.Molecule.ActualNestedUnionClassAllocation
public import Boltzmann.Molecule.ComponentRestrictionDeletedClusters

/-!
# The actual child canonical class of a newly affected original class

This draft consumes the EXISTING proved `cut_sameClass_iff`, which ROOT
will expose without changing its proof in the C783 scope. It is not a
caller hypothesis. Component restriction's public connectivity and exact
port/edge maps then identify the actual child maximal class, its affected
witness, its canonical original-bond carrier, and its genuine free anchor.

Only newly affected original union classes are considered. Parent-affected
classes retain their existing nested-chain treatment. No edge class is
discarded globally, no original fixed phase is changed, and no chain-source
measure identity or P8.18 conclusion is asserted by this finite geometry.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNewChildClass

open Classical
open RawIncidence.OvSegment AffectedSegmentPorts
open RawIncidence.OvSegment.GeneralCutRaw
open RawIncidence.OvSegment.GeneralCutLinePath
open RawIncidence.OvSegment.GeneralCutStarData
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputVolume
open ActualCutStarVectorSplit ActualNestedUnionClassAllocation

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "M" => data.incidence
local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wf selection)
local notation "F" => MoleculeData.incidence (generalCutOutputData data wf selection true)

variable (childSelection : Finset (MoleculeData.incidence (generalCutOutputData data wf selection true)).Atom)

private abbrev restriction := generalCutOutputRealization data wf selection true
private abbrev freeName (atom : (F).Atom) : (M).Atom :=
  (generalCutOutputAtomEquiv data wf selection true atom).val
private abbrev originalPort (port : (F).Port) : (M).Port :=
  ((restriction data wf selection).portEquiv.symm port).val

private theorem originalPort_atom (port : (F).Port) :
    (M).portAtom (originalPort data wf selection port) =
      freeName data wf selection ((F).portAtom port) := by
  let r := restriction data wf selection
  have same : (r.portEquiv.symm port).atom = r.atomEquiv.symm ((F).portAtom port) := by
    apply r.atomEquiv.injective
    rw [← r.portAtom_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact congrArg Subtype.val same

private theorem originalPort_edge (port : (F).Port) :
    ((restriction data wf selection).edgeEquiv.symm ((F).portEdge port)).val =
      (Whole).portEdge (originalPort data wf selection port) := by
  let r := restriction data wf selection
  have same : (r.portEquiv.symm port).edge = r.edgeEquiv.symm ((F).portEdge port) := by
    apply r.edgeEquiv.injective
    rw [← r.portEdge_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact (congrArg Subtype.val same).symm

private abbrev sourceBondPort (edgeClass : (NewlyAffectedClass data wf selection childSelection))
    (bond : OriginalBond (canonicalOriginalSegment hp edgeClass.val.val)) : (M).Port :=
  (hp).bondOrientation.portOnSide bond.val .bottom

private theorem sourceBondPort_edge (edgeClass : (NewlyAffectedClass data wf selection childSelection))
    (bond : OriginalBond (canonicalOriginalSegment hp edgeClass.val.val)) :
    (M).portEdge (sourceBondPort data wf selection childSelection edgeClass bond) = bond.val.val :=
  (hp).bondOrientation.portEdge_portOnSide bond.val .bottom

private theorem sourceBondPort_class (edgeClass : (NewlyAffectedClass data wf selection childSelection))
    (bond : OriginalBond (canonicalOriginalSegment hp edgeClass.val.val)) :
    (M).maximalOvSegmentOf
      ((M).portEdge (sourceBondPort data wf selection childSelection edgeClass bond)) =
        edgeClass.val.val :=
  original_class_of_canonical_bond_port hp edgeClass.val.val
    ⟨sourceBondPort data wf selection childSelection edgeClass bond,
      ⟨bond, sourceBondPort_edge data wf selection childSelection edgeClass bond⟩⟩

private theorem outputBond_whole_port (edgeClass : (NewlyAffectedClass data wf selection childSelection))
    (bond : OriginalBond (canonicalOriginalSegment hp edgeClass.val.val)) :
    ((restriction data wf selection).edgeEquiv.symm
      (newlyAffectedBondOutput data wf selection childSelection edgeClass bond).val).val =
        (Whole).portEdge (sourceBondPort data wf selection childSelection edgeClass bond) := by
  let untouched := newlyAffectedBondUntouched data wf selection childSelection edgeClass bond
  let whole : Definition73StarEdge (generalCutIncidence hp ha selection) :=
    generalCutStarNamedEquiv hp ha selection ⟨Sum.inl untouched.val, untouched.property⟩
  have labels : generalCutStarEdgeEquiv hp ha selection
      (generalCutOutputStarSumEquiv data wf selection
        (Sum.inl (newlyAffectedBondOutput data wf selection childSelection edgeClass bond))) =
      generalCutStarEdgeEquiv hp ha selection whole := by
    apply Subtype.ext
    exact (newlyAffectedBondOutput_original data wf selection childSelection edgeClass bond).trans
      (generalCutStarEdgeEquiv_untouched hp ha selection untouched.val untouched.property).symm
  have wholeEq := congrArg Subtype.val
    ((generalCutStarEdgeEquiv hp ha selection).injective labels)
  have portEq := (generalCutRaw_untouched_fiber hp ha selection untouched.val
    (sourceBondPort data wf selection childSelection edgeClass bond)).mpr
      (sourceBondPort_edge data wf selection childSelection edgeClass bond)
  exact wholeEq.trans portEq.symm

private def rootBond (edgeClass : (NewlyAffectedClass data wf selection childSelection)) :
    OriginalBond (canonicalOriginalSegment hp edgeClass.val.val) :=
  bondIndexEquiv (canonicalOriginalSegment hp edgeClass.val.val)
    ⟨0, OriginalUnionClassMeasure.bondCount_positive hp selection (originalChildSelection data wf selection childSelection) ha edgeClass.val⟩

private abbrev rootPort (edgeClass : (NewlyAffectedClass data wf selection childSelection)) : (M).Port :=
  sourceBondPort data wf selection childSelection edgeClass
    (rootBond data wf selection childSelection edgeClass)

private abbrev rootOutput (edgeClass : (NewlyAffectedClass data wf selection childSelection)) : Definition73StarEdge F :=
  newlyAffectedBondOutput data wf selection childSelection edgeClass
    (rootBond data wf selection childSelection edgeClass)

/-- The actual parent-free maximal class containing the original chain's
genuine first bond. No child class or compatibility witness is supplied. -/
def childClass (edgeClass : (NewlyAffectedClass data wf selection childSelection)) : (F).MaximalOvSegment :=
  (F).maximalOvSegmentOf (rootOutput data wf selection childSelection edgeClass).val

private theorem cut_ports_same_iff (edgeClass : (NewlyAffectedClass data wf selection childSelection)) (port : (M).Port) :
    (Whole).SameMaximalOvSegment
      ((Whole).portEdge (rootPort data wf selection childSelection edgeClass))
      ((Whole).portEdge port) ↔
    (M).SameMaximalOvSegment
      ((M).portEdge (rootPort data wf selection childSelection edgeClass)) ((M).portEdge port) := by
  exact ActualNestedConsumedMask.cut_sameClass_iff hp ha selection
    (rootPort data wf selection childSelection edgeClass) port
    (by rw [sourceBondPort_class]; exact edgeClass.property)

private theorem child_same_iff_original_port (edgeClass : (NewlyAffectedClass data wf selection childSelection)) (port : (F).Port) :
    (F).SameMaximalOvSegment (rootOutput data wf selection childSelection edgeClass).val
      ((F).portEdge port) ↔
    (M).SameMaximalOvSegment
      ((M).portEdge (rootPort data wf selection childSelection edgeClass))
      ((M).portEdge (originalPort data wf selection port)) := by
  let r := restriction data wf selection
  constructor
  · intro same
    have reflected := r.sameMaximalOvSegment_reflect same
    rw [outputBond_whole_port, originalPort_edge] at reflected
    exact (cut_ports_same_iff data wf selection childSelection edgeClass _).mp reflected
  · intro same
    have lifted := (cut_ports_same_iff data wf selection childSelection edgeClass _).mpr same
    rw [← outputBond_whole_port data wf selection childSelection edgeClass
      (rootBond data wf selection childSelection edgeClass),
      ← originalPort_edge data wf selection port] at lifted
    have mapped := r.sameMaximalOvSegment_map
      (r.edgeEquiv.symm (rootOutput data wf selection childSelection edgeClass).val).property
      (r.edgeEquiv.symm ((F).portEdge port)).property lifted
    change (F).SameMaximalOvSegment
      (r.edgeEquiv (r.edgeEquiv.symm (rootOutput data wf selection childSelection edgeClass).val))
      (r.edgeEquiv (r.edgeEquiv.symm ((F).portEdge port))) at mapped
    simpa only [Equiv.apply_symm_apply] using mapped

private theorem source_same_root (edgeClass : (NewlyAffectedClass data wf selection childSelection))
    {edge : (M).Edge} (member : edge ∈ (canonicalOriginalSegment hp edgeClass.val.val).edges) :
    (M).SameMaximalOvSegment
      ((M).portEdge (rootPort data wf selection childSelection edgeClass)) edge := by
  rw [sourceBondPort_edge]
  exact ((M).sameMaximalOvSegment_symm
    ((canonicalOriginalSegment hp edgeClass.val.val).sameMaximalOvSegment_firstEdge_of_mem
      ((mem_bondsInSegment _ _).mp (rootBond data wf selection childSelection edgeClass).property))).trans
      ((canonicalOriginalSegment hp edgeClass.val.val).sameMaximalOvSegment_firstEdge_of_mem member)

private theorem original_member_of_same_root (edgeClass : (NewlyAffectedClass data wf selection childSelection)) {edge : (M).Edge}
    (same : (M).SameMaximalOvSegment
      ((M).portEdge (rootPort data wf selection childSelection edgeClass)) edge) :
    edge ∈ (canonicalOriginalSegment hp edgeClass.val.val).edges := by
  apply List.mem_toFinset.mp
  rw [canonicalOriginalSegment_edges, ← sourceBondPort_class data wf selection childSelection
    edgeClass (rootBond data wf selection childSelection edgeClass)]
  exact ((M).mem_maximalOvSegmentEdges _ _).mpr same

private theorem child_bonds_same (edgeClass : (NewlyAffectedClass data wf selection childSelection))
    (bond : OriginalBond (canonicalOriginalSegment hp edgeClass.val.val)) :
    (F).SameMaximalOvSegment (rootOutput data wf selection childSelection edgeClass).val
      (newlyAffectedBondOutput data wf selection childSelection edgeClass bond).val := by
  let r := restriction data wf selection
  have original := source_same_root data wf selection childSelection edgeClass
    ((mem_bondsInSegment _ bond.val).mp bond.property)
  rw [← sourceBondPort_edge data wf selection childSelection edgeClass bond] at original
  have whole := (cut_ports_same_iff data wf selection childSelection edgeClass _).mpr original
  rw [← outputBond_whole_port data wf selection childSelection edgeClass
    (rootBond data wf selection childSelection edgeClass),
    ← outputBond_whole_port data wf selection childSelection edgeClass bond] at whole
  have mapped := r.sameMaximalOvSegment_map
    (r.edgeEquiv.symm (rootOutput data wf selection childSelection edgeClass).val).property
    (r.edgeEquiv.symm (newlyAffectedBondOutput data wf selection childSelection edgeClass bond).val).property
    whole
  change (F).SameMaximalOvSegment
    (r.edgeEquiv (r.edgeEquiv.symm (rootOutput data wf selection childSelection edgeClass).val))
    (r.edgeEquiv (r.edgeEquiv.symm
      (newlyAffectedBondOutput data wf selection childSelection edgeClass bond).val)) at mapped
  simpa only [Equiv.apply_symm_apply] using mapped

private theorem canonical_atoms {N : RawIncidence} (hN : N.LinePathWellFormed) (edge : N.Edge) :
    N.segmentAtoms (canonicalOriginalSegment hN (N.maximalOvSegmentOf edge)).firstEdge =
      N.segmentAtoms edge := by
  apply N.segmentAtoms_congr
  apply (canonicalOriginalSegment hN (N.maximalOvSegmentOf edge)).sameMaximalOvSegment_firstEdge_of_mem
  apply List.mem_toFinset.mp
  rw [canonicalOriginalSegment_edges]
  exact N.mem_maximalOvSegmentOf edge

private theorem freeName_injective : Function.Injective (freeName data wf selection) := by
  intro first second same
  exact (generalCutOutputAtomEquiv data wf selection true).injective (Subtype.ext same)

private theorem child_selection_iff (atom : (F).Atom) :
    freeName data wf selection atom ∈ (originalChildSelection data wf selection childSelection) ↔ atom ∈ childSelection := by
  constructor
  · intro member
    obtain ⟨other, selected, equal⟩ := Finset.mem_image.mp member
    exact (freeName_injective data wf selection equal) ▸ selected
  · intro member
    exact Finset.mem_image.mpr ⟨atom, member, rfl⟩

private theorem child_atom_witness (edgeClass : (NewlyAffectedClass data wf selection childSelection)) (atom : (M).Atom)
    (incident : atom ∈ (M).segmentAtoms (canonicalOriginalSegment hp edgeClass.val.val).firstEdge) :
    ∃ child : (F).Atom,
      child ∈ (F).segmentAtoms (rootOutput data wf selection childSelection edgeClass).val ∧
      freeName data wf selection child = atom := by
  obtain ⟨port, atAtom, same⟩ := ((M).mem_segmentAtoms _ atom).mp incident
  have parentSelected := newlyAffected_all_atoms_selected data wf selection childSelection
    edgeClass atom incident
  let named : (F).Port := (generalCutOutputPortEquiv data wf selection true).symm
    ⟨port, decide_eq_true (by rw [atAtom]; exact parentSelected)⟩
  have portRead : originalPort data wf selection named = port :=
    congrArg Subtype.val ((generalCutOutputPortEquiv data wf selection true).apply_symm_apply _)
  have atomRead : freeName data wf selection ((F).portAtom named) = atom := by
    rw [← originalPort_atom, portRead, atAtom]
  refine ⟨(F).portAtom named, ?_, atomRead⟩
  apply ((F).mem_segmentAtoms _ _).mpr
  refine ⟨named, rfl, ?_⟩
  apply (child_same_iff_original_port data wf selection childSelection edgeClass named).mpr
  rw [portRead]
  rw [sourceBondPort_edge]
  exact ((M).sameMaximalOvSegment_symm
    ((canonicalOriginalSegment hp edgeClass.val.val).sameMaximalOvSegment_firstEdge_of_mem
      ((mem_bondsInSegment _ _).mp (rootBond data wf selection childSelection edgeClass).property))).trans same

/-- The constructed actual child class is genuinely affected by the child
selection; its selected and unselected atoms are the original witnesses. -/
theorem childClass_affected (edgeClass : (NewlyAffectedClass data wf selection childSelection)) :
    OriginalClassAffected (generalCutOutputData_wellFormed data wf selection true).linePathWellFormed childSelection
      (childClass data wf selection childSelection edgeClass) := by
  have affected : OriginalClassAffected hp (originalChildSelection data wf selection childSelection) edgeClass.val.val :=
    edgeClass.val.property.resolve_left edgeClass.property
  obtain ⟨selected, selectedIncident, selectedMember⟩ := affected.1
  obtain ⟨outside, outsideIncident, outsideMember⟩ := affected.2
  obtain ⟨childSelected, childSelectedIncident, selectedRead⟩ :=
    child_atom_witness data wf selection childSelection edgeClass selected selectedIncident
  obtain ⟨childOutside, childOutsideIncident, outsideRead⟩ :=
    child_atom_witness data wf selection childSelection edgeClass outside outsideIncident
  unfold OriginalClassAffected childClass
  rw [canonical_atoms]
  refine ⟨⟨childSelected, childSelectedIncident, ?_⟩,
    ⟨childOutside, childOutsideIncident, ?_⟩⟩
  · apply (child_selection_iff data wf selection childSelection childSelected).mp
    rwa [selectedRead]
  · intro member
    apply outsideMember
    have original := (child_selection_iff data wf selection childSelection childOutside).mpr member
    rwa [outsideRead] at original

/-- The child-affected witness is constructed, not a new external field. -/
def affectedChildClass (edgeClass : (NewlyAffectedClass data wf selection childSelection)) :
    AffectedOriginalClass (generalCutOutputData_wellFormed data wf selection true).linePathWellFormed childSelection :=
  ⟨childClass data wf selection childSelection edgeClass,
    childClass_affected data wf selection childSelection edgeClass⟩

/-- Every original bond is literally a bond in the canonical representative
of the constructed ACTUAL child class. -/
private def originalBondToChild (edgeClass : (NewlyAffectedClass data wf selection childSelection))
    (bond : OriginalBond (canonicalOriginalSegment hp edgeClass.val.val)) :
    OriginalBond (canonicalOriginalSegment (generalCutOutputData_wellFormed data wf selection true).linePathWellFormed
      (childClass data wf selection childSelection edgeClass)) := by
  refine ⟨⟨(newlyAffectedBondOutput data wf selection childSelection edgeClass bond).val,
    newlyAffectedBondOutput_form data wf selection childSelection edgeClass bond⟩, ?_⟩
  apply (mem_bondsInSegment _ _).mpr
  apply List.mem_toFinset.mp
  rw [canonicalOriginalSegment_edges]
  exact ((F).mem_maximalOvSegmentEdges _ _).mpr
    (child_bonds_same data wf selection childSelection edgeClass bond)

private theorem originalBondToChild_injective
    (edgeClass : NewlyAffectedClass data wf selection childSelection) :
    Function.Injective (originalBondToChild data wf selection childSelection edgeClass) := by
  intro first second same
  have outputs : newlyAffectedBondOutput data wf selection childSelection edgeClass first =
      newlyAffectedBondOutput data wf selection childSelection edgeClass second := by
    apply Subtype.ext
    exact congrArg (fun bond : OriginalBond (canonicalOriginalSegment
      (generalCutOutputData_wellFormed data wf selection true).linePathWellFormed
      (childClass data wf selection childSelection edgeClass)) => bond.val.val) same
  have labels := congrArg
    (fun edge => (outputOriginalStar data wf selection true edge).val) outputs
  rw [newlyAffectedBondOutput_original, newlyAffectedBondOutput_original] at labels
  exact Subtype.ext (Subtype.ext labels)

private theorem originalBondToChild_surjective
    (edgeClass : NewlyAffectedClass data wf selection childSelection) :
    Function.Surjective (originalBondToChild data wf selection childSelection edgeClass) := by
  intro childBond
  let r := restriction data wf selection
  let port : (F).Port :=
    (generalCutOutputData_wellFormed data wf selection true).linePathWellFormed.bondOrientation.portOnSide
      childBond.val .bottom
  have portEdge : (F).portEdge port = childBond.val.val :=
    (generalCutOutputData_wellFormed data wf selection true).linePathWellFormed.bondOrientation.portEdge_portOnSide
      childBond.val .bottom
  have childMember : childBond.val.val ∈
      (childClass data wf selection childSelection edgeClass).val := by
    rw [← canonicalOriginalSegment_edges
      (generalCutOutputData_wellFormed data wf selection true).linePathWellFormed]
    exact List.mem_toFinset.mpr ((mem_bondsInSegment _ childBond.val).mp childBond.property)
  have childSame : (F).SameMaximalOvSegment
      (rootOutput data wf selection childSelection edgeClass).val ((F).portEdge port) := by
    rw [portEdge]
    exact ((F).mem_maximalOvSegmentEdges _ _).mp childMember
  have originalSame :=
    (child_same_iff_original_port data wf selection childSelection edgeClass port).mp childSame
  have originalMember := original_member_of_same_root data wf selection childSelection edgeClass
    originalSame
  have originalClass : (M).maximalOvSegmentOf
      ((M).portEdge (originalPort data wf selection port)) = edgeClass.val.val := by
    have classes : (M).maximalOvSegmentOf
        ((M).portEdge (rootPort data wf selection childSelection edgeClass)) =
        (M).maximalOvSegmentOf ((M).portEdge (originalPort data wf selection port)) :=
      Subtype.ext (((M).maximalOvSegmentEdges_eq_iff _ _).mpr originalSame)
    exact classes.symm.trans (sourceBondPort_class data wf selection childSelection edgeClass
      (rootBond data wf selection childSelection edgeClass))
  have unaffected : ¬ OriginalPortAffected hp selection (originalPort data wf selection port) := by
    intro affected
    apply edgeClass.property
    have classAffected := affected.2
    rwa [originalClass] at classAffected
  have inheritedForm : (F).edgeForm ((F).portEdge port) =
      (M).edgeForm ((M).portEdge (originalPort data wf selection port)) := by
    have form := r.edgeForm_map (r.edgeEquiv.symm ((F).portEdge port))
    rw [Equiv.apply_symm_apply, originalPort_edge] at form
    change (F).edgeForm ((F).portEdge port) =
      (generalCutRaw hp ha selection).edgeForm
        ((generalCutRaw hp ha selection).portEdge (originalPort data wf selection port)) at form
    rw [generalCutRaw_portEdge_untouched hp ha selection
      (originalPort data wf selection port) unaffected,
      generalCutRaw_untouched_edgeForm] at form
    exact form
  let bond : OriginalBond (canonicalOriginalSegment hp edgeClass.val.val) :=
    ⟨⟨(M).portEdge (originalPort data wf selection port), by
      rw [← inheritedForm, portEdge]
      exact childBond.val.property⟩,
      (mem_bondsInSegment _ _).mpr originalMember⟩
  refine ⟨bond, Subtype.ext (Subtype.ext ?_)⟩
  change (newlyAffectedBondOutput data wf selection childSelection edgeClass bond).val = childBond.val.val
  apply r.edgeEquiv.symm.injective
  apply Subtype.ext
  rw [outputBond_whole_port, ← portEdge, originalPort_edge]
  let untouched := newlyAffectedBondUntouched data wf selection childSelection edgeClass bond
  have firstNamed := (generalCutRaw_untouched_fiber hp ha selection untouched.val
    (sourceBondPort data wf selection childSelection edgeClass bond)).mpr
      (sourceBondPort_edge data wf selection childSelection edgeClass bond)
  have secondNamed := (generalCutRaw_untouched_fiber hp ha selection untouched.val
    (originalPort data wf selection port)).mpr rfl
  exact firstNamed.trans secondNamed.symm

/-- A genuine equivalence with the child's CANONICAL original-bond carrier.
Forward allocation is the actual first-free label; inverse allocation is
read from a real child bond port, with whole-cut class reflection proved. -/
def originalBondChildEquiv (edgeClass : NewlyAffectedClass data wf selection childSelection) :
    OriginalBond (canonicalOriginalSegment hp edgeClass.val.val) ≃
      OriginalBond (canonicalOriginalSegment
        (generalCutOutputData_wellFormed data wf selection true).linePathWellFormed
        (childClass data wf selection childSelection edgeClass)) :=
  Equiv.ofBijective (originalBondToChild data wf selection childSelection edgeClass)
    ⟨originalBondToChild_injective data wf selection childSelection edgeClass,
      originalBondToChild_surjective data wf selection childSelection edgeClass⟩

/-- Reading the actual child canonical bond through the first cut returns
its SAME original source bond, not only a same-cardinality index. -/
theorem originalBondChildEquiv_original
    (edgeClass : NewlyAffectedClass data wf selection childSelection)
    (bond : OriginalBond (canonicalOriginalSegment hp edgeClass.val.val)) :
    (outputOriginalStar data wf selection true
      ⟨(originalBondChildEquiv data wf selection childSelection edgeClass bond).val.val,
        ((F).mem_starEdges _).mpr
          (Or.inl (originalBondChildEquiv data wf selection childSelection edgeClass bond).val.property)⟩).val =
      bond.val.val :=
  newlyAffectedBondOutput_original data wf selection childSelection edgeClass bond

/-- The actual child free anchor, transported to its literal original
bond. Its existence follows from the proved child-affected witness. -/
def originalChildFreeAnchor (edgeClass : NewlyAffectedClass data wf selection childSelection) :
    OriginalBond (canonicalOriginalSegment hp edgeClass.val.val) :=
  (originalBondChildEquiv data wf selection childSelection edgeClass).symm
    (freeAnchorBond (generalCutOutputData data wf selection true)
      (generalCutOutputData_wellFormed data wf selection true) childSelection
      (affectedChildClass data wf selection childSelection edgeClass)).val

/-- The anchor's original bond is genuinely SECOND-free under the actual
child star chart. No nonempty FF set or pivot alignment is a premise. -/
theorem originalChildFreeAnchor_actual_free
    (edgeClass : NewlyAffectedClass data wf selection childSelection) :
    OriginalStarSide (generalCutOutputData data wf selection true)
      (generalCutOutputData_wellFormed data wf selection true) childSelection
      (newlyAffectedBondOutput data wf selection childSelection edgeClass
        (originalChildFreeAnchor data wf selection childSelection edgeClass)) = true := by
  let anchor := freeAnchorBond (generalCutOutputData data wf selection true)
    (generalCutOutputData_wellFormed data wf selection true) childSelection
    (affectedChildClass data wf selection childSelection edgeClass)
  have forward : originalBondChildEquiv data wf selection childSelection edgeClass
      (originalChildFreeAnchor data wf selection childSelection edgeClass) = anchor.val :=
    (originalBondChildEquiv data wf selection childSelection edgeClass).apply_symm_apply anchor.val
  have labels : newlyAffectedBondOutput data wf selection childSelection edgeClass
      (originalChildFreeAnchor data wf selection childSelection edgeClass) =
      originalStarBlockEquiv
        (generalCutOutputData_wellFormed data wf selection true).linePathWellFormed childSelection
        (Sum.inr ⟨affectedChildClass data wf selection childSelection edgeClass, anchor.val⟩) := by
    apply Subtype.ext
    exact congrArg (fun bond : OriginalBond (canonicalOriginalSegment
      (generalCutOutputData_wellFormed data wf selection true).linePathWellFormed
      (childClass data wf selection childSelection edgeClass)) => bond.val.val) forward
  rw [labels]
  exact anchor.property

end

end Boltzmann.Molecule.ActualNewChildClass
