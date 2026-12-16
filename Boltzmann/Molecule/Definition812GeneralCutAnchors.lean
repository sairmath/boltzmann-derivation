module

public import Boltzmann.Molecule.Definition812GeneralCutFixedCarrier

/-!
# Original-bond anchors derived from actual mixed maximal segments

The highest selected original atom supplies its original downward bond
when that bond exists. In the endpoint case the selection is proved to be
the singleton lowest atom, and the anchor is its actual incoming bond.
Mixed selection proves positive bond count, including in that endpoint
case. No anchor existence or output-certificate premise is introduced.

This endpoint-complete choice does NOT assert that an external bottom
edge at a lowest C atom is the same phase variable. The literal printed
bottom-edge prescription and the original singular factors require their
separate source-normalization argument.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OvSegment.GeneralCutAnchors

open AffectedSegmentPorts Definition812OrderedCut

noncomputable section

variable {M : RawIncidence}
variable (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
variable (selection : Finset M.Atom)

abbrev affectedSelectedIndices (edgeClass : AffectedOriginalClass hpath selection) :=
  originalSelectedIndices hpath hacyclic
    (canonicalOriginalSegment hpath edgeClass.val)
    (canonicalOriginalSegment_isMaximal hpath edgeClass.val)
    (affectedClass_atoms_nonempty hpath selection edgeClass) selection

theorem affectedSelectedIndices_nonempty
    (edgeClass : AffectedOriginalClass hpath selection) :
    (affectedSelectedIndices hpath hacyclic selection edgeClass).Nonempty :=
  originalSelectedIndices_nonempty hpath hacyclic
    (canonicalOriginalSegment hpath edgeClass.val)
    (canonicalOriginalSegment_isMaximal hpath edgeClass.val)
    (affectedClass_atoms_nonempty hpath selection edgeClass) selection
    (affectedClass_selected_nonempty hpath selection edgeClass)

/-- Properness is obtained from an actual unselected ORIGINAL atom and
the proved original atom-coordinate equivalence. -/
theorem affectedSelectedIndices_ne_univ
    (edgeClass : AffectedOriginalClass hpath selection) :
    affectedSelectedIndices hpath hacyclic selection edgeClass ≠ Finset.univ := by
  classical
  obtain ⟨atom, incident, notSelected⟩ := edgeClass.property.2
  let original : OriginalAtom (canonicalOriginalSegment hpath edgeClass.val) :=
    ⟨atom, incident⟩
  let coordinates := atomBondCountIndexEquiv hpath hacyclic
    (canonicalOriginalSegment hpath edgeClass.val)
    (canonicalOriginalSegment_isMaximal hpath edgeClass.val)
    (affectedClass_atoms_nonempty hpath selection edgeClass)
  intro full
  have selectedIndex : coordinates.symm original ∈
      affectedSelectedIndices hpath hacyclic selection edgeClass := by
    rw [full]
    exact Finset.mem_univ _
  have selectedAtom := (mem_originalSelectedIndices hpath hacyclic
    (canonicalOriginalSegment hpath edgeClass.val)
    (canonicalOriginalSegment_isMaximal hpath edgeClass.val)
    (affectedClass_atoms_nonempty hpath selection edgeClass) selection
    (coordinates.symm original)).mp selectedIndex
  apply notSelected
  change (coordinates (coordinates.symm original)).val ∈ selection at selectedAtom
  simpa only [Equiv.apply_symm_apply] using selectedAtom

include hacyclic in
/-- A mixed original class has at least one ORIGINAL bond; zero-bond
classes cannot be affected. This is a consequence, not an assumption. -/
theorem affectedOriginalBondCount_positive
    (edgeClass : AffectedOriginalClass hpath selection) :
    0 < (bondEdgesHighToLow (canonicalOriginalSegment hpath edgeClass.val)).length :=
  positive_bond_count_of_proper
    (affectedSelectedIndices hpath hacyclic selection edgeClass)
    (affectedSelectedIndices_nonempty hpath hacyclic selection edgeClass)
    (affectedSelectedIndices_ne_univ hpath hacyclic selection edgeClass)

def affectedHighestSelected (edgeClass : AffectedOriginalClass hpath selection) :=
  anchor (affectedSelectedIndices hpath hacyclic selection edgeClass)
    (affectedSelectedIndices_nonempty hpath hacyclic selection edgeClass)

theorem affectedHighestSelected_mem (edgeClass : AffectedOriginalClass hpath selection) :
    affectedHighestSelected hpath hacyclic selection edgeClass ∈
      affectedSelectedIndices hpath hacyclic selection edgeClass :=
  anchor_mem _ _

/-- If the highest selected atom has no original downward bond, all
selected original atoms are precisely the singleton lowest endpoint. -/
theorem affectedSelectedIndices_singleton_of_no_down
    (edgeClass : AffectedOriginalClass hpath selection)
    (noDown : ¬ (affectedHighestSelected hpath hacyclic selection edgeClass).val <
      (bondEdgesHighToLow (canonicalOriginalSegment hpath edgeClass.val)).length) :
    affectedSelectedIndices hpath hacyclic selection edgeClass =
      {Fin.last (bondEdgesHighToLow (canonicalOriginalSegment hpath edgeClass.val)).length} := by
  classical
  have anchorBound := (affectedHighestSelected hpath hacyclic selection edgeClass).isLt
  have anchorBottom : affectedHighestSelected hpath hacyclic selection edgeClass =
      Fin.last (bondEdgesHighToLow (canonicalOriginalSegment hpath edgeClass.val)).length := by
    apply Fin.ext
    simp only [Fin.val_last]
    omega
  ext index
  constructor
  · intro member
    have lower := anchor_le _
      (affectedSelectedIndices_nonempty hpath hacyclic selection edgeClass) member
    change (affectedHighestSelected hpath hacyclic selection edgeClass).val ≤ index.val at lower
    apply Finset.mem_singleton.mpr
    apply Fin.ext
    have bound := index.isLt
    simp only [Fin.val_last]
    omega
  · intro member
    have indexEq := Finset.mem_singleton.mp member
    rw [indexEq, ← anchorBottom]
    exact affectedHighestSelected_mem hpath hacyclic selection edgeClass

/-- Exact high-to-low original bond coordinate of the endpoint-complete
anchor: the child bond of the highest selected atom, or its incoming bond
in the proved singleton-lowest case. -/
def affectedAnchorIndex (edgeClass : AffectedOriginalClass hpath selection) :
    Fin (bondEdgesHighToLow (canonicalOriginalSegment hpath edgeClass.val)).length := by
  classical
  exact if down : (affectedHighestSelected hpath hacyclic selection edgeClass).val <
      (bondEdgesHighToLow (canonicalOriginalSegment hpath edgeClass.val)).length then
    ⟨(affectedHighestSelected hpath hacyclic selection edgeClass).val, down⟩
  else
    ⟨(bondEdgesHighToLow (canonicalOriginalSegment hpath edgeClass.val)).length - 1, by
      have positive := affectedOriginalBondCount_positive hpath hacyclic selection edgeClass
      omega⟩

theorem affectedAnchorIndex_val_of_down
    (edgeClass : AffectedOriginalClass hpath selection)
    (down : (affectedHighestSelected hpath hacyclic selection edgeClass).val <
      (bondEdgesHighToLow (canonicalOriginalSegment hpath edgeClass.val)).length) :
    (affectedAnchorIndex hpath hacyclic selection edgeClass).val =
      (affectedHighestSelected hpath hacyclic selection edgeClass).val := by
  simp only [affectedAnchorIndex, dite_eq_left down]

theorem affectedAnchorIndex_val_of_no_down
    (edgeClass : AffectedOriginalClass hpath selection)
    (noDown : ¬ (affectedHighestSelected hpath hacyclic selection edgeClass).val <
      (bondEdgesHighToLow (canonicalOriginalSegment hpath edgeClass.val)).length) :
    (affectedAnchorIndex hpath hacyclic selection edgeClass).val =
      (bondEdgesHighToLow (canonicalOriginalSegment hpath edgeClass.val)).length - 1 := by
  simp only [affectedAnchorIndex, dite_eq_right noDown]

/-- This is an actual member of the ORIGINAL bond carrier. -/
def affectedAnchorBond (edgeClass : AffectedOriginalClass hpath selection) :
    OriginalBond (canonicalOriginalSegment hpath edgeClass.val) :=
  bondIndexEquiv (canonicalOriginalSegment hpath edgeClass.val)
    (affectedAnchorIndex hpath hacyclic selection edgeClass)

theorem affectedAnchorBond_parent_of_down
    (edgeClass : AffectedOriginalClass hpath selection)
    (down : (affectedHighestSelected hpath hacyclic selection edgeClass).val <
      (bondEdgesHighToLow (canonicalOriginalSegment hpath edgeClass.val)).length) :
    hpath.bondOrientation.parentAtom
        (affectedAnchorBond hpath hacyclic selection edgeClass).val =
      (atomBondCountIndexEquiv hpath hacyclic
        (canonicalOriginalSegment hpath edgeClass.val)
        (canonicalOriginalSegment_isMaximal hpath edgeClass.val)
        (affectedClass_atoms_nonempty hpath selection edgeClass)
        (affectedHighestSelected hpath hacyclic selection edgeClass)).val := by
  have indexEq : (affectedAnchorIndex hpath hacyclic selection edgeClass).castSucc =
      affectedHighestSelected hpath hacyclic selection edgeClass := by
    apply Fin.ext
    exact affectedAnchorIndex_val_of_down hpath hacyclic selection edgeClass down
  unfold affectedAnchorBond
  rw [parentAtom_bondIndexEquiv_eq_atomBondCountIndexEquiv
    hpath hacyclic _ (canonicalOriginalSegment_isMaximal hpath edgeClass.val)
    (affectedClass_atoms_nonempty hpath selection edgeClass), indexEq]

theorem affectedAnchorBond_child_of_no_down
    (edgeClass : AffectedOriginalClass hpath selection)
    (noDown : ¬ (affectedHighestSelected hpath hacyclic selection edgeClass).val <
      (bondEdgesHighToLow (canonicalOriginalSegment hpath edgeClass.val)).length) :
    hpath.bondOrientation.childAtom
        (affectedAnchorBond hpath hacyclic selection edgeClass).val =
      (atomBondCountIndexEquiv hpath hacyclic
        (canonicalOriginalSegment hpath edgeClass.val)
        (canonicalOriginalSegment_isMaximal hpath edgeClass.val)
        (affectedClass_atoms_nonempty hpath selection edgeClass)
        (affectedHighestSelected hpath hacyclic selection edgeClass)).val := by
  have indexEq : (affectedAnchorIndex hpath hacyclic selection edgeClass).succ =
      affectedHighestSelected hpath hacyclic selection edgeClass := by
    apply Fin.ext
    have indexVal := affectedAnchorIndex_val_of_no_down
      hpath hacyclic selection edgeClass noDown
    have positive := affectedOriginalBondCount_positive hpath hacyclic selection edgeClass
    have bound := (affectedHighestSelected hpath hacyclic selection edgeClass).isLt
    simp only [Fin.val_succ]
    omega
  unfold affectedAnchorBond
  rw [childAtom_bondIndexEquiv_eq_atomBondCountIndexEquiv
    hpath hacyclic _ (canonicalOriginalSegment_isMaximal hpath edgeClass.val)
    (affectedClass_atoms_nonempty hpath selection edgeClass), indexEq]

/-- The corresponding actual nonfixed output: highest-selected downward
edge normally, and the selected segment's top-free boundary in the
singleton-lowest case. No nonexistent bottom edge is manufactured. -/
def affectedAnchorOutput (edgeClass : AffectedOriginalClass hpath selection) :
    OriginalOrderedOutput hpath hacyclic
      (canonicalOriginalSegment hpath edgeClass.val)
      (canonicalOriginalSegment_isMaximal hpath edgeClass.val)
      (affectedClass_atoms_nonempty hpath selection edgeClass)
      selection (affectedClass_selected_nonempty hpath selection edgeClass) := by
  classical
  exact if down : (affectedHighestSelected hpath hacyclic selection edgeClass).val <
      (bondEdgesHighToLow (canonicalOriginalSegment hpath edgeClass.val)).length then
    Sum.inl ⟨affectedHighestSelected hpath hacyclic selection edgeClass,
      affectedHighestSelected_mem hpath hacyclic selection edgeClass, down⟩
  else
    Sum.inr (Sum.inl ⟨(), by
      have positive := affectedOriginalBondCount_positive hpath hacyclic selection edgeClass
      change 0 < (affectedHighestSelected hpath hacyclic selection edgeClass).val
      omega⟩)

/-- The actual nearest-selected label map sends our ORIGINAL anchor to
the displayed downward/top-free output, including the degenerate endpoint. -/
theorem originalBondOutputEquiv_affectedAnchorBond
    (edgeClass : AffectedOriginalClass hpath selection) :
    originalBondOutputEquiv hpath hacyclic
      (canonicalOriginalSegment hpath edgeClass.val)
      (canonicalOriginalSegment_isMaximal hpath edgeClass.val)
      (affectedClass_atoms_nonempty hpath selection edgeClass)
      selection (affectedClass_selected_nonempty hpath selection edgeClass)
      (affectedAnchorBond hpath hacyclic selection edgeClass) =
        affectedAnchorOutput hpath hacyclic selection edgeClass := by
  classical
  apply (originalBondOutputEquiv hpath hacyclic
    (canonicalOriginalSegment hpath edgeClass.val)
    (canonicalOriginalSegment_isMaximal hpath edgeClass.val)
    (affectedClass_atoms_nonempty hpath selection edgeClass)
    selection (affectedClass_selected_nonempty hpath selection edgeClass)).symm.injective
  rw [Equiv.symm_apply_apply]
  change bondIndexEquiv (canonicalOriginalSegment hpath edgeClass.val)
      (affectedAnchorIndex hpath hacyclic selection edgeClass) =
    bondIndexEquiv (canonicalOriginalSegment hpath edgeClass.val)
      (fromOutput (affectedSelectedIndices hpath hacyclic selection edgeClass)
        (affectedSelectedIndices_nonempty hpath hacyclic selection edgeClass)
        (affectedAnchorOutput hpath hacyclic selection edgeClass))
  apply congrArg (bondIndexEquiv (canonicalOriginalSegment hpath edgeClass.val))
  apply Fin.ext
  unfold affectedAnchorOutput
  split_ifs with down
  · rw [fromOutput_selectedDown]
    exact affectedAnchorIndex_val_of_down hpath hacyclic selection edgeClass down
  · rw [fromOutput_topBoundary, affectedAnchorIndex_val_of_no_down
      hpath hacyclic selection edgeClass down]
    have bound := (affectedHighestSelected hpath hacyclic selection edgeClass).isLt
    change (bondEdgesHighToLow (canonicalOriginalSegment hpath edgeClass.val)).length - 1 =
      (affectedHighestSelected hpath hacyclic selection edgeClass).val - 1
    omega

end
end Boltzmann.Molecule.RawIncidence.OvSegment.GeneralCutAnchors
