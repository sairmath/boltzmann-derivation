module

public import Boltzmann.Molecule.Definition812OriginalBondOutput
public import Boltzmann.Molecule.Definition814SelectedChildCarrier

/-!
# Selected downward outputs retain the actual selected original child bonds

The selected-downward summand of the independent ordered output model is
identified with the ACTUAL selected original child-bond subtype. The map
and its inverse use the same original bond enumeration, and membership is
derived from the joint indexed parent theorem, not from cardinalities.

The selected-downward branch of `originalBondOutputEquiv` is then proved
to return precisely this original bond in both directions. The minimum
selected atom index supplies an actual child-bond anchor whenever it is
strictly below the final index. The final-index case is characterized by
the literal singleton local atom selection, with atoms outside the segment
unrestricted. These are original carrier and ordered-model results, not a
standalone output molecule or a complete operator identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OvSegment.SelectedDownBridge

open Classical

noncomputable section

variable {M : RawIncidence}
variable (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
variable (segment : M.OvSegment) (hmax : segment.IsMaximal)
variable (nonemptyAtoms : (M.segmentAtoms segment.firstEdge).Nonempty)
variable (selection : Finset M.Atom)

/-- Intrinsic selected-child membership reads the actual original parent. -/
theorem mem_selectedOriginalChildBonds_iff_parent
    (bond : OriginalBond segment) :
    bond ∈ selectedOriginalChildBonds hpath segment selection ↔
      hpath.bondOrientation.parentAtom bond.val ∈ selection := by
  classical
  simp only [selectedOriginalChildBonds, Finset.mem_filter, Finset.mem_univ,
    true_and, parentAtomOnSegment]

/-- The selected-downward condition is equivalent to actual selected
child-bond membership at this SAME original bond index. -/
theorem indexed_selectedChild_iff
    (index : Fin (bondEdgesHighToLow segment).length) :
    bondIndexEquiv segment index ∈ selectedOriginalChildBonds hpath segment selection ↔
      index.castSucc ∈
        originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms selection := by
  rw [mem_selectedOriginalChildBonds_iff_parent, mem_originalSelectedIndices,
    parentAtom_bondIndexEquiv_eq_atomBondCountIndexEquiv
      hpath hacyclic segment hmax nonemptyAtoms index]

/-- The explicit selected-downward/original-child equivalence. Both maps
retain the original bond index and the original underlying bond identity. -/
def selectedDownOriginalChildEquiv :
    Definition812OrderedCut.SelectedDown
        (originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms selection) ≃
      {bond : OriginalBond segment //
        bond ∈ selectedOriginalChildBonds hpath segment selection} where
  toFun down := by
    let index : Fin (bondEdgesHighToLow segment).length := ⟨down.val.val, down.property.2⟩
    have same : index.castSucc = down.val := Fin.ext rfl
    refine ⟨bondIndexEquiv segment index, ?_⟩
    apply (indexed_selectedChild_iff hpath hacyclic segment hmax nonemptyAtoms selection index).mpr
    rw [same]
    exact down.property.1
  invFun child := by
    let index := (bondIndexEquiv segment).symm child.val
    refine ⟨index.castSucc, ?_, index.isLt⟩
    apply (indexed_selectedChild_iff hpath hacyclic segment hmax nonemptyAtoms selection index).mp
    simpa only [index, Equiv.apply_symm_apply] using child.property
  left_inv down := by
    apply Subtype.ext
    apply Fin.ext
    change ((bondIndexEquiv segment).symm
      (bondIndexEquiv segment ⟨down.val.val, down.property.2⟩)).val = down.val.val
    rw [Equiv.symm_apply_apply]
  right_inv child := by
    apply Subtype.ext
    exact (bondIndexEquiv segment).apply_symm_apply child.val

/-- The forward equivalence preserves the precise original bond value,
not merely its parent atom or an equal cardinality class. -/
theorem selectedDownOriginalChildEquiv_originalBond
    (down : Definition812OrderedCut.SelectedDown
      (originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms selection)) :
    (selectedDownOriginalChildEquiv hpath hacyclic segment hmax nonemptyAtoms selection down).val =
      bondIndexEquiv segment ⟨down.val.val, down.property.2⟩ := rfl

/-- The inverse reads the same original bond's index as its selected parent
coordinate. -/
theorem selectedDownOriginalChildEquiv_symm_index
    (child : {bond : OriginalBond segment //
      bond ∈ selectedOriginalChildBonds hpath segment selection}) :
    ((selectedDownOriginalChildEquiv hpath hacyclic segment hmax nonemptyAtoms selection).symm
      child).val = ((bondIndexEquiv segment).symm child.val).castSucc := rfl

/-- The same underlying `M.BondEdge` belongs to the existing actual
selected-child finset, using its established intrinsic-carrier image bridge. -/
theorem selectedDownOriginalChildEquiv_mem_selectedChildBonds
    (down : Definition812OrderedCut.SelectedDown
      (originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms selection)) :
    (selectedDownOriginalChildEquiv hpath hacyclic segment hmax nonemptyAtoms selection down).val.val ∈
      selectedChildBonds hpath segment selection := by
  classical
  rw [← image_selectedOriginalChildBonds]
  exact Finset.mem_image.mpr
    ⟨(selectedDownOriginalChildEquiv hpath hacyclic segment hmax nonemptyAtoms selection down).val,
      (selectedDownOriginalChildEquiv hpath hacyclic segment hmax nonemptyAtoms selection down).property,
      rfl⟩

/-- Passing from the intrinsic segment subtype to the existing actual
selected-child subtype changes no underlying bond value, in either direction. -/
def originalSelectedChildActualEquiv :
    {bond : OriginalBond segment // bond ∈ selectedOriginalChildBonds hpath segment selection} ≃
      {bond : M.BondEdge // bond ∈ selectedChildBonds hpath segment selection} where
  toFun child :=
    ⟨child.val.val, (mem_selectedChildBonds hpath segment selection child.val.val).mpr
      ⟨child.val.property,
        (mem_selectedOriginalChildBonds_iff_parent hpath segment selection child.val).mp child.property⟩⟩
  invFun child := by
    let membership := (mem_selectedChildBonds hpath segment selection child.val).mp child.property
    have inSegment := membership.1
    have chosen := membership.2
    let original : OriginalBond segment := ⟨child.val, inSegment⟩
    exact ⟨original, (mem_selectedOriginalChildBonds_iff_parent hpath segment selection original).mpr chosen⟩
  left_inv child := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv child := by
    apply Subtype.ext
    rfl

/-- Full equivalence with the existing original `M.BondEdge` selected-child
carrier, obtained through the explicit identity-preserving subtype bridge. -/
def selectedDownActualChildEquiv :
    Definition812OrderedCut.SelectedDown
        (originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms selection) ≃
      {bond : M.BondEdge // bond ∈ selectedChildBonds hpath segment selection} :=
  (selectedDownOriginalChildEquiv hpath hacyclic segment hmax nonemptyAtoms selection).trans
    (originalSelectedChildActualEquiv hpath segment selection)

/-- The complete selected-downward equivalence returns the same original
bond, including its unchanged original edge identity inside that bond. -/
theorem selectedDownActualChildEquiv_originalBond
    (down : Definition812OrderedCut.SelectedDown
      (originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms selection)) :
    (selectedDownActualChildEquiv hpath hacyclic segment hmax nonemptyAtoms selection down).val =
      (bondIndexEquiv segment ⟨down.val.val, down.property.2⟩).val := rfl

/-- The selected-downward output's inverse is precisely its actual original
selected child bond. This is an equality of original bond identities. -/
theorem originalBondOutputEquiv_symm_selectedDown
    (selected : (selection ∩ M.segmentAtoms segment.firstEdge).Nonempty)
    (down : Definition812OrderedCut.SelectedDown
      (originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms selection)) :
    (originalBondOutputEquiv hpath hacyclic segment hmax nonemptyAtoms selection selected).symm
        (Sum.inl down) =
      (selectedDownOriginalChildEquiv hpath hacyclic segment hmax nonemptyAtoms selection down).val :=
  rfl

/-- The forward nearest-anchor map returns exactly the selected-downward
summand corresponding to the SAME original child bond. -/
theorem originalBondOutputEquiv_selectedDown
    (selected : (selection ∩ M.segmentAtoms segment.firstEdge).Nonempty)
    (down : Definition812OrderedCut.SelectedDown
      (originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms selection)) :
    originalBondOutputEquiv hpath hacyclic segment hmax nonemptyAtoms selection selected
        (selectedDownOriginalChildEquiv hpath hacyclic segment hmax nonemptyAtoms selection down).val =
      Sum.inl down := by
  rw [← originalBondOutputEquiv_symm_selectedDown
    hpath hacyclic segment hmax nonemptyAtoms selection selected down]
  exact (originalBondOutputEquiv hpath hacyclic segment hmax nonemptyAtoms selection selected).apply_symm_apply
    (Sum.inl down)

/-- If the highest selected atom is not the original bottom endpoint, its
actual downward child bond supplies the selected original anchor. -/
def anchorSelectedOriginalChild
    (selected : (selection ∩ M.segmentAtoms segment.firstEdge).Nonempty)
    (beforeLast : (Definition812OrderedCut.anchor
      (originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms selection)
      (originalSelectedIndices_nonempty hpath hacyclic segment hmax nonemptyAtoms selection selected)).val <
        (bondEdgesHighToLow segment).length) :
    {bond : OriginalBond segment // bond ∈ selectedOriginalChildBonds hpath segment selection} :=
  selectedDownOriginalChildEquiv hpath hacyclic segment hmax nonemptyAtoms selection
    ⟨Definition812OrderedCut.anchor
      (originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms selection)
      (originalSelectedIndices_nonempty hpath hacyclic segment hmax nonemptyAtoms selection selected),
      Definition812OrderedCut.anchor_mem _ _, beforeLast⟩

/-- The constructed child anchor's parent is the actual highest selected
atom, read through the original joint atom/bond order. -/
theorem anchorSelectedOriginalChild_parent
    (selected : (selection ∩ M.segmentAtoms segment.firstEdge).Nonempty)
    (beforeLast : (Definition812OrderedCut.anchor
      (originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms selection)
      (originalSelectedIndices_nonempty hpath hacyclic segment hmax nonemptyAtoms selection selected)).val <
        (bondEdgesHighToLow segment).length) :
    hpath.bondOrientation.parentAtom
      (anchorSelectedOriginalChild hpath hacyclic segment hmax nonemptyAtoms selection
        selected beforeLast).val.val =
      (atomBondCountIndexEquiv hpath hacyclic segment hmax nonemptyAtoms
        (Definition812OrderedCut.anchor
          (originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms selection)
          (originalSelectedIndices_nonempty hpath hacyclic segment hmax nonemptyAtoms selection selected))).val := by
  let anchor := Definition812OrderedCut.anchor
    (originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms selection)
    (originalSelectedIndices_nonempty hpath hacyclic segment hmax nonemptyAtoms selection selected)
  let index : Fin (bondEdgesHighToLow segment).length := ⟨anchor.val, beforeLast⟩
  have same : index.castSucc = anchor := Fin.ext rfl
  change hpath.bondOrientation.parentAtom (bondIndexEquiv segment index).val =
    (atomBondCountIndexEquiv hpath hacyclic segment hmax nonemptyAtoms anchor).val
  rw [parentAtom_bondIndexEquiv_eq_atomBondCountIndexEquiv
    hpath hacyclic segment hmax nonemptyAtoms index, same]

/-- The highest selected index is the final index exactly when the LOCAL
actual selection is the singleton atom at that exact final coordinate.
This follows from finite minimum and the actual atom equivalence, not from
an assumed representative or an equality of cardinalities. -/
theorem originalAnchor_last_iff_local_singleton
    (selected : (selection ∩ M.segmentAtoms segment.firstEdge).Nonempty) :
    (Definition812OrderedCut.anchor
      (originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms selection)
      (originalSelectedIndices_nonempty hpath hacyclic segment hmax nonemptyAtoms selection selected)).val =
        (bondEdgesHighToLow segment).length ↔
      selection ∩ M.segmentAtoms segment.firstEdge =
        {(atomBondCountIndexEquiv hpath hacyclic segment hmax nonemptyAtoms
          (Fin.last (bondEdgesHighToLow segment).length)).val} := by
  classical
  let count := (bondEdgesHighToLow segment).length
  let atoms := atomBondCountIndexEquiv hpath hacyclic segment hmax nonemptyAtoms
  let indices := originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms selection
  let nonemptyIndices := originalSelectedIndices_nonempty
    hpath hacyclic segment hmax nonemptyAtoms selection selected
  let anchor := Definition812OrderedCut.anchor indices nonemptyIndices
  change anchor.val = count ↔
    selection ∩ M.segmentAtoms segment.firstEdge = {(atoms (Fin.last count)).val}
  have anchorSelected : (atoms anchor).val ∈ selection :=
    (mem_originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms selection anchor).mp
      (Definition812OrderedCut.anchor_mem indices nonemptyIndices)
  constructor
  · intro atLast
    have anchorEq : anchor = Fin.last count := Fin.ext atLast
    have lastSelected : (atoms (Fin.last count)).val ∈ selection := by
      simpa only [anchorEq] using anchorSelected
    ext atom
    rw [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨chosen, incident⟩
      let original : OriginalAtom segment := ⟨atom, incident⟩
      let index := atoms.symm original
      have indexSelected : index ∈ indices := by
        apply (mem_originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms selection index).mpr
        simpa only [index, atoms, Equiv.apply_symm_apply] using chosen
      have minimum := Definition812OrderedCut.anchor_le indices nonemptyIndices indexSelected
      have indexEq : index = Fin.last count := by
        apply Fin.ext
        have bound := index.isLt
        change index.val < count + 1 at bound
        change anchor.val ≤ index.val at minimum
        change index.val = count
        omega
      have originalValue := congrArg Subtype.val (atoms.apply_symm_apply original)
      change (atoms index).val = atom at originalValue
      rw [indexEq] at originalValue
      exact originalValue.symm
    · intro same
      rw [same]
      exact ⟨lastSelected, (atoms (Fin.last count)).property⟩
  · intro singleton
    have member : (atoms anchor).val ∈ selection ∩ M.segmentAtoms segment.firstEdge :=
      Finset.mem_inter.mpr ⟨anchorSelected, (atoms anchor).property⟩
    rw [singleton, Finset.mem_singleton] at member
    have anchorEq : anchor = Fin.last count := atoms.injective (Subtype.ext member)
    exact congrArg Fin.val anchorEq

/-- The final high-to-low atom coordinate is the first ACTUAL low-to-high
atom. The equality is read from reversal of the original list, so it also
handles inherited bottom ends without replacing the atom by `lowestAtoms`. -/
theorem atomBondCountIndexEquiv_last_of_lowOrder
    (first : M.Atom) (rest : List M.Atom)
    (lowOrder : segment.atomsLowToHigh = first :: rest) :
    (atomBondCountIndexEquiv hpath hacyclic segment hmax nonemptyAtoms
      (Fin.last (bondEdgesHighToLow segment).length)).val = first := by
  have total := length_atomsHighToLow_eq_bonds_add_one
    hpath hacyclic segment hmax nonemptyAtoms
  have lowLength : segment.atomsLowToHigh.length = (bondEdgesHighToLow segment).length + 1 := by
    simpa only [atomsHighToLow, List.length_reverse] using total
  have indexBound : (bondEdgesHighToLow segment).length < segment.atomsLowToHigh.reverse.length := by
    rw [List.length_reverse, lowLength]
    omega
  rw [atomBondCountIndexEquiv_val]
  change segment.atomsLowToHigh.reverse[(bondEdgesHighToLow segment).length]'indexBound = first
  rw [List.getElem_reverse]
  have position : segment.atomsLowToHigh.length - 1 - (bondEdgesHighToLow segment).length = 0 := by
    rw [lowLength]
    omega
  simp only [position]
  simp only [lowOrder, List.getElem_cons_zero]

/-- The last-anchor branch is exactly the original singleton-lowest branch
used by the proved incoming-bond construction. Other selected atoms outside
the original segment have no effect on this equivalence. -/
theorem originalAnchor_last_iff_local_first
    (selected : (selection ∩ M.segmentAtoms segment.firstEdge).Nonempty)
    (first : M.Atom) (rest : List M.Atom)
    (lowOrder : segment.atomsLowToHigh = first :: rest) :
    (Definition812OrderedCut.anchor
      (originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms selection)
      (originalSelectedIndices_nonempty hpath hacyclic segment hmax nonemptyAtoms selection selected)).val =
        (bondEdgesHighToLow segment).length ↔
      selection ∩ M.segmentAtoms segment.firstEdge = {first} := by
  rw [originalAnchor_last_iff_local_singleton
    hpath hacyclic segment hmax nonemptyAtoms selection selected,
    atomBondCountIndexEquiv_last_of_lowOrder
      hpath hacyclic segment hmax nonemptyAtoms first rest lowOrder]

/-- Every nonempty local selection has either an actual downward anchor
index or exactly the singleton-lowest local selection; neither branch is
introduced as an independent assumption package. -/
theorem originalAnchor_beforeLast_or_local_first
    (selected : (selection ∩ M.segmentAtoms segment.firstEdge).Nonempty)
    (first : M.Atom) (rest : List M.Atom)
    (lowOrder : segment.atomsLowToHigh = first :: rest) :
    (Definition812OrderedCut.anchor
      (originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms selection)
      (originalSelectedIndices_nonempty hpath hacyclic segment hmax nonemptyAtoms selection selected)).val <
        (bondEdgesHighToLow segment).length ∨
      selection ∩ M.segmentAtoms segment.firstEdge = {first} := by
  let anchor := Definition812OrderedCut.anchor
    (originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms selection)
    (originalSelectedIndices_nonempty hpath hacyclic segment hmax nonemptyAtoms selection selected)
  by_cases before : anchor.val < (bondEdgesHighToLow segment).length
  · exact Or.inl before
  · apply Or.inr
    apply (originalAnchor_last_iff_local_first
      hpath hacyclic segment hmax nonemptyAtoms selection selected first rest lowOrder).mp
    have bound := anchor.isLt
    change anchor.val = (bondEdgesHighToLow segment).length
    omega

end
end Boltzmann.Molecule.RawIncidence.OvSegment.SelectedDownBridge
