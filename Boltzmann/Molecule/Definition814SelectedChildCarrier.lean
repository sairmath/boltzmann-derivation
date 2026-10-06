module

public import Boltzmann.Molecule.Cutting.OvSegmentFirstAtom
public import Boltzmann.Molecule.Definition814SelectedBondReindex

/-!
# Exact selected-atom and child-bond carriers in Proposition 8.14

The selected child bonds correspond to selected incident atoms EXCEPT the
first actual low-to-high atom, when that atom is selected. The image,
cardinality and empty-carrier criterion are derived from the actual bond
parent reader and the proved endpoint identity. No fictitious child bond
is assigned to that endpoint. The actual output-copy anchor remains separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OvSegment

noncomputable section

variable {M : RawIncidence}

/-- The actual selected child-bond image is precisely the selected part of
the actual parent image, with unchanged atom and bond identities. -/
theorem image_parent_selectedChildBonds
    (hpath : M.LinePathWellFormed) (segment : M.OvSegment)
    (selection : Finset M.Atom) :
    (selectedChildBonds hpath segment selection).image hpath.bondOrientation.parentAtom =
      selection ∩ parentAtoms hpath segment := by
  classical
  ext atom
  constructor
  · intro member
    obtain ⟨bond, childMember, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨inSegment, selected⟩ := (mem_selectedChildBonds hpath segment selection bond).mp childMember
    exact Finset.mem_inter.mpr ⟨selected,
      (mem_parentAtoms hpath segment _).mpr ⟨bond, inSegment, rfl⟩⟩
  · intro member
    obtain ⟨selected, parentMember⟩ := Finset.mem_inter.mp member
    obtain ⟨bond, inSegment, rfl⟩ := (mem_parentAtoms hpath segment atom).mp parentMember
    exact Finset.mem_image.mpr ⟨bond,
      (mem_selectedChildBonds hpath segment selection bond).mpr ⟨inSegment, selected⟩, rfl⟩

/-- All actual incident atoms except the first own exactly one child bond
inside this segment. -/
theorem parentAtoms_eq_erase_first_of_order
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (segment : M.OvSegment) (hmax : segment.IsMaximal)
    (first : M.Atom) (rest : List M.Atom)
    (order : segment.atomsLowToHigh = first :: rest) :
    parentAtoms hpath segment = M.segmentAtoms segment.firstEdge \ {first} := by
  classical
  have missing := atomsWithoutChildBond_eq_singleton_of_order hpath hacyclic segment hmax
    first rest order
  have subset := parentAtoms_subset_segmentAtoms hpath segment
  ext atom
  constructor
  · intro member
    refine Finset.mem_sdiff.mpr ⟨subset member, ?_⟩
    intro isFirst
    have inMissing : atom ∈ atomsWithoutChildBond hpath segment := by
      rw [missing]
      exact isFirst
    exact (Finset.mem_sdiff.mp inMissing).2 member
  · intro member
    obtain ⟨incident, notFirst⟩ := Finset.mem_sdiff.mp member
    by_contra absent
    have inMissing : atom ∈ atomsWithoutChildBond hpath segment :=
      Finset.mem_sdiff.mpr ⟨incident, absent⟩
    rw [missing] at inMissing
    exact notFirst inMissing

/-- The selected child-bond image removes exactly the true first-atom
exception, rather than silently requiring a child at every selected atom. -/
theorem image_parent_selectedChildBonds_of_order
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (segment : M.OvSegment) (hmax : segment.IsMaximal)
    (first : M.Atom) (rest : List M.Atom)
    (order : segment.atomsLowToHigh = first :: rest) (selection : Finset M.Atom) :
    (selectedChildBonds hpath segment selection).image hpath.bondOrientation.parentAtom =
      (selection ∩ M.segmentAtoms segment.firstEdge) \ {first} := by
  classical
  rw [image_parent_selectedChildBonds,
    parentAtoms_eq_erase_first_of_order hpath hacyclic segment hmax first rest order]
  ext atom
  simp only [Finset.mem_inter, Finset.mem_sdiff]
  tauto

/-- Parent injectivity preserves the exact selected child-bond count. -/
theorem card_image_parent_selectedChildBonds
    (hpath : M.LinePathWellFormed) (segment : M.OvSegment) (selection : Finset M.Atom) :
    ((selectedChildBonds hpath segment selection).image hpath.bondOrientation.parentAtom).card =
      (selectedChildBonds hpath segment selection).card := by
  classical
  apply Finset.card_image_of_injOn
  intro first firstMember second secondMember same
  have firstIn := ((mem_selectedChildBonds hpath segment selection first).mp firstMember).1
  have secondIn := ((mem_selectedChildBonds hpath segment selection second).mp secondMember).1
  have sameSubtype : (⟨first, firstIn⟩ : OriginalBond segment) = ⟨second, secondIn⟩ :=
    parentAtomOnSegment_injective hpath segment same
  exact congrArg Subtype.val sameSubtype

/-- Exact cardinality on the original carriers, valid also when no selected
child bond remains. -/
theorem card_selectedChildBonds_of_order
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (segment : M.OvSegment) (hmax : segment.IsMaximal)
    (first : M.Atom) (rest : List M.Atom)
    (order : segment.atomsLowToHigh = first :: rest) (selection : Finset M.Atom) :
    (selectedChildBonds hpath segment selection).card =
      ((selection ∩ M.segmentAtoms segment.firstEdge) \ {first}).card := by
  rw [← card_image_parent_selectedChildBonds,
    image_parent_selectedChildBonds_of_order hpath hacyclic segment hmax first rest order]

/-- Precisely the empty-or-singleton-first branch has no selected child bonds.
This supplies both directions rather than a one-sided obstruction. -/
theorem selectedChildBonds_empty_iff_of_order
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (segment : M.OvSegment) (hmax : segment.IsMaximal)
    (first : M.Atom) (rest : List M.Atom)
    (order : segment.atomsLowToHigh = first :: rest) (selection : Finset M.Atom) :
    selectedChildBonds hpath segment selection = ∅ ↔
      selection ∩ M.segmentAtoms segment.firstEdge ⊆ {first} := by
  classical
  rw [← Finset.image_eq_empty (f := hpath.bondOrientation.parentAtom),
    image_parent_selectedChildBonds_of_order hpath hacyclic segment hmax first rest order,
    Finset.sdiff_eq_empty_iff_subset]

/-- The true child-bond selection as a finite subset of the SAME original
segment-bond subtype used by the normalized chain/star theorem. -/
def selectedOriginalChildBonds (hpath : M.LinePathWellFormed) (segment : M.OvSegment)
    (selection : Finset M.Atom) : Finset (OriginalBond segment) := by
  classical
  exact Finset.univ.filter fun bond => parentAtomOnSegment hpath segment bond ∈ selection

/-- No bond identity is changed by passing to the intrinsic segment subtype. -/
theorem image_selectedOriginalChildBonds
    (hpath : M.LinePathWellFormed) (segment : M.OvSegment) (selection : Finset M.Atom) :
    (selectedOriginalChildBonds hpath segment selection).image Subtype.val =
      selectedChildBonds hpath segment selection := by
  classical
  ext bond
  simp only [selectedOriginalChildBonds, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, mem_selectedChildBonds, parentAtomOnSegment]
  constructor
  · rintro ⟨original, selected, rfl⟩
    exact ⟨original.property, selected⟩
  · rintro ⟨member, selected⟩
    exact ⟨⟨bond, member⟩, selected, rfl⟩

/-- Nonemptiness for the chain/star consumer is derived from the actual atom
selection, with exactly the proved singleton exception excluded. -/
theorem selectedOriginalChildBonds_nonempty_of_order
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (segment : M.OvSegment) (hmax : segment.IsMaximal)
    (first : M.Atom) (rest : List M.Atom)
    (order : segment.atomsLowToHigh = first :: rest) (selection : Finset M.Atom)
    (notOnlyFirst : ¬ selection ∩ M.segmentAtoms segment.firstEdge ⊆ {first}) :
    (selectedOriginalChildBonds hpath segment selection).Nonempty := by
  classical
  apply Finset.nonempty_iff_ne_empty.mpr
  intro empty
  have emptyChildren : selectedChildBonds hpath segment selection = ∅ := by
    rw [← image_selectedOriginalChildBonds, empty]
    simp only [Finset.image_empty]
  exact notOnlyFirst ((selectedChildBonds_empty_iff_of_order hpath hacyclic segment hmax
    first rest order selection).mp emptyChildren)

/-- The normalized local identity now consumes the ACTUAL selected child
bonds, with their nonemptiness proved from the original atom selection.
The singleton-first branch and actual cut-output assignments remain separate. -/
theorem selectedAnchorMeasure_eq_originalChain_of_atom_selection
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (segment : M.OvSegment) (hmax : segment.IsMaximal)
    (first : M.Atom) (rest : List M.Atom)
    (order : segment.atomsLowToHigh = first :: rest) (selection : Finset M.Atom)
    (notOnlyFirst : ¬ selection ∩ M.segmentAtoms segment.firstEdge ⊆ {first})
    (d n : ℕ) (lengthEq : (bondEdgesHighToLow segment).length = n + 1) :
    let selected := selectedOriginalChildBonds hpath segment selection
    let nonempty := selectedOriginalChildBonds_nonempty_of_order hpath hacyclic segment hmax
      first rest order selection notOnlyFirst
    selectedAnchorMeasureOnOriginalBonds segment d selected nonempty =
      definition814ChainMeasureOnCarrier (d := d) (chainBondIndexEquiv segment n lengthEq) := by
  dsimp only
  exact selectedAnchorMeasureOnOriginalBonds_eq_originalChain segment d n lengthEq _ _

end
end Boltzmann.Molecule.RawIncidence.OvSegment
