module

public import Boltzmann.Molecule.Cutting.Section15Select2ProperPaths
public import Boltzmann.Molecule.Cutting.ToyPlusElementary

/-!
# Section 15: the actual degree effect of SELECT2

Locked source: arXiv:2408.07818v3, Proposition 15.8, printed page 183.
All degrees below are the existing port degrees on the actual surviving
cut state. Short-connection and short-excursion saturation imply that a
surviving atom loses at most one port. The source no-bottom-fixed-end and
no-degree-two assumptions, with all original degree-three atoms selected,
then imply Definition 11.3 properness. No properness premise is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The literal degree-three seed in Definition 15.7, measured before the
cut in the actual source state. -/
def section15DegreeThreeAtoms (M : RawIncidence) (A : Finset M.Atom) : Finset M.Atom :=
  A.filter (fun atom => M.degreeIn A atom = 3)

/-- A survivor has initial degree four: all initial threes were selected,
and no bottom fixed end and no degree two rule out the smaller degrees. -/
theorem section15_initial_degree_four (M : RawIncidence)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {A S : Finset M.Atom}
    (noBottom : M.NoCBottomFixedEndIn A A)
    (noTwo : ∀ atom ∈ A, M.degreeIn A atom ≠ 2)
    (seed : M.section15DegreeThreeAtoms A ⊆ S)
    {atom : M.Atom} (member : atom ∈ A \ S) : M.degreeIn A atom = 4 := by
  obtain ⟨inside, outside⟩ := Finset.mem_sdiff.mp member
  have lower := M.toy_two_le_degree_noBottom_at hC hbottom noBottom inside
  have upper := M.degreeIn_add_card_fixedPortsIn htop hbottom A atom
  have notTwo := noTwo atom inside
  have notThree : M.degreeIn A atom ≠ 3 := fun equal =>
    outside (seed (Finset.mem_filter.mpr ⟨inside, equal⟩))
  omega

/-- Terminal SELECT2 changes at most one port at each surviving atom.
The standard no-two-ov-segments condition bounds the multiplicity of the
unique selected neighbor; actual bond identities are not collapsed. -/
theorem section15Select2Terminal_newlyFixed_card_le_one (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (noParallel : M.NoTwoOvSegments)
    (A : Finset M.Atom) (family : M.Section15Select2Family)
    (terminal : M.Section15Select2Terminal orientation A family)
    (inside : M.section15Select2Support family ⊆ A)
    {atom : M.Atom} (member : atom ∈ A \ M.section15Select2Support family) :
    (M.newlyFixedPortsAt A (A \ M.section15Select2Support family) atom).card ≤ 1 := by
  by_cases empty : M.newlyFixedPortsAt A
      (A \ M.section15Select2Support family) atom = ∅
  · simp only [empty, Finset.card_empty, Nat.zero_le]
  obtain ⟨port, portMem⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  obtain ⟨selected, selectedMem, adjacent, _⟩ :=
    M.toy_newlyFixed_cut_neighbor path hC member portMem
  have subset : M.newlyFixedPortsAt A (A \ M.section15Select2Support family) atom ⊆
      M.newlyFixedPortsAt A (A.erase selected) atom := by
    intro p hp
    obtain ⟨other, otherMem, otherAdjacent, segment⟩ :=
      M.toy_newlyFixed_cut_neighbor path hC member hp
    have equal := M.section15Select2Terminal_cut_neighbor_unique orientation A family
      terminal inside selectedMem otherMem member adjacent otherAdjacent
    obtain ⟨atAtom, old, _⟩ := (M.mem_newlyFixedPortsAt _ _ _ _).mp hp
    exact (M.mem_newlyFixedPortsAt _ _ _ _).mpr ⟨atAtom, old,
      M.portForm_of_broken_cAtom
        (fun h => (Finset.mem_erase.mp (h (equal ▸ segment))).1 rfl) (hC _)⟩
  have distinct : atom ≠ selected := fun equal =>
    (Finset.mem_sdiff.mp member).2 (equal ▸ selectedMem)
  exact (Finset.card_le_card subset).trans
    (M.card_newlyFixedPortsAt_erase_le_one path acyclic noParallel distinct)

/-- Actual terminal survivors have degree three or four after cutting. -/
theorem section15Select2Terminal_degree_three_or_four (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (noParallel : M.NoTwoOvSegments)
    (A : Finset M.Atom) (family : M.Section15Select2Family)
    (terminal : M.Section15Select2Terminal orientation A family)
    (inside : M.section15Select2Support family ⊆ A)
    (noBottom : M.NoCBottomFixedEndIn A A)
    (noTwo : ∀ atom ∈ A, M.degreeIn A atom ≠ 2)
    (seed : M.section15DegreeThreeAtoms A ⊆ M.section15Select2Support family)
    {atom : M.Atom} (member : atom ∈ A \ M.section15Select2Support family) :
    M.degreeIn (A \ M.section15Select2Support family) atom = 3 ∨
      M.degreeIn (A \ M.section15Select2Support family) atom = 4 := by
  have initial := M.section15_initial_degree_four hC htop hbottom noBottom noTwo seed member
  have loss := M.section15Select2Terminal_newlyFixed_card_le_one orientation path acyclic
    hC noParallel A family terminal inside member
  have sum := M.degreeIn_add_card_newlyFixedPortsAt path
    (M.isRegular_of_isCMolecule hC) Finset.sdiff_subset member
  omega

/-- Every resulting degree-three atom is adjacent to a genuinely selected
atom, since its degree has decreased from four. -/
theorem section15Select2Terminal_three_has_cut_neighbor (M : RawIncidence)
    (path : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {A S : Finset M.Atom} (noBottom : M.NoCBottomFixedEndIn A A)
    (noTwo : ∀ atom ∈ A, M.degreeIn A atom ≠ 2)
    (seed : M.section15DegreeThreeAtoms A ⊆ S)
    {atom : M.Atom} (member : atom ∈ A \ S)
    (three : M.degreeIn (A \ S) atom = 3) :
    ∃ selected ∈ S, M.BondAdjacent selected atom := by
  have initial := M.section15_initial_degree_four hC htop hbottom noBottom noTwo seed member
  have sum := M.degreeIn_add_card_newlyFixedPortsAt path
    (M.isRegular_of_isCMolecule hC) Finset.sdiff_subset member
  have positive : 0 < (M.newlyFixedPortsAt A (A \ S) atom).card := by omega
  obtain ⟨port, portMem⟩ := Finset.card_pos.mp positive
  obtain ⟨selected, selectedMem, adjacent, _⟩ :=
    M.toy_newlyFixed_cut_neighbor path hC member portMem
  exact ⟨selected, selectedMem, adjacent⟩

/-- The properness half of Proposition 15.8 on the literal resulting cut
state. Saturation rules out both forbidden `{33}` and `{343}` patterns. -/
theorem section15Select2Terminal_proper (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (noParallel : M.NoTwoOvSegments)
    (A : Finset M.Atom) (family : M.Section15Select2Family)
    (terminal : M.Section15Select2Terminal orientation A family)
    (inside : M.section15Select2Support family ⊆ A)
    (noBottom : M.NoCBottomFixedEndIn A A)
    (noTwo : ∀ atom ∈ A, M.degreeIn A atom ≠ 2)
    (seed : M.section15DegreeThreeAtoms A ⊆ M.section15Select2Support family) :
    M.ToyProper (A \ M.section15Select2Support family)
      (A \ M.section15Select2Support family) := by
  refine ⟨?_, ?_, ?_⟩
  · intro atom member
    have degree := M.section15Select2Terminal_degree_three_or_four orientation path acyclic
      hC htop hbottom noParallel A family terminal inside noBottom noTwo seed member
    omega
  · intro left leftMem right rightMem adjacent degrees
    obtain ⟨first, firstMem, firstAdjacent⟩ :=
      M.section15Select2Terminal_three_has_cut_neighbor path hC htop hbottom
        noBottom noTwo seed leftMem degrees.1
    obtain ⟨last, lastMem, lastAdjacent⟩ :=
      M.section15Select2Terminal_three_has_cut_neighbor path hC htop hbottom
        noBottom noTwo seed rightMem degrees.2
    exact M.section15Select2Terminal_no_adjacent_boundary orientation acyclic A family
      terminal inside firstMem lastMem leftMem rightMem firstAdjacent adjacent lastAdjacent
  · intro left leftMem middle middleMem right rightMem distinct leftAdjacent rightAdjacent degrees
    obtain ⟨first, firstMem, firstAdjacent⟩ :=
      M.section15Select2Terminal_three_has_cut_neighbor path hC htop hbottom
        noBottom noTwo seed leftMem degrees.1
    obtain ⟨last, lastMem, lastAdjacent⟩ :=
      M.section15Select2Terminal_three_has_cut_neighbor path hC htop hbottom
        noBottom noTwo seed rightMem degrees.2.2
    exact M.section15Select2Terminal_no_distance_two_boundary orientation acyclic A family
      terminal inside firstMem lastMem leftMem middleMem rightMem distinct
      firstAdjacent leftAdjacent rightAdjacent lastAdjacent

end
end Boltzmann.Molecule.RawIncidence
