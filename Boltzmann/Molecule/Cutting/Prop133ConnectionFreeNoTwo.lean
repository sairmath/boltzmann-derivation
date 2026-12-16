module

public import Boltzmann.Molecule.Cutting.Prop133UpperCutFixedPorts

/-!
# No degree-two atoms on original connection-free lower components

Apply the exact degree loss law to the actual whole-upper free cut. An
old degree-three atom becoming two would supply an original M1 in its
component; an old degree-four atom becoming two would itself be original
M2. Both contradict the source component selection.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- The actual lower carrier after cutting upper has no degree-two atom
in any original component containing no original M1 or M2 atom. -/
theorem p133_connection_free_lower_noTwo
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    (c : M.BondComponent U.lower)
    (absent : c ∉ M.proposition133ConnectionComponents U)
    {n : M.Atom} (member : n ∈ M.componentOfClass U.lower c) :
    M.degreeIn U.lower n ≠ 2 := by
  classical
  intro two
  have lower := M.componentOfClass_subset U.lower c member
  have law := M.degreeIn_add_card_newlyFixedPortsAt path regular
    (proposition1217_lower_subset_state U) lower
  have total := M.degreeIn_add_card_fixedPortsIn top bottom U.state n
  have notTwo := canonical.1.2.2.2.1 n lower
  have oldDegree : M.degreeIn U.state n = 3 ∨ M.degreeIn U.state n = 4 := by omega
  rcases oldDegree with three | four
  · have positive : 0 < (M.newlyFixedPortsAt U.state U.lower n).card := by omega
    obtain ⟨p, newly⟩ := Finset.card_pos.mp positive
    obtain ⟨intact, onSegment, x, upper, xSegment⟩ := p133_upper_cut_newly_fixed_witness newly
    exact p133_connection_free_no_three_crossing path acyclic canonical.1.2.2.2.2 c absent
      member three upper intact onSegment xSegment
  · have count : 2 ≤ (M.newlyFixedPortsAt U.state U.lower n).card := by omega
    have connection := p133_upper_cut_two_new_fixed_is_twoConnection path acyclic noTwo
      canonical.1.2.2.2.2 canonical.2.2 lower count
    exact absent (Finset.mem_filter.mpr ⟨Finset.mem_univ _, n,
      Finset.mem_inter.mpr ⟨member, Finset.mem_union_right _ connection⟩⟩)

/-- Every atom in such an original component has actual degree three or
four after upper is gone, in both C and O cases. -/
theorem p133_connection_free_lower_degrees
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    (c : M.BondComponent U.lower)
    (absent : c ∉ M.proposition133ConnectionComponents U)
    {n : M.Atom} (member : n ∈ M.componentOfClass U.lower c) :
    M.degreeIn U.lower n = 3 ∨ M.degreeIn U.lower n = 4 := by
  have lower := M.componentOfClass_subset U.lower c member
  have noBottom := p133_noBottom_lower_after_upper_cut path canonical.1.2.2.2.2 canonical.2.2
  have bounded := M.opt1_two_le_degreeIn path acyclic regular top bottom lower lower noBottom
  have notTwo := p133_connection_free_lower_noTwo path acyclic regular noTwo top bottom canonical c absent member
  have total := M.degreeIn_add_card_fixedPortsIn top bottom U.lower n
  omega

end Boltzmann.Molecule.RawIncidence
