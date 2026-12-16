module

public import Boltzmann.Molecule.Cutting.Prop1218MainudCompletePotential

/-!
# Actual surviving marks along an original UD crossing segment

The crossing segment is broken once the whole state is contained in lower.
Every surviving atom on that segment, including an intermediate O atom,
has exactly one newly fixed port: its original degree is four and its
actual current degree is three. Two original UD crossings cannot share any
such survivor, by its unique fixed port and original segment uniqueness.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

private theorem crossing_broken {U : M.proposition1217UD} {S : Finset M.Atom}
    (inside : S ⊆ U.lower) {e : M.Edge} (connection : M.proposition1217IsUDConnection U e) :
    ¬ M.SegmentIntact S e := by
  obtain ⟨_, a, upper, _, _, via⟩ := connection
  intro intact
  exact Finset.disjoint_left.mp U.disjoint_parts upper
    (inside (intact (p1218_endpoints_mem_segmentAtoms via).1))

/-- Every surviving atom of an original crossing segment is a genuinely
new degree-three mark, with original degree four and exactly one newly
fixed port. This includes intermediate serial O atoms, not just endpoints. -/
theorem p1218_mainud_surviving_crossing_segment_marks
    (path : M.LinePathWellFormed) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    {S : Finset M.Atom} (inside : S ⊆ U.lower)
    (proper : M.proposition1218StageThreeOvProper hbond S S)
    {e : M.Edge} (connection : M.proposition1217IsUDConnection U e)
    {q : M.Atom} (alive : q ∈ S) (onSegment : q ∈ M.segmentAtoms e) :
    M.degreeIn S q = 3 ∧ M.degreeIn U.state q = 4 ∧
      (M.newlyFixedPortsAt U.state S q).card = 1 := by
  have broken := crossing_broken inside connection
  have fixed := M.r106_fixedPortsIn_nonempty_of_segment_broken path broken onSegment
  have upper := M.r106_degreeIn_le_three_of_fixedPortsIn_nonempty top bottom fixed
  have degrees := proper.2.1 q alive
  have three : M.degreeIn S q = 3 := by omega
  have newFixed := M.r106_newlyFixedPortsAt_nonempty_of_segment_broken path regular
    connection.1 broken onSegment alive
  have positive := Finset.card_pos.mpr newFixed
  have law := M.degreeIn_add_card_newlyFixedPortsAt path regular
    (inside.trans (proposition1217_lower_subset_state U)) alive
  have total := M.degreeIn_add_card_fixedPortsIn top bottom U.state q
  exact ⟨three, by omega, by omega⟩

/-- Two distinct original UD crossing segments share no surviving atom
in a proper lower-only state. This keeps original edge identities when
choosing any surviving mark along the maximal segment. -/
theorem p1218_mainud_original_connections_through_survivor_unique
    (path : M.LinePathWellFormed) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {S : Finset M.Atom} (inside : S ⊆ U.lower)
    (proper : M.proposition1218StageThreeOvProper hbond S S)
    {e f : M.Edge} (first : M.proposition1217IsUDConnection U e)
    (last : M.proposition1217IsUDConnection U f)
    {q : M.Atom} (alive : q ∈ S)
    (onFirst : q ∈ M.segmentAtoms e) (onLast : q ∈ M.segmentAtoms f) : e = f := by
  have three := (p1218_mainud_surviving_crossing_segment_marks path regular top bottom
    inside proper first alive onFirst).1
  have total := M.degreeIn_add_card_fixedPortsIn top bottom S q
  have one : (M.fixedPortsIn S q).card ≤ 1 := by omega
  obtain ⟨p, ownerP, segmentP, fixedP⟩ := M.r106_exists_fixed_port_of_segment_broken path
    (crossing_broken inside first) onFirst
  obtain ⟨r, ownerR, segmentR, fixedR⟩ := M.r106_exists_fixed_port_of_segment_broken path
    (crossing_broken inside last) onLast
  have equal : p = r := Finset.card_le_one.mp one p
    ((M.mem_fixedPortsIn S q p).mpr ⟨ownerP, fixedP⟩) r
    ((M.mem_fixedPortsIn S q r).mpr ⟨ownerR, fixedR⟩)
  rw [equal] at segmentP
  exact p1218_udConnection_eq_of_sameMaximalOvSegment path noReverse first last
    (segmentP.trans (M.sameMaximalOvSegment_symm segmentR))

end Boltzmann.Molecule.RawIncidence
