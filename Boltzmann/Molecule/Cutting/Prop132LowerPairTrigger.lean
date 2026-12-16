module

public import Boltzmann.Molecule.Cutting.Prop132PairRetention

/-!
# The actual lower degree and prescribed pair trigger

An intact upper crossing prevents a lower atom from having degree two.
An original M1 degree-three atom keeps an original fixed port; an M2
atom on a previously broken segment acquires one. Either source therefore
gives current degree exactly three, and the original pair rule must take
a 33A branch when the current upper degree is also three.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Current lower no-bottom geometry and an intact upper crossing force
degree at least three in either atom kind. -/
theorem p132_lower_crossing_degree_ge_three
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {U : M.proposition1217UD}
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noBottom : M.NoCBottomFixedEndIn U.state U.lower)
    {k x : M.Atom} (lower : k ∈ U.lower) (upper : x ∈ U.upper) {e : M.Edge}
    (intact : M.SegmentIntact U.state e) (kSegment : k ∈ M.segmentAtoms e) (xSegment : x ∈ M.segmentAtoms e) :
    3 ≤ M.degreeIn U.state k := by
  have bounded := M.opt1_two_le_degreeIn path acyclic regular top bottom
    (proposition1217_lower_subset_state U lower) lower noBottom
  have notTwo : M.degreeIn U.state k ≠ 2 := fun degree =>
    p132_lower_degreeTwo_not_mem_upper_segment path acyclic regular top bottom
      noReverse noBottom lower degree upper intact xSegment kSegment
  omega

/-- The original fixed port of an M1 atom survives every actual state
restriction. A still-intact upper crossing then gives current degree three. -/
theorem p132_lower_one_crossing_degree_three
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {source current : M.proposition1217UD} (subset : current.state ⊆ source.state)
    (lowerID : current.lower = source.lower ∩ current.state)
    (noReverse : ∀ a ∈ current.lower, ∀ b ∈ current.upper, ¬ M.Parent a b)
    (noBottom : M.NoCBottomFixedEndIn current.state current.lower)
    {k x : M.Atom} (original : k ∈ M.proposition132LowerOneConnections source)
    (upper : x ∈ current.upper) {e : M.Edge}
    (intact : M.SegmentIntact current.state e) (kSegment : k ∈ M.segmentAtoms e) (xSegment : x ∈ M.segmentAtoms e) :
    M.degreeIn current.state k = 3 := by
  classical
  have seed := (Finset.mem_filter.mp original).2
  have alive := intact kSegment
  have lower : k ∈ current.lower := by
    rw [lowerID]
    exact Finset.mem_inter.mpr ⟨seed.1, alive⟩
  have bounded := p132_lower_crossing_degree_ge_three path acyclic regular top bottom
    noReverse noBottom lower upper intact kSegment xSegment
  have originalTotal := M.degreeIn_add_card_fixedPortsIn top bottom source.state k
  have originalDegree := seed.2.1
  have fixedNonempty : (M.fixedPortsIn source.state k).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨r, member⟩ := fixedNonempty
  obtain ⟨owner, fixed⟩ := (M.mem_fixedPortsIn source.state k r).mp member
  have currentFixed := M.portForm_fixed_mono path regular subset (owner ▸ alive) fixed
  have currentBound := M.r106_degreeIn_le_three_of_fixedPortsIn_nonempty top bottom
    (show (M.fixedPortsIn current.state k).Nonempty from
      ⟨r, (M.mem_fixedPortsIn current.state k r).mpr ⟨owner, currentFixed⟩⟩)
  omega

/-- A prior broken original segment supplies the fixed-end upper bound;
a surviving upper crossing supplies the lower bound on that same atom. -/
theorem p132_lower_broken_crossing_degree_three
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {U : M.proposition1217UD}
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noBottom : M.NoCBottomFixedEndIn U.state U.lower)
    {k x : M.Atom} (lower : k ∈ U.lower) (upper : x ∈ U.upper) {e f : M.Edge}
    (broken : ¬ M.SegmentIntact U.state e) (onBroken : k ∈ M.segmentAtoms e)
    (intact : M.SegmentIntact U.state f) (kSegment : k ∈ M.segmentAtoms f) (xSegment : x ∈ M.segmentAtoms f) :
    M.degreeIn U.state k = 3 := by
  have bounded := p132_lower_crossing_degree_ge_three path acyclic regular top bottom
    noReverse noBottom lower upper intact kSegment xSegment
  obtain ⟨r, owner, same⟩ := (M.mem_segmentAtoms e k).mp onBroken
  have rBroken : ¬ M.SegmentIntact U.state (M.portEdge r) :=
    fun intactR => broken ((M.segmentIntact_congr U.state same).mpr intactR)
  have bound := M.degreeIn_le_three_of_broken path top bottom owner rBroken
  omega

/-- Once an original lower connection on the cut atom's intact segment
has current degree three, the prescribed cut cannot take its singleton
branch. Its actually chosen partner produces 33A. -/
theorem p132_upper_cut_pair_of_lower_three_crossing
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    {source current : M.proposition1217UD}
    (lowerID : current.lower = source.lower ∩ current.state)
    (noReverse : ∀ a ∈ current.lower, ∀ b ∈ current.upper, ¬ M.Parent a b)
    (noBottom : M.NoCBottomFixedEndIn current.state current.lower)
    {m k : M.Atom} (upper : m ∈ current.upper)
    (mThree : M.degreeIn current.state m = 3)
    (connection : k ∈ M.proposition132Connections source)
    (kThree : M.degreeIn current.state k = 3) {e : M.Edge}
    (intact : M.SegmentIntact current.state e) (mSegment : m ∈ M.segmentAtoms e) (kSegment : k ∈ M.segmentAtoms e)
    {B : Finset M.Atom} (cut : M.proposition132UpperCut source current.state m B) :
    M.PieceIsThirtyThreeA current.state B := by
  have member : k ∈ M.proposition132Connections source ∩ current.state :=
    Finset.mem_inter.mpr ⟨connection, intact kSegment⟩
  have lower := p132_connection_lower_of_retained lowerID member
  have different : m ≠ k := fun equal =>
    Finset.disjoint_left.mp current.disjoint_parts (equal ▸ upper) lower
  have parent : M.OvParentIn current.state m k :=
    (M.ovParentIn_or_of_common_segment path intact mSegment kSegment different).resolve_right
      (p1218_not_ovParentIn_lower_upper path noReverse lower upper)
  cases cut with
  | single noPair => exact False.elim (noPair ⟨mThree, k, member, kThree, Or.inr parent⟩)
  | pair mDegree selected kDegree adjacent =>
      have chosenLower := p132_connection_lower_of_retained lowerID selected
      have chosenParent := adjacent.resolve_left
        (p1218_not_ovParentIn_lower_upper path noReverse chosenLower upper)
      exact p1218_pieceIsThirtyThreeA_of_lower_ovParent path acyclic regular noTwo
        noBottom chosenLower mDegree kDegree chosenParent

end Boltzmann.Molecule.RawIncidence
