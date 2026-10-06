module

public import Boltzmann.Molecule.Cutting.Prop1218MainudCrossingMarks

/-!
# A retained original good crossing reaches an actual two-mark component

Retain all original lower atoms of one good crossing segment. If every
current component meeting that segment had only one degree-three mark,
their union would be closed under original surviving lower bonds. Every
atom of this union would originally have degree four, and it could meet
no different original UD connection. Both original reasons for goodness
would then be impossible. Intermediate serial O atoms are kept throughout.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- If the original lower part of a good crossing segment has survived,
that segment contains an actual degree-three mark in a current component
with at least two such marks. The representative may be any surviving
segment atom; it is not assumed to be the original bond endpoint. -/
theorem p1218_mainud_good_crossing_two_mark_exists
    (path : M.LinePathWellFormed) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (originalDegrees : ∀ a ∈ U.lower, 3 ≤ M.degreeIn U.state a)
    {S : Finset M.Atom} (inside : S ⊆ U.lower)
    (proper : M.proposition1218StageThreeOvProper hbond S S)
    {e : M.Edge} (good : M.proposition1217IsGoodUDConnection U e)
    (keep : M.segmentAtoms e ∩ U.lower ⊆ S) :
    (M.segmentAtoms e ∩ M.proposition1218StageTwoZ0 S S).Nonempty := by
  classical
  let E := M.segmentAtoms e ∩ S
  let Z := M.proposition1218StageTwoDegreeThree S S
  let H := M.proposition1218StageTwoComponentHull S S E
  have hS : S ⊆ U.state := inside.trans (proposition1217_lower_subset_state U)
  have hE : E ⊆ S := Finset.inter_subset_right
  have hH : H ⊆ S := p1218_componentHull_subset S S E
  have seeds : E ⊆ H := p1218_subset_componentHull hE
  have seedDegrees {r : M.Atom} (hr : r ∈ E) : M.degreeIn S r = 3 ∧ M.degreeIn U.state r = 4 := by
    have facts := p1218_mainud_surviving_crossing_segment_marks path regular top bottom
      inside proper good.1 (Finset.mem_inter.mp hr).2 (Finset.mem_inter.mp hr).1
    exact ⟨facts.1, facts.2.1⟩
  have brokenE : ¬ M.SegmentIntact S e := by
    obtain ⟨_, a, upper, _, _, via⟩ := good.1
    intro intact
    exact Finset.disjoint_left.mp U.disjoint_parts upper
      (inside (intact (p1218_endpoints_mem_segmentAtoms via).1))
  by_contra noMark
  have one {r : M.Atom} (hr : r ∈ E) :
      (M.proposition1218StageTwoLowerComponent S S r ∩ Z).card ≤ 1 := by
    by_contra larger
    have two : 2 ≤ (M.proposition1218StageTwoLowerComponent S S r ∩ Z).card := by omega
    have mark : r ∈ M.proposition1218StageTwoZ0 S S :=
      (p1218_mem_stageTwoZ0 S S r).mpr
        ⟨(p1218_mem_stageTwoDegreeThree S S r).mpr ⟨hE hr, (seedDegrees hr).1⟩, two⟩
    exact noMark ⟨r, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hr).1, mark⟩⟩
  have uniqueMark {r q : M.Atom} (hr : r ∈ E)
      (member : q ∈ M.proposition1218StageTwoLowerComponent S S r)
      (three : M.degreeIn S q = 3) : q = r := by
    apply Finset.card_le_one.mp (one hr) q
      (Finset.mem_inter.mpr ⟨member, (p1218_mem_stageTwoDegreeThree S S q).mpr
        ⟨p1218_lowerComponent_subset S S r member, three⟩⟩) r
      (Finset.mem_inter.mpr ⟨p1218_lowerComponent_self (hE hr),
        (p1218_mem_stageTwoDegreeThree S S r).mpr ⟨hE hr, (seedDegrees hr).1⟩⟩)
  have oldFull : M.r106IsFullIn U.state H := by
    intro q hq
    obtain ⟨r, hr, member⟩ := Finset.mem_biUnion.mp hq
    have alive := p1218_lowerComponent_subset S S r member
    rcases proper.2.1 q alive with three | four
    · exact (uniqueMark hr member three).symm ▸ (seedDegrees hr).2
    · have law := M.degreeIn_add_card_newlyFixedPortsAt path regular hS alive
      have total := M.degreeIn_add_card_fixedPortsIn top bottom U.state q
      omega
  have brokenSame {q : M.Atom} (hq : q ∈ H) {f : M.Edge}
      (broken : ¬ M.SegmentIntact S f) (onSegment : q ∈ M.segmentAtoms f) :
      M.SameMaximalOvSegment f e := by
    obtain ⟨r, hr, member⟩ := Finset.mem_biUnion.mp hq
    have alive := p1218_lowerComponent_subset S S r member
    have low := M.r106_degreeIn_le_three_of_fixedPortsIn_nonempty top bottom
      (M.r106_fixedPortsIn_nonempty_of_segment_broken path broken onSegment)
    have degrees := proper.2.1 q alive
    have three : M.degreeIn S q = 3 := by omega
    have equalAtom := uniqueMark hr member three
    have onE : q ∈ M.segmentAtoms e := equalAtom.symm ▸ (Finset.mem_inter.mp hr).1
    obtain ⟨p, ownerP, segmentP, fixedP⟩ :=
      M.r106_exists_fixed_port_of_segment_broken path broken onSegment
    obtain ⟨t, ownerT, segmentT, fixedT⟩ :=
      M.r106_exists_fixed_port_of_segment_broken path brokenE onE
    have total := M.degreeIn_add_card_fixedPortsIn top bottom S q
    have equalPort : p = t := Finset.card_le_one.mp (by omega : (M.fixedPortsIn S q).card ≤ 1)
      p ((M.mem_fixedPortsIn S q p).mpr ⟨ownerP, fixedP⟩)
      t ((M.mem_fixedPortsIn S q t).mpr ⟨ownerT, fixedT⟩)
    rw [equalPort] at segmentP
    exact segmentP.trans (M.sameMaximalOvSegment_symm segmentT)
  have closed {q b : M.Atom} (hq : q ∈ H) (lower : b ∈ U.lower)
      (adjacent : M.PostCutBondAdjacent U.state q b) : b ∈ H := by
    obtain ⟨f, _, via⟩ := adjacent
    have endpoints := p1218_endpoints_mem_segmentAtoms via
    by_cases intact : M.SegmentIntact S f
    · have alive := intact endpoints.2
      have related : M.PostCutSameComponentWithin S S ⟨b, alive⟩ ⟨q, hH hq⟩ :=
        M.postCutSameComponentWithin_rel _ _ (M.postCutBondAdjacent_symm ⟨f, intact, via⟩)
      exact p1218_lowerComponent_subset_componentHull hq
        ((p1218_mem_lowerComponent_iff (hH hq) alive).mpr related)
    · have same := brokenSame hq intact endpoints.1
      have onE : b ∈ M.segmentAtoms e := M.segmentAtoms_congr same ▸ endpoints.2
      exact seeds (Finset.mem_inter.mpr ⟨onE, keep (Finset.mem_inter.mpr ⟨onE, lower⟩)⟩)
  have saturated {a b : M.AtomIn U.lower}
      (same : M.PostCutSameComponentWithin U.state U.lower a b) : (a.val ∈ H ↔ b.val ∈ H) := by
    induction same with
    | rel a b adjacent =>
        exact ⟨fun ha => closed ha b.property adjacent,
          fun hb => closed hb a.property (M.postCutBondAdjacent_symm adjacent)⟩
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ first last => exact first.trans last
  have endpointInside {b : M.Atom} (endpoint : M.proposition1217LowerEndpoint U e b) : b ∈ H := by
    have onE := p1218_lowerEndpoint_mem_segmentAtoms endpoint
    exact seeds (Finset.mem_inter.mpr ⟨onE, keep (Finset.mem_inter.mpr ⟨onE, endpoint.1⟩)⟩)
  have postGood := proposition1218_postCutGoodUDConnection_of_good path top bottom originalDegrees good
  rcases postGood.2 with pair | marked
  · obtain ⟨f, distinct, connection, b, c, bEnd, cEnd, hb, hc, same⟩ := pair
    have cInside := (saturated same).mp (endpointInside bEnd)
    have alive := hH cInside
    have cThree := p1218_mainud_surviving_lower_endpoint_three path top bottom inside proper cEnd alive
    obtain ⟨r, hr, member⟩ := Finset.mem_biUnion.mp cInside
    have equalAtom : c = r := uniqueMark hr member cThree
    have onE : c ∈ M.segmentAtoms e := by
      rw [equalAtom]
      exact (Finset.mem_inter.mp hr).1
    exact distinct (p1218_mainud_original_connections_through_survivor_unique path regular top bottom
      noReverse inside proper connection good.1 alive (p1218_lowerEndpoint_mem_segmentAtoms cEnd) onE)
  · obtain ⟨b, endpoint, a, ⟨ha, hb, same⟩, three⟩ := marked
    have aInside := (saturated same).mpr (endpointInside endpoint)
    have four := oldFull a aInside
    omega

end Boltzmann.Molecule.RawIncidence
