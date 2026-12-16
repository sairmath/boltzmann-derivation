module

public import Boltzmann.Molecule.Cutting.Prop133ConnectionFreeSourceMarks
public import Boltzmann.Molecule.Cutting.Prop1218MainudGoodCrossing

/-!
# A genuine two-mark component after the whole upper cut

Use the original surviving-bond path argument on the hull of one good
crossing segment. If each actual component in that hull had only one
mark, every broken segment through the hull would be that same crossing
segment. The hull would be closed under source lower bonds and full in
the source, contradicting either reason why the crossing is good.
Degree control is proved only on the selected connection-free component;
no global lower no-two or SELECT separation premise is supplied.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Actual lower components stay in the original ambient lower component
of their anchor, in every displayed state. -/
theorem p133_actual_lower_component_subset_original
    {U : M.proposition1217UD} (c : M.BondComponent U.lower)
    {n : M.Atom} (member : n ∈ M.componentOfClass U.lower c) (S : Finset M.Atom) :
    M.proposition1218StageTwoLowerComponent S U.lower n ⊆ M.componentOfClass U.lower c := by
  obtain ⟨lower, original⟩ := (M.mem_componentOfClass U.lower c n).mp member
  intro k current
  have kLower := p1218_lowerComponent_subset S U.lower n current
  have same := (p1218_mem_lowerComponent_iff lower kLower).mp current
  have ambient := M.sameBondComponentWithin_of_postCutSameComponentWithin same
  have equal := (M.bondComponentMk_eq_iff U.lower _ _).mpr ambient
  exact (M.mem_componentOfClass U.lower c k).mpr ⟨kLower, equal.trans original⟩

/-- An actual original good crossing incident to a connection-free
component supplies a mark in an actual two-mark component after upper is
removed. No caller-supplied post-cut mark bound is used. -/
theorem p133_connection_free_good_crossing_actual_two_marks
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    (c : M.BondComponent U.lower) (absent : c ∉ M.proposition133ConnectionComponents U)
    {e : M.Edge} (good : M.proposition1217IsGoodUDConnection U e)
    {n : M.Atom} (endpoint : M.proposition1217LowerEndpoint U e n)
    (member : n ∈ M.componentOfClass U.lower c) :
    (M.componentOfClass U.lower c ∩ M.proposition1218StageTwoZ0 U.lower U.lower).Nonempty := by
  classical
  let E := M.segmentAtoms e ∩ U.lower
  let Z := M.proposition1218StageTwoDegreeThree U.lower U.lower
  let H := M.proposition1218StageTwoComponentHull U.lower U.lower E
  have hE : E ⊆ U.lower := Finset.inter_subset_right
  have originalE : E ⊆ M.componentOfClass U.lower c := by
    intro r hr
    exact p133_original_lower_component_same_segment path canonical.1.2.2.2.2 c member good.1.1
      (p1218_lowerEndpoint_mem_segmentAtoms endpoint) (Finset.mem_inter.mp hr).2
      (Finset.mem_inter.mp hr).1
  have hH : H ⊆ U.lower := p1218_componentHull_subset U.lower U.lower E
  have originalH : H ⊆ M.componentOfClass U.lower c := by
    intro q hq
    obtain ⟨r, hr, current⟩ := Finset.mem_biUnion.mp hq
    exact p133_actual_lower_component_subset_original c (originalE hr) U.lower current
  have seeds : E ⊆ H := p1218_subset_componentHull hE
  have degrees {q : M.Atom} (hq : q ∈ H) : M.degreeIn U.lower q = 3 ∨ M.degreeIn U.lower q = 4 :=
    p133_connection_free_lower_degrees path acyclic regular noTwo top bottom
      canonical c absent (originalH hq)
  have crossingBroken {f : M.Edge} (connection : M.proposition1217IsUDConnection U f) :
      ¬ M.SegmentIntact U.lower f := by
    obtain ⟨_, a, upper, _, _, via⟩ := connection
    intro intact
    exact Finset.disjoint_left.mp U.disjoint_parts upper
      (intact (p1218_endpoints_mem_segmentAtoms via).1)
  have brokenE := crossingBroken good.1
  have seedDegrees {r : M.Atom} (hr : r ∈ E) :
      M.degreeIn U.lower r = 3 ∧ M.degreeIn U.state r = 4 := by
    have fixed := M.r106_fixedPortsIn_nonempty_of_segment_broken path brokenE
      (Finset.mem_inter.mp hr).1
    have bounded := M.r106_degreeIn_le_three_of_fixedPortsIn_nonempty top bottom fixed
    have options := degrees (seeds hr)
    have positive := Finset.card_pos.mpr
      (M.r106_newlyFixedPortsAt_nonempty_of_segment_broken path regular good.1.1 brokenE
        (Finset.mem_inter.mp hr).1 (hE hr))
    have law := M.degreeIn_add_card_newlyFixedPortsAt path regular
      (proposition1217_lower_subset_state U) (hE hr)
    have total := M.degreeIn_add_card_fixedPortsIn top bottom U.state r
    exact ⟨by omega, by omega⟩
  by_contra noMark
  have one {r : M.Atom} (hr : r ∈ E) :
      (M.proposition1218StageTwoLowerComponent U.lower U.lower r ∩ Z).card ≤ 1 := by
    by_contra larger
    have two : 2 ≤ (M.proposition1218StageTwoLowerComponent U.lower U.lower r ∩ Z).card := by omega
    have mark : r ∈ M.proposition1218StageTwoZ0 U.lower U.lower :=
      (p1218_mem_stageTwoZ0 U.lower U.lower r).mpr
        ⟨(p1218_mem_stageTwoDegreeThree U.lower U.lower r).mpr ⟨hE hr, (seedDegrees hr).1⟩, two⟩
    exact noMark ⟨r, Finset.mem_inter.mpr ⟨originalE hr, mark⟩⟩
  have uniqueMark {r q : M.Atom} (hr : r ∈ E)
      (current : q ∈ M.proposition1218StageTwoLowerComponent U.lower U.lower r)
      (three : M.degreeIn U.lower q = 3) : q = r := by
    apply Finset.card_le_one.mp (one hr) q
      (Finset.mem_inter.mpr ⟨current, (p1218_mem_stageTwoDegreeThree U.lower U.lower q).mpr
        ⟨p1218_lowerComponent_subset U.lower U.lower r current, three⟩⟩) r
      (Finset.mem_inter.mpr ⟨p1218_lowerComponent_self (hE hr),
        (p1218_mem_stageTwoDegreeThree U.lower U.lower r).mpr ⟨hE hr, (seedDegrees hr).1⟩⟩)
  have oldFull : M.r106IsFullIn U.state H := by
    intro q hq
    obtain ⟨r, hr, current⟩ := Finset.mem_biUnion.mp hq
    rcases degrees hq with three | four
    · exact (uniqueMark hr current three).symm ▸ (seedDegrees hr).2
    · have law := M.degreeIn_add_card_newlyFixedPortsAt path regular
        (proposition1217_lower_subset_state U) (hH hq)
      have total := M.degreeIn_add_card_fixedPortsIn top bottom U.state q
      omega
  have brokenSame {q : M.Atom} (hq : q ∈ H) {f : M.Edge}
      (broken : ¬ M.SegmentIntact U.lower f) (onSegment : q ∈ M.segmentAtoms f) :
      M.SameMaximalOvSegment f e := by
    obtain ⟨r, hr, current⟩ := Finset.mem_biUnion.mp hq
    have low := M.r106_degreeIn_le_three_of_fixedPortsIn_nonempty top bottom
      (M.r106_fixedPortsIn_nonempty_of_segment_broken path broken onSegment)
    have options := degrees hq
    have three : M.degreeIn U.lower q = 3 := by omega
    have equalAtom := uniqueMark hr current three
    have onE : q ∈ M.segmentAtoms e := equalAtom.symm ▸ (Finset.mem_inter.mp hr).1
    obtain ⟨p, ownerP, segmentP, fixedP⟩ :=
      M.r106_exists_fixed_port_of_segment_broken path broken onSegment
    obtain ⟨t, ownerT, segmentT, fixedT⟩ :=
      M.r106_exists_fixed_port_of_segment_broken path brokenE onE
    have total := M.degreeIn_add_card_fixedPortsIn top bottom U.lower q
    have equalPort : p = t := Finset.card_le_one.mp
      (by omega : (M.fixedPortsIn U.lower q).card ≤ 1)
      p ((M.mem_fixedPortsIn U.lower q p).mpr ⟨ownerP, fixedP⟩)
      t ((M.mem_fixedPortsIn U.lower q t).mpr ⟨ownerT, fixedT⟩)
    rw [equalPort] at segmentP
    exact segmentP.trans (M.sameMaximalOvSegment_symm segmentT)
  have closed {q b : M.Atom} (hq : q ∈ H) (lower : b ∈ U.lower)
      (adjacent : M.PostCutBondAdjacent U.state q b) : b ∈ H := by
    obtain ⟨f, _, via⟩ := adjacent
    have endpoints := p1218_endpoints_mem_segmentAtoms via
    by_cases intact : M.SegmentIntact U.lower f
    · have related : M.PostCutSameComponentWithin U.lower U.lower ⟨b, lower⟩ ⟨q, hH hq⟩ :=
        M.postCutSameComponentWithin_rel _ _ (M.postCutBondAdjacent_symm ⟨f, intact, via⟩)
      exact p1218_lowerComponent_subset_componentHull hq
        ((p1218_mem_lowerComponent_iff (hH hq) lower).mpr related)
    · have same := brokenSame hq intact endpoints.1
      have onE : b ∈ M.segmentAtoms e := M.segmentAtoms_congr same ▸ endpoints.2
      exact seeds (Finset.mem_inter.mpr ⟨onE, lower⟩)
  have saturated {a b : M.AtomIn U.lower}
      (same : M.PostCutSameComponentWithin U.state U.lower a b) : (a.val ∈ H ↔ b.val ∈ H) := by
    induction same with
    | rel a b adjacent =>
        exact ⟨fun ha => closed ha b.property adjacent,
          fun hb => closed hb a.property (M.postCutBondAdjacent_symm adjacent)⟩
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ first last => exact first.trans last
  have endpointInside {b : M.Atom} (endB : M.proposition1217LowerEndpoint U e b) : b ∈ H :=
    seeds (Finset.mem_inter.mpr ⟨p1218_lowerEndpoint_mem_segmentAtoms endB, endB.1⟩)
  have originalDegrees : ∀ a ∈ U.lower, 3 ≤ M.degreeIn U.state a := fun _ ha =>
    proposition1218_lower_degree_three_le_of_canonical path acyclic regular top bottom canonical ha
  have postGood := proposition1218_postCutGoodUDConnection_of_good path top bottom originalDegrees good
  rcases postGood.2 with pair | marked
  · obtain ⟨f, distinct, connection, b, k, bEnd, kEnd, _, _, same⟩ := pair
    have kInside := (saturated same).mp (endpointInside bEnd)
    have sameSegment := brokenSame kInside (crossingBroken connection)
      (p1218_lowerEndpoint_mem_segmentAtoms kEnd)
    exact distinct (p1218_udConnection_eq_of_sameMaximalOvSegment path canonical.1.2.2.2.2
      connection good.1 sameSegment)
  · obtain ⟨b, endB, a, ⟨_, _, same⟩, three⟩ := marked
    have aInside := (saturated same).mpr (endpointInside endB)
    have four := oldFull a aInside
    omega

end Boltzmann.Molecule.RawIncidence
