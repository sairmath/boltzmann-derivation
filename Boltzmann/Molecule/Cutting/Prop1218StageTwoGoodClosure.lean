module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoOvBoundary
public import Boltzmann.Molecule.Cutting.Option1Run

/-!
# The old marked-component closure in Proposition 13.7

The whole state `S`, the lower carrier `L`, and the chosen region `A` are
fixed at entry to one loop. Good components are components of the old
three-degree carrier, with every turning vertex restricted to that carrier.
They meet `A`, or contain an old mark ov-adjacent to `A`. The resulting set
`B` contains `A` and those old marks. Intermediate O atoms on the witnessing
intact segments need not belong to `B`; the full ov-boundary still includes
such atoms. This is the restricted-component reading used by the marked
chains in the proof on printed pages 157--158. The separate Definition 8.4
intermediate-vertex quantifier discrepancy is not silently identified with
this relation.

These lemmas describe the fixed source closure and its absorption by an
actual terminal state. They do not assert that arbitrary cutting executions
stay inside it. That direction needs the source forest and the full
boundary geometry, and is supplied separately. No forest, detached raw
incidence, current canonical decomposition, or numerical gain is assumed
or produced here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

attribute [local instance] Classical.propDecidable

/-- Old marks in or immediately ov-adjacent to the chosen region. -/
noncomputable def proposition1218StageTwoGoodSeed (M : RawIncidence)
    (S L A : Finset M.Atom) : Finset M.Atom :=
  M.proposition1218StageTwoDegreeThree S L ∩
    (A ∪ M.proposition1218StageTwoOvBoundary S L A)

/-- The union of old marked components that meet the actual seed set. -/
noncomputable def proposition1218StageTwoGoodHull (M : RawIncidence)
    (S L A : Finset M.Atom) : Finset M.Atom := by
  classical
  let G := M.proposition1218StageTwoDegreeThree S L
  exact G.filter fun q => ∃ hq : q ∈ G, ∃ g : M.AtomIn G,
    g.1 ∈ M.proposition1218StageTwoGoodSeed S L A ∧
      M.proposition1218SameOvComponentWithin S G ⟨q, hq⟩ g

/-- The fixed pre-single-component cut set in Proposition 13.7. -/
noncomputable def proposition1218StageTwoGoodClosure (M : RawIncidence)
    (S L A : Finset M.Atom) : Finset M.Atom :=
  A ∪ M.proposition1218StageTwoGoodHull S L A

/-- Seed membership states the literal good-component attachment condition. -/
theorem p1218_mem_goodSeed (S L A : Finset M.Atom) (q : M.Atom) :
    q ∈ M.proposition1218StageTwoGoodSeed S L A ↔
      q ∈ M.proposition1218StageTwoDegreeThree S L ∧
        (q ∈ A ∨ ∃ a ∈ A, M.proposition1218OvAdjacentIn S q a) := by
  classical
  constructor
  · intro member
    obtain ⟨mark, attachment⟩ := Finset.mem_inter.mp member
    refine ⟨mark, ?_⟩
    rcases Finset.mem_union.mp attachment with inside | boundary
    · exact Or.inl inside
    · exact Or.inr ((p1218_mem_stageTwoOvBoundary S L A q).mp boundary).2
  · rintro ⟨mark, attachment⟩
    refine Finset.mem_inter.mpr ⟨mark, ?_⟩
    by_cases inside : q ∈ A
    · exact Finset.mem_union_left _ inside
    · have adjacent := attachment.resolve_left inside
      exact Finset.mem_union_right _ ((p1218_mem_stageTwoOvBoundary S L A q).mpr
        ⟨Finset.mem_sdiff.mpr ⟨p1218_stageTwoDegreeThree_subset S L mark, inside⟩,
          adjacent⟩)

/-- The hull uses connectivity only through old three-degree turning atoms. -/
theorem p1218_mem_goodHull (S L A : Finset M.Atom) (q : M.Atom) :
    q ∈ M.proposition1218StageTwoGoodHull S L A ↔
      ∃ hq : q ∈ M.proposition1218StageTwoDegreeThree S L,
        ∃ g : M.AtomIn (M.proposition1218StageTwoDegreeThree S L),
          g.1 ∈ M.proposition1218StageTwoGoodSeed S L A ∧
            M.proposition1218SameOvComponentWithin S
              (M.proposition1218StageTwoDegreeThree S L) ⟨q, hq⟩ g := by
  classical
  constructor
  · intro member
    exact (Finset.mem_filter.mp member).2
  · rintro ⟨hq, g, seed, same⟩
    exact Finset.mem_filter.mpr ⟨hq, hq, g, seed, same⟩

/-- Expanded good-component quantifiers, with the attachment witnessed in
`A` and all component vertices restricted to the original marked set. -/
theorem p1218_mem_goodHull_iff_good (S L A : Finset M.Atom) (q : M.Atom) :
    q ∈ M.proposition1218StageTwoGoodHull S L A ↔
      ∃ hq : q ∈ M.proposition1218StageTwoDegreeThree S L,
        ∃ g : M.AtomIn (M.proposition1218StageTwoDegreeThree S L),
          M.proposition1218SameOvComponentWithin S
            (M.proposition1218StageTwoDegreeThree S L) ⟨q, hq⟩ g ∧
          (g.1 ∈ A ∨ ∃ a ∈ A, M.proposition1218OvAdjacentIn S g.1 a) := by
  rw [p1218_mem_goodHull]
  constructor
  · rintro ⟨hq, g, seed, same⟩
    exact ⟨hq, g, same, ((p1218_mem_goodSeed S L A g.1).mp seed).2⟩
  · rintro ⟨hq, g, same, attachment⟩
    exact ⟨hq, g, (p1218_mem_goodSeed S L A g.1).mpr ⟨g.2, attachment⟩, same⟩

/-- The region itself belongs to its closure. -/
theorem p1218_subset_goodClosure (S L A : Finset M.Atom) :
    A ⊆ M.proposition1218StageTwoGoodClosure S L A := by
  classical
  exact Finset.subset_union_left

/-- Every hull atom is an old mark. -/
theorem p1218_goodHull_subset (S L A : Finset M.Atom) :
    M.proposition1218StageTwoGoodHull S L A ⊆
      M.proposition1218StageTwoDegreeThree S L := by
  classical
  exact Finset.filter_subset _ _

/-- The closure remains in the displayed lower carrier. -/
theorem p1218_goodClosure_subset {S L A : Finset M.Atom} (hAL : A ⊆ L) :
    M.proposition1218StageTwoGoodClosure S L A ⊆ L := by
  classical
  intro q member
  rcases Finset.mem_union.mp member with inside | hull
  · exact hAL inside
  · exact p1218_stageTwoDegreeThree_subset S L (p1218_goodHull_subset S L A hull)

/-- A nonempty region has a nonempty closure. -/
theorem p1218_goodClosure_nonempty {S L A : Finset M.Atom} (hne : A.Nonempty) :
    (M.proposition1218StageTwoGoodClosure S L A).Nonempty := by
  obtain ⟨a, ha⟩ := hne
  exact ⟨a, p1218_subset_goodClosure S L A ha⟩

/-- Each seed belongs to the component that it seeds. -/
theorem p1218_goodSeed_subset_hull (S L A : Finset M.Atom) :
    M.proposition1218StageTwoGoodSeed S L A ⊆
      M.proposition1218StageTwoGoodHull S L A := by
  intro q seed
  have mark := ((p1218_mem_goodSeed S L A q).mp seed).1
  exact (p1218_mem_goodHull S L A q).mpr
    ⟨mark, ⟨q, mark⟩, seed, Relation.EqvGen.refl _⟩

/-- Moving within an old marked component preserves hull membership. -/
theorem p1218_goodHull_closed {S L A : Finset M.Atom}
    {x y : M.AtomIn (M.proposition1218StageTwoDegreeThree S L)}
    (hx : x.1 ∈ M.proposition1218StageTwoGoodHull S L A)
    (same : M.proposition1218SameOvComponentWithin S
      (M.proposition1218StageTwoDegreeThree S L) x y) :
    y.1 ∈ M.proposition1218StageTwoGoodHull S L A := by
  obtain ⟨_, g, seed, path⟩ := (p1218_mem_goodHull S L A x.1).mp hx
  exact (p1218_mem_goodHull S L A y.1).mpr
    ⟨y.2, g, seed, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ same) path⟩

/-- An old mark ov-adjacent to any closure atom already belongs to the closure. -/
theorem p1218_goodClosure_old_three_neighbour {S L A : Finset M.Atom}
    {q b : M.Atom} (mark : q ∈ M.proposition1218StageTwoDegreeThree S L)
    (hb : b ∈ M.proposition1218StageTwoGoodClosure S L A)
    (adjacent : M.proposition1218OvAdjacentIn S q b) :
    q ∈ M.proposition1218StageTwoGoodClosure S L A := by
  classical
  apply Finset.mem_union_right
  rcases Finset.mem_union.mp hb with inside | hull
  · exact p1218_goodSeed_subset_hull S L A
      ((p1218_mem_goodSeed S L A q).mpr ⟨mark, Or.inr ⟨b, inside, adjacent⟩⟩)
  · have bmark := p1218_goodHull_subset S L A hull
    exact p1218_goodHull_closed hull
      (Relation.EqvGen.rel ⟨b, bmark⟩ ⟨q, mark⟩
        (proposition1218_ovAdjacentIn_symm adjacent))

/-- Full boundary atoms of the closure cannot be old marks. -/
theorem p1218_goodClosure_boundary_not_three {S L A : Finset M.Atom} {q : M.Atom}
    (hq : q ∈ M.proposition1218StageTwoOvBoundary S L
      (M.proposition1218StageTwoGoodClosure S L A)) : M.degreeIn S q ≠ 3 := by
  classical
  obtain ⟨outside, b, hb, adjacent⟩ := (p1218_mem_stageTwoOvBoundary S L _ q).mp hq
  intro three
  exact (Finset.mem_sdiff.mp outside).2 (p1218_goodClosure_old_three_neighbour
    ((p1218_mem_stageTwoDegreeThree S L q).mpr ⟨(Finset.mem_sdiff.mp outside).1, three⟩)
    hb adjacent)

/-- Source no-bottom and completed degree-two cleanup supply the degree
bounds; consequently every closure boundary atom has old degree four. -/
theorem p1218_goodClosure_boundary_degree_four
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S L A : Finset M.Atom} (hLS : L ⊆ S)
    (noBottom : M.NoCBottomFixedEndIn S L)
    (terminal : ∀ a ∈ L, M.degreeIn S a ≠ 2) {q : M.Atom}
    (hq : q ∈ M.proposition1218StageTwoOvBoundary S L
      (M.proposition1218StageTwoGoodClosure S L A)) : M.degreeIn S q = 4 := by
  have lower := (Finset.mem_sdiff.mp (p1218_stageTwoOvBoundary_subset S L _ hq)).1
  have two := M.opt1_two_le_degreeIn hpath hacyclic hreg htop hbottom
    (hLS lower) lower noBottom
  have notTwo := terminal q lower
  have notThree := p1218_goodClosure_boundary_not_three hq
  have four := M.degreeIn_add_card_fixedPortsIn htop hbottom S q
  omega

/-- An old marked path lying in a good component lifts to the closure
without permitting any new turning vertices. -/
theorem p1218_goodHull_path {S L A : Finset M.Atom}
    {x y : M.AtomIn (M.proposition1218StageTwoDegreeThree S L)}
    (same : M.proposition1218SameOvComponentWithin S
      (M.proposition1218StageTwoDegreeThree S L) x y)
    (hx : x.1 ∈ M.proposition1218StageTwoGoodHull S L A)
    (hy : y.1 ∈ M.proposition1218StageTwoGoodHull S L A) :
    M.proposition1218SameOvComponentWithin S (M.proposition1218StageTwoGoodClosure S L A)
      ⟨x.1, Finset.mem_union_right A hx⟩ ⟨y.1, Finset.mem_union_right A hy⟩ := by
  classical
  revert hx hy
  induction same with
  | rel _ _ adjacent =>
      intro hx hy
      exact Relation.EqvGen.rel _ _ adjacent
  | refl _ =>
      intro hx hy
      exact Relation.EqvGen.refl _
  | symm _ _ _ ih =>
      intro hx hy
      exact Relation.EqvGen.symm _ _ (ih hy hx)
  | trans _ _ _ left _ ihLeft ihRight =>
      intro hx hz
      have hy := p1218_goodHull_closed hx left
      exact Relation.EqvGen.trans _ _ _ (ihLeft hx hy) (ihRight hy hz)

/-- Every closure atom is connected inside the closure to an actual region atom. -/
theorem p1218_goodClosure_path_to_region {S L A : Finset M.Atom} {q : M.Atom}
    (hq : q ∈ M.proposition1218StageTwoGoodClosure S L A) :
    ∃ a, ∃ ha : a ∈ A, M.proposition1218SameOvComponentWithin S
      (M.proposition1218StageTwoGoodClosure S L A)
      ⟨q, hq⟩ ⟨a, p1218_subset_goodClosure S L A ha⟩ := by
  classical
  rcases Finset.mem_union.mp hq with inside | hull
  · exact ⟨q, inside, Relation.EqvGen.refl _⟩
  · obtain ⟨_, g, seed, same⟩ := (p1218_mem_goodHull S L A q).mp hull
    have hgHull := p1218_goodSeed_subset_hull S L A seed
    have path := p1218_goodHull_path same hull hgHull
    rcases ((p1218_mem_goodSeed S L A g.1).mp seed).2 with inside | attached
    · exact ⟨g.1, inside, path⟩
    · obtain ⟨a, ha, adjacent⟩ := attached
      exact ⟨a, ha, Relation.EqvGen.trans _ _ _ path
        (Relation.EqvGen.rel _ _ adjacent)⟩

/-- Genuine bond connectivity implies restricted ov-connectivity on the
same carrier, since each surviving bond supplies an intact segment. -/
theorem p1218_postCutSameComponent_ovConnected
    (hpath : M.LinePathWellFormed) {S A : Finset M.Atom} {x y : M.AtomIn A}
    (same : M.PostCutSameComponentWithin S A x y) :
    M.proposition1218SameOvComponentWithin S A x y := by
  classical
  induction same with
  | rel x y adjacent =>
      by_cases equal : x.1 = y.1
      · have subtypeEqual : x = y := Subtype.ext equal
        rw [subtypeEqual]
        exact Relation.EqvGen.refl _
      · obtain ⟨e, intact, forward | backward⟩ := adjacent
        · have atoms := M.r106_mem_segmentAtoms_of_parentVia forward
          exact Relation.EqvGen.rel _ _
            (M.ovParentIn_or_of_common_segment hpath intact atoms.1 atoms.2 equal)
        · have atoms := M.r106_mem_segmentAtoms_of_parentVia backward
          exact Relation.EqvGen.rel _ _
            (M.ovParentIn_or_of_common_segment hpath intact atoms.2 atoms.1 equal)
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ihLeft ihRight => exact Relation.EqvGen.trans _ _ _ ihLeft ihRight

/-- A genuinely connected region makes its good closure ov-connected. -/
theorem p1218_goodClosure_connected
    (hpath : M.LinePathWellFormed) {S L A : Finset M.Atom}
    (connected : ∀ x y : M.AtomIn A, M.PostCutSameComponentWithin S A x y) :
    ∀ x y : M.AtomIn (M.proposition1218StageTwoGoodClosure S L A),
      M.proposition1218SameOvComponentWithin S
        (M.proposition1218StageTwoGoodClosure S L A) x y := by
  intro x y
  obtain ⟨a, ha, left⟩ := p1218_goodClosure_path_to_region x.2
  obtain ⟨b, hb, right⟩ := p1218_goodClosure_path_to_region y.2
  have middle := M.proposition1218_sameOvComponentWithin_mono S
    (p1218_subset_goodClosure S L A)
    (p1218_postCutSameComponent_ovConnected hpath (connected ⟨a, ha⟩ ⟨b, hb⟩))
  exact Relation.EqvGen.trans _ _ _ left
    (Relation.EqvGen.trans _ _ _ middle (Relation.EqvGen.symm _ _ right))

/-- Good closure stays in the old actual lower component containing `A`.
No-reverse is used only to expand intact lower ov-connections into actual
lower bond paths; whole maximal segments may extend into upper. -/
theorem p1218_goodClosure_subset_component
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ x ∈ U.lower, ∀ y ∈ U.upper, ¬ M.Parent x y)
    {A : Finset M.Atom} {n : M.Atom}
    (hAC : A ⊆ M.proposition1218StageTwoLowerComponent U.state U.lower n) :
    M.proposition1218StageTwoGoodClosure U.state U.lower A ⊆
      M.proposition1218StageTwoLowerComponent U.state U.lower n := by
  have hAL : A ⊆ U.lower := fun _ member =>
    p1218_lowerComponent_subset U.state U.lower n (hAC member)
  have hBL := p1218_goodClosure_subset (S := U.state) hAL
  have transport {x y : M.AtomIn
      (M.proposition1218StageTwoGoodClosure U.state U.lower A)}
      (same : M.proposition1218SameOvComponentWithin U.state
        (M.proposition1218StageTwoGoodClosure U.state U.lower A) x y) :
      (x.1 ∈ M.proposition1218StageTwoLowerComponent U.state U.lower n ↔
        y.1 ∈ M.proposition1218StageTwoLowerComponent U.state U.lower n) := by
    induction same with
    | rel x y adjacent =>
        exact ⟨fun hx => p1218_component_ovNeighbour hpath hno (fun _ h => h)
          hx (hBL y.2) adjacent,
          fun hy => p1218_component_ovNeighbour hpath hno (fun _ h => h)
            hy (hBL x.2) (proposition1218_ovAdjacentIn_symm adjacent)⟩
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ihLeft ihRight => exact ihLeft.trans ihRight
  intro q hq
  obtain ⟨a, ha, path⟩ := p1218_goodClosure_path_to_region hq
  exact (transport path).mpr (hAC ha)

/-- An old mark adjacent through an old intact segment to a removed atom
cannot survive a state with lower no-bottom and no degree-two atoms. -/
theorem p1218_old_three_removed_of_neighbour
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S T L : Finset M.Atom} (hTS : T ⊆ S)
    (noBottom : M.NoCBottomFixedEndIn T (L ∩ T))
    (terminal : ∀ a ∈ L ∩ T, M.degreeIn T a ≠ 2)
    {q r : M.Atom} (hqL : q ∈ L) (three : M.degreeIn S q = 3)
    (adjacent : M.proposition1218OvAdjacentIn S q r) (removed : r ∉ T) : q ∉ T := by
  classical
  intro hqT
  obtain ⟨e, intact, hqe, hre⟩ := p1218_boundary_ovAdjacent_segment adjacent
  have broken : ¬ M.SegmentIntact T e := fun after => removed (after hre)
  have newFixed := M.r106_newlyFixedPortsAt_nonempty_of_segment_broken
    hpath hreg intact broken hqe hqT
  have positive := Finset.card_pos.mpr newFixed
  have law := M.degreeIn_add_card_newlyFixedPortsAt hpath hreg hTS hqT
  have hqLT := Finset.mem_inter.mpr ⟨hqL, hqT⟩
  have two := M.opt1_two_le_degreeIn hpath hacyclic hreg htop hbottom hqT hqLT noBottom
  have notTwo := terminal q hqLT
  omega

/-- Removal propagates along old marked paths. Each edge uses the same old
whole state; only the terminal state is tested for survival. -/
theorem p1218_old_three_component_removed_iff
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S T L : Finset M.Atom} (hTS : T ⊆ S)
    (noBottom : M.NoCBottomFixedEndIn T (L ∩ T))
    (terminal : ∀ a ∈ L ∩ T, M.degreeIn T a ≠ 2)
    {x y : M.AtomIn (M.proposition1218StageTwoDegreeThree S L)}
    (same : M.proposition1218SameOvComponentWithin S
      (M.proposition1218StageTwoDegreeThree S L) x y) :
    (x.1 ∉ T ↔ y.1 ∉ T) := by
  induction same with
  | rel x y adjacent =>
      have hx := (p1218_mem_stageTwoDegreeThree S L x.1).mp x.2
      have hy := (p1218_mem_stageTwoDegreeThree S L y.1).mp y.2
      exact ⟨fun removed => p1218_old_three_removed_of_neighbour
        hpath hacyclic hreg htop hbottom hTS noBottom terminal hy.1 hy.2
          (proposition1218_ovAdjacentIn_symm adjacent) removed,
        fun removed => p1218_old_three_removed_of_neighbour
          hpath hacyclic hreg htop hbottom hTS noBottom terminal hx.1 hx.2 adjacent removed⟩
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ihLeft ihRight => exact ihLeft.trans ihRight

/-- Exhausting the original region and completing whole-lower degree-two
cleanup absorbs its entire fixed good closure. This is an inclusion in the
actual removed set, not a confinement claim about the execution. -/
theorem p1218_goodClosure_absorbed
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S L A T : Finset M.Atom} (hTS : T ⊆ S) (removed : A ∩ T = ∅)
    (noBottom : M.NoCBottomFixedEndIn T (L ∩ T))
    (terminal : ∀ a ∈ L ∩ T, M.degreeIn T a ≠ 2) :
    M.proposition1218StageTwoGoodClosure S L A ∩ T = ∅ := by
  classical
  have regionRemoved {a : M.Atom} (ha : a ∈ A) : a ∉ T := by
    intro haT
    have member := Finset.mem_inter.mpr ⟨ha, haT⟩
    rw [removed] at member
    exact Finset.notMem_empty a member
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q member
  obtain ⟨hq, hqT⟩ := Finset.mem_inter.mp member
  rcases Finset.mem_union.mp hq with inside | hull
  · exact regionRemoved inside hqT
  · obtain ⟨_, g, seed, same⟩ := (p1218_mem_goodHull S L A q).mp hull
    have gRemoved : g.1 ∉ T := by
      rcases ((p1218_mem_goodSeed S L A g.1).mp seed).2 with inside | attachment
      · exact regionRemoved inside
      · obtain ⟨a, ha, adjacent⟩ := attachment
        have old := (p1218_mem_stageTwoDegreeThree S L g.1).mp g.2
        exact p1218_old_three_removed_of_neighbour hpath hacyclic hreg htop hbottom
          hTS noBottom terminal old.1 old.2 adjacent (regionRemoved ha)
    exact ((p1218_old_three_component_removed_iff hpath hacyclic hreg htop hbottom
      hTS noBottom terminal same).mpr gRemoved) hqT

end Boltzmann.Molecule.RawIncidence
