module

public import Boltzmann.Molecule.Cutting.Prop1218StageThreeSelectHighest
public import Boltzmann.Molecule.Cutting.Prop1218StageThreeSelectSource
public import Boltzmann.Molecule.Cutting.Prop1218StageOneSource

/-!
# Original maximal-segment charge for the actual SELECT union

The crossing set consists of original maximal ov-segment classes which
are intact in the same current state and meet both the displayed cut set
and the upper carrier. Taking the image of the canonical segment label
counts each actual class once, even when several of its edges witness it.

A lower atom charges only the classes of its two top ports. For a connected
degree-three part, its actual highest atom meets every crossing segment;
the finite initial component family therefore costs at most twice its
actual restricted component count. The same SELECT output supplies its
added atoms, yielding the bound in Proposition 13.11(2). No capacity,
matching, chosen representative count or independent SELECT run is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Distinct original maximal segments, intact in U.state, which meet
both A and the actual upper carrier. -/
noncomputable def proposition1218StageThreeUpperCrossingSegments
    (M : RawIncidence) (U : M.proposition1217UD) (A : Finset M.Atom) :
    Finset M.MaximalOvSegment := by
  classical
  exact ((Finset.univ : Finset M.Edge).filter fun e =>
    M.SegmentIntact U.state e ∧
      ∃ a ∈ A, a ∈ M.segmentAtoms e ∧
        ∃ u ∈ U.upper, u ∈ M.segmentAtoms e).image M.maximalOvSegmentOf

/-- Every crossing segment through a lower atom has one of that atom's
two top-port labels, so any lower cut set costs at most twice its size. -/
theorem p1218_upperCrossingSegments_card_le
    (hpath : M.LinePathWellFormed) (hnoTwo : M.NoTwoOvSegments)
    (htop : M.AtomsHaveTwoTopPorts) {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {A : Finset M.Atom} (hA : A ⊆ U.lower) :
    (M.proposition1218StageThreeUpperCrossingSegments U A).card ≤ 2 * A.card := by
  classical
  let labels (a : M.Atom) :=
    (M.topPortsAt a).image fun p => M.maximalOvSegmentOf (M.portEdge p)
  have cover : M.proposition1218StageThreeUpperCrossingSegments U A ⊆
      A.biUnion labels := by
    intro segment member
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨_, intact, a, ha, aSegment, u, hu, uSegment⟩ := Finset.mem_filter.mp he
    obtain ⟨p, hp, sameEP, _, sees⟩ :=
      p1218_bottomPort_to_lower_of_common_segment hpath hnoTwo hno
        hu (hA ha) intact uSegment aSegment
    obtain ⟨q, atAtom, side, samePQ, _⟩ :=
      M.exists_top_port_of_seesAtom_bottom ((M.mem_bottomPortsAt u p).mp hp).2 sees
    have same : M.maximalOvSegmentOf (M.portEdge q) = M.maximalOvSegmentOf e :=
      Subtype.ext ((M.maximalOvSegmentEdges_eq_iff (M.portEdge q) e).mpr
        (M.sameMaximalOvSegment_symm (sameEP.trans samePQ)))
    exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr
      ⟨q, (M.mem_topPortsAt a q).mpr ⟨atAtom, side⟩, same⟩⟩
  calc
    (M.proposition1218StageThreeUpperCrossingSegments U A).card ≤
        (A.biUnion labels).card := Finset.card_le_card cover
    _ ≤ ∑ a ∈ A, (labels a).card := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ A, 2 := Finset.sum_le_sum fun a _ => by
      have bound : (labels a).card ≤ (M.topPortsAt a).card := Finset.card_image_le
      simpa only [M.card_topPortsAt htop a] using bound
    _ = 2 * A.card := by simp [Nat.mul_comm]

/-- The actual initial family partitions the degree-three set. Its real
highest atom covers each part's crossing segments, costing at most two
classes per actual restricted ov-component. -/
theorem p1218_degreeThree_upperCrossingSegments_card_le
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {Z : Finset M.Atom} (hZ : Z ⊆ U.lower)
    (noBottom : M.NoCBottomFixedEndIn U.state Z)
    (degree : ∀ a ∈ Z, M.degreeIn U.state a = 3) :
    (M.proposition1218StageThreeUpperCrossingSegments U Z).card ≤
      2 * M.proposition1218OvComponentNumber U.state Z := by
  classical
  let F := M.proposition1218StageThreeSelectInitialFamily U.state Z
  have family := p1218_selectInitialFamily_family (M := M) U.state Z Z
    (fun _ h => h)
  have union : F.biUnion id = Z := p1218_selectInitialFamily_union U.state Z
  have count : F.card = M.proposition1218OvComponentNumber U.state Z :=
    p1218_selectInitialFamily_card U.state Z
  have partBound (P : Finset M.Atom) (hP : P ∈ F) :
      (M.proposition1218StageThreeUpperCrossingSegments U P).card ≤ 2 := by
    have part := family.1 P hP
    have partNoBottom : M.NoCBottomFixedEndIn U.state P := by
      intro p hp kind side
      exact noBottom p (part.2.1 hp) kind side
    obtain ⟨n, _, highestCover⟩ := p1218_degreeThreeComponent_crossing_segment_highest
      hpath hacyclic hreg htop hbottom hnoTwo hno (part.2.1.trans hZ) part.1
      partNoBottom (fun a ha => degree a (part.2.1 ha)) part.2.2
    have cover : M.proposition1218StageThreeUpperCrossingSegments U P ⊆
        M.proposition1218StageThreeUpperCrossingSegments U {n.1} := by
      intro segment member
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp member
      obtain ⟨_, intact, a, ha, aSegment, u, hu, uSegment⟩ := Finset.mem_filter.mp he
      have nSegment := highestCover e intact ⟨u, hu, uSegment⟩ ⟨a, ha, aSegment⟩
      exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr
        ⟨Finset.mem_univ e, intact, n.1, Finset.mem_singleton_self _, nSegment,
          u, hu, uSegment⟩, rfl⟩
    have bound := p1218_upperCrossingSegments_card_le hpath hnoTwo htop hno
      (Finset.singleton_subset_iff.mpr (hZ (part.2.1 n.2)))
    have result := (Finset.card_le_card cover).trans bound
    simpa only [Finset.card_singleton, Nat.mul_one] using result
  have cover : M.proposition1218StageThreeUpperCrossingSegments U Z ⊆
      F.biUnion (M.proposition1218StageThreeUpperCrossingSegments U) := by
    intro segment member
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨_, intact, a, ha, aSegment, u, hu, uSegment⟩ := Finset.mem_filter.mp he
    have inUnion : a ∈ F.biUnion id := by
      rw [union]
      exact ha
    obtain ⟨P, hP, haP⟩ := Finset.mem_biUnion.mp inUnion
    exact Finset.mem_biUnion.mpr ⟨P, hP, Finset.mem_image.mpr
      ⟨e, Finset.mem_filter.mpr
        ⟨Finset.mem_univ e, intact, a, haP, aSegment, u, hu, uSegment⟩, rfl⟩⟩
  calc
    (M.proposition1218StageThreeUpperCrossingSegments U Z).card ≤
        (F.biUnion (M.proposition1218StageThreeUpperCrossingSegments U)).card :=
      Finset.card_le_card cover
    _ ≤ ∑ P ∈ F, (M.proposition1218StageThreeUpperCrossingSegments U P).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _P ∈ F, 2 := Finset.sum_le_sum partBound
    _ = 2 * F.card := by simp [Nat.mul_comm]
    _ = 2 * M.proposition1218OvComponentNumber U.state Z := by rw [count]

/-- Proposition 13.11(2) for the same produced SELECT union. The actual
degree-three components, original Y atoms and newly added atoms supply
the complete segment charge; no numerical loss premise is introduced. -/
theorem p1218_selectOutput_segment_bound
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    {Y : Finset M.Atom} {G : Finset (Finset M.Atom)} {n : ℕ}
    (output : M.proposition1218StageThreeSelectOutput U Y G n) :
    (M.proposition1218StageThreeUpperCrossingSegments U (G.biUnion id)).card ≤
      10 * (M.proposition1218OvComponentNumber U.state
        (M.proposition1218StageTwoZ U.state U.lower Y) + Y.card) := by
  classical
  let Z := M.proposition1218StageTwoZ U.state U.lower Y
  let A := Z ∪ (Y \ Z)
  let C := G.biUnion id
  let D := C \ (Z ∪ Y)
  obtain ⟨_, _, sameUnion, _, _, _, _, seeds, inside, _, _, added⟩ := output
  have sameA : A = Z ∪ Y := sameUnion
  have invariant := proposition1218StageOneInvariant_of_canonical canonical
  have hC : C ⊆ U.lower :=
    inside.trans (p1218_componentHull_subset U.state U.lower (Z ∪ Y))
  have seedUnion : Z ∪ Y ⊆ C := by
    rw [← sameA]
    exact seeds
  have hY : Y ⊆ U.lower := fun _ ha => hC (seedUnion (Finset.mem_union_right _ ha))
  have hZ : Z ⊆ U.lower := by
    intro a ha
    exact (Finset.mem_filter.mp (p1218_stageTwoZ_subset_degreeThree U.state U.lower Y ha)).1
  have zNoBottom : M.NoCBottomFixedEndIn U.state Z := by
    intro p hp kind side
    exact invariant.noBottom p (hZ hp) kind side
  have zDegree : ∀ a ∈ Z, M.degreeIn U.state a = 3 := by
    intro a ha
    exact (Finset.mem_filter.mp (p1218_stageTwoZ_subset_degreeThree U.state U.lower Y ha)).2
  have addedBound : D.card ≤
      3 * (M.proposition1218OvComponentNumber U.state Z + Y.card) := by
    change (C \ A).card ≤ _ at added
    rw [sameA] at added
    exact added
  have cover : M.proposition1218StageThreeUpperCrossingSegments U C ⊆
      (M.proposition1218StageThreeUpperCrossingSegments U Z ∪
        M.proposition1218StageThreeUpperCrossingSegments U Y) ∪
          M.proposition1218StageThreeUpperCrossingSegments U D := by
    intro segment member
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨_, intact, a, ha, aSegment, u, hu, uSegment⟩ := Finset.mem_filter.mp he
    have charge (B : Finset M.Atom) (haB : a ∈ B) :
        M.maximalOvSegmentOf e ∈ M.proposition1218StageThreeUpperCrossingSegments U B :=
      Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr
        ⟨Finset.mem_univ e, intact, a, haB, aSegment, u, hu, uSegment⟩, rfl⟩
    by_cases old : a ∈ Z ∪ Y
    · apply Finset.mem_union_left
      rcases Finset.mem_union.mp old with inZ | inY
      · exact Finset.mem_union_left _ (charge Z inZ)
      · exact Finset.mem_union_right _ (charge Y inY)
    · exact Finset.mem_union_right _ (charge D (Finset.mem_sdiff.mpr ⟨ha, old⟩))
  have zBound := p1218_degreeThree_upperCrossingSegments_card_le
    hpath hacyclic hreg htop hbottom hnoTwo invariant.noReverse hZ zNoBottom zDegree
  have yBound := p1218_upperCrossingSegments_card_le
    hpath hnoTwo htop invariant.noReverse hY
  have dBound : (M.proposition1218StageThreeUpperCrossingSegments U D).card ≤
      2 * D.card := p1218_upperCrossingSegments_card_le
    hpath hnoTwo htop invariant.noReverse (Finset.sdiff_subset.trans hC : D ⊆ U.lower)
  have total : (M.proposition1218StageThreeUpperCrossingSegments U C).card ≤
      (M.proposition1218StageThreeUpperCrossingSegments U Z).card +
        (M.proposition1218StageThreeUpperCrossingSegments U Y).card +
          (M.proposition1218StageThreeUpperCrossingSegments U D).card := by
    calc
      _ ≤ ((M.proposition1218StageThreeUpperCrossingSegments U Z ∪
          M.proposition1218StageThreeUpperCrossingSegments U Y) ∪
            M.proposition1218StageThreeUpperCrossingSegments U D).card :=
        Finset.card_le_card cover
      _ ≤ (M.proposition1218StageThreeUpperCrossingSegments U Z ∪
          M.proposition1218StageThreeUpperCrossingSegments U Y).card +
            (M.proposition1218StageThreeUpperCrossingSegments U D).card :=
        Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le _ _) _
  change (M.proposition1218StageThreeUpperCrossingSegments U C).card ≤
    10 * (M.proposition1218OvComponentNumber U.state Z + Y.card)
  omega

end Boltzmann.Molecule.RawIncidence
