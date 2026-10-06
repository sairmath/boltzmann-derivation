module

public import Boltzmann.Molecule.Cutting.DegThree
public import Boltzmann.Molecule.Cutting.Up
public import Boltzmann.Molecule.Cutting.Prop1218StageOneSource
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoOvComponents

/-!
# Highest atoms for the SELECT crossing-segment charge

The dual of Lemma 13.9, used in Proposition 13.11(2), supplies a highest
atom of each degree-three ov-component and carries every segment meeting
that component and the upper layer through this atom. The degree and
intactness conditions below are read in the same whole current state;
the displayed component contains every vertex of its ov paths.

The first result constructs directed reachability from a highest atom.
The second transports each specified intact maximal segment backwards
along that very path. Its upper atom, original edge and maximal-segment
identity are retained. Neither result asserts the full classification in
Lemma 13.9(ii), nor a separate uniqueness statement for the highest atom.
Serial O atoms are included through the existing degree-three port anatomy.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- A connected degree-three carrier with no C-bottom fixed end has a
highest atom from which every member is reached by actual current
ov-parent steps inside that same carrier. -/
theorem p1218_degreeThreeComponent_highest_reachable
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {S W : Finset M.Atom} (hW : W ⊆ S)
    (nonempty : W.Nonempty)
    (noBottom : M.NoCBottomFixedEndIn S W)
    (degree : ∀ a ∈ W, M.degreeIn S a = 3)
    (connected : ∀ x y : M.AtomIn W,
      M.proposition1218SameOvComponentWithin S W x y) :
    ∃ n : M.AtomIn W, M.IsHighestIn W n.1 ∧
      ∀ m : M.AtomIn W,
        Relation.ReflTransGen
          (fun x y : M.AtomIn W => M.OvParentIn S x.1 y.1) n m := by
  classical
  let R : M.AtomIn W → M.AtomIn W → Prop :=
    fun x y => M.OvParentIn S x.1 y.1
  have compareParents : ∀ {k x y : M.AtomIn W}, R x k → R y k →
      x = y ∨ R x y ∨ R y x := by
    intro k x y hx hy
    by_cases equal : x = y
    · exact Or.inl equal
    · have different : x.1 ≠ y.1 := fun same => equal (Subtype.ext same)
      obtain ⟨p, atom, side, intact, distinct, sees⟩ := hx
      have localNoBottom : M.atomKind k.1 = .C → ∀ q : M.Port,
          M.portAtom q = k.1 → M.portSide q = .bottom →
          M.portForm S q ≠ .nonemptyEnd .fixed := by
        intro kind q qAtom qSide
        exact noBottom q (by simpa only [qAtom] using k.2)
          (by simpa only [qAtom] using kind) qSide
      have ySegment : y.1 ∈ M.segmentAtoms (M.portEdge p) :=
        M.mem_segmentAtoms_of_two_ovParentIn hpath hreg htop hbottom
          (hW k.2) (degree k.1 k.2) localNoBottom atom side intact sees distinct hy
      have xSegment : x.1 ∈ M.segmentAtoms (M.portEdge p) := by
        rw [← atom]
        exact M.portAtom_mem_segmentAtoms p
      exact Or.inr
        (M.ovParentIn_or_of_common_segment hpath intact xSegment ySegment different)
  have liftParent : ∀ {a b : M.AtomIn W}, Relation.ReflTransGen R a b →
      ∀ {x : M.AtomIn W}, R x b → Relation.ReflTransGen R a x ∨ R x a := by
    intro a b chain
    induction chain with
    | refl =>
        intro x parent
        exact Or.inr parent
    | @tail b c prior step ih =>
        intro x parent
        rcases compareParents step parent with equal | forward | backward
        · exact Or.inl (equal ▸ prior)
        · exact Or.inl (prior.tail forward)
        · exact ih backward
  obtain ⟨anchor, highest⟩ := M.exists_isHighestIn hacyclic nonempty
  let n : M.AtomIn W := ⟨anchor, highest.1⟩
  have noParent : ∀ x : M.AtomIn W, ¬ R x n := by
    intro x parent
    exact highest.2 x.1 x.2
      (M.precedes_of_ovParent hpath (M.ovParent_of_ovParentIn parent))
  have closed : ∀ {x y : M.AtomIn W}, Relation.ReflTransGen R n x →
      M.proposition1218OvAdjacentIn S x.1 y.1 → Relation.ReflTransGen R n y := by
    intro x y path adjacent
    rcases adjacent with child | parent
    · exact path.tail child
    · rcases liftParent path parent with reached | above
      · exact reached
      · exact False.elim (noParent y above)
  have sameReachable : ∀ {x y : M.AtomIn W},
      M.proposition1218SameOvComponentWithin S W x y →
      (Relation.ReflTransGen R n x ↔ Relation.ReflTransGen R n y) := by
    intro x y path
    change Relation.EqvGen
      (fun a b : M.AtomIn W => M.proposition1218OvAdjacentIn S a.1 b.1) x y at path
    induction path with
    | rel x y adjacent =>
        exact ⟨fun reached => closed reached adjacent,
          fun reached => closed reached (proposition1218_ovAdjacentIn_symm adjacent)⟩
    | refl x => exact Iff.rfl
    | symm x y path ih => exact ih.symm
    | trans x y z first second ihFirst ihSecond => exact ihFirst.trans ihSecond
  refine ⟨n, highest, ?_⟩
  intro m
  exact (sameReachable (connected n m)).mp Relation.ReflTransGen.refl

/-- For a connected lower degree-three carrier, one constructed highest
atom lies on every specified intact maximal segment meeting both that
carrier and the upper layer. The segment is the original edge class e,
not a newly chosen crossing representative. -/
theorem p1218_degreeThreeComponent_crossing_segment_highest
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    (hnoTwo : M.NoTwoOvSegments)
    {U : M.proposition1217UD} {W : Finset M.Atom}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (hW : W ⊆ U.lower)
    (nonempty : W.Nonempty)
    (noBottom : M.NoCBottomFixedEndIn U.state W)
    (degree : ∀ a ∈ W, M.degreeIn U.state a = 3)
    (connected : ∀ x y : M.AtomIn W,
      M.proposition1218SameOvComponentWithin U.state W x y) :
    ∃ n : M.AtomIn W, M.IsHighestIn W n.1 ∧
      ∀ e : M.Edge, M.SegmentIntact U.state e →
        (∃ u ∈ U.upper, u ∈ M.segmentAtoms e) →
        (∃ m ∈ W, m ∈ M.segmentAtoms e) →
        n.1 ∈ M.segmentAtoms e := by
  classical
  obtain ⟨n, highest, reachable⟩ :=
    p1218_degreeThreeComponent_highest_reachable hpath hacyclic hreg htop hbottom
      (hW.trans (proposition1217_lower_subset_state U)) nonempty noBottom degree connected
  refine ⟨n, highest, ?_⟩
  intro e intact upperMember componentMember
  obtain ⟨u, hu, uSegment⟩ := upperMember
  obtain ⟨m, hm, mSegment⟩ := componentMember
  have pullStep : ∀ {x y : M.AtomIn W}, M.OvParentIn U.state x.1 y.1 →
      y.1 ∈ M.segmentAtoms e → x.1 ∈ M.segmentAtoms e := by
    intro x y parent ySegment
    obtain ⟨p, hp, same, portIntact, sees⟩ :=
      p1218_bottomPort_to_lower_of_common_segment hpath hnoTwo hno hu (hW y.2)
        intact uSegment ySegment
    obtain ⟨atom, side⟩ := (M.mem_bottomPortsAt u p).mp hp
    have different : y.1 ≠ u := by
      intro equal
      exact Finset.disjoint_left.mp U.disjoint_parts hu (equal ▸ hW y.2)
    have localNoBottom : M.atomKind y.1 = .C → ∀ q : M.Port,
        M.portAtom q = y.1 → M.portSide q = .bottom →
        M.portForm U.state q ≠ .nonemptyEnd .fixed := by
      intro kind q qAtom qSide
      exact noBottom q (by simpa only [qAtom] using y.2)
        (by simpa only [qAtom] using kind) qSide
    have onPort : x.1 ∈ M.segmentAtoms (M.portEdge p) :=
      M.mem_segmentAtoms_of_two_ovParentIn hpath hreg htop hbottom
        (proposition1217_lower_subset_state U (hW y.2)) (degree y.1 y.2)
        localNoBottom atom side portIntact sees different parent
    rw [M.segmentAtoms_congr same]
    exact onPort
  have pullPath : ∀ {x y : M.AtomIn W},
      Relation.ReflTransGen
        (fun a b : M.AtomIn W => M.OvParentIn U.state a.1 b.1) x y →
      y.1 ∈ M.segmentAtoms e → x.1 ∈ M.segmentAtoms e := by
    intro x y path
    induction path with
    | refl =>
        intro onSegment
        exact onSegment
    | @tail y z prior step ih =>
        intro onSegment
        exact ih (pullStep step onSegment)
  exact pullPath (reachable ⟨m, hm⟩) mSegment

end Boltzmann.Molecule.RawIncidence
