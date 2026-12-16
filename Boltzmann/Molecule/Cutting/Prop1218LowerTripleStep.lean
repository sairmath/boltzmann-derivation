module

public import Boltzmann.Molecule.Cutting.Prop1218LowerNearProperTriple
public import Boltzmann.Molecule.Cutting.Prop1218LowerPairRun

/-!
# The intermediate state of the distance-two triple repair

Pair priority excludes an ov-edge between the marked endpoints. Deleting
the first endpoint therefore leaves the other endpoint and its segment to
the center unchanged, while the center drops from four to three. The two
literal steps have shapes Three then 33, and no intermediate degree two.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Deleting an atom unrelated to one endpoint preserves the actual intact
ov-segment between the other two atoms, including all serial O witnesses. -/
theorem p1218_ovAdjacent_sdiff_singleton_of_unrelated
    (path : M.LinePathWellFormed) {S : Finset M.Atom} {a b n : M.Atom}
    (edge : M.proposition1218OvAdjacentIn S a b) (distinct : n ≠ b)
    (unrelated : ¬ M.proposition1218OvAdjacentIn S n b) :
    M.proposition1218OvAdjacentIn (S \ {n}) a b := by
  have keep {e : M.Edge} (intact : M.SegmentIntact S e) (member : b ∈ M.segmentAtoms e) :
      M.SegmentIntact (S \ {n}) e := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨intact hx, ?_⟩
    intro singleton
    have same : x = n := Finset.mem_singleton.mp singleton
    exact unrelated (M.ovParentIn_or_of_common_segment path intact (same ▸ hx) member distinct)
  rcases edge with forward | backward
  · obtain ⟨p, owner, side, intact, different, sees⟩ := forward
    exact Or.inl ⟨p, owner, side, keep intact (M.mem_segmentAtoms_of_seesAtom sees), different, sees⟩
  · obtain ⟨p, owner, side, intact, different, sees⟩ := backward
    exact Or.inr ⟨p, owner, side, keep intact (owner ▸ M.portAtom_mem_segmentAtoms p), different, sees⟩

/-- The literal singleton followed by the remaining pair is valid in its
actual intermediate whole state, with no degree-two intermediate survivor. -/
theorem p1218_lower_triple_intermediate
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} {R S : Finset M.Atom}
    (state : M.proposition1218LowerNearProper hbond R S)
    (noPair : ∀ x ∈ S, ∀ y ∈ S, M.degreeIn S x = 3 → M.degreeIn S y = 3 →
      M.proposition1218OvAdjacentIn S x y → x = y)
    {a b c : M.Atom} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (distinct : a ≠ c)
    (first : M.proposition1218OvAdjacentIn S a b)
    (last : M.proposition1218OvAdjacentIn S b c)
    (aThree : M.degreeIn S a = 3) (bFour : M.degreeIn S b = 4) (cThree : M.degreeIn S c = 3) :
    M.PieceIsThree S {a} ∧ M.PieceIsThirtyThree (S \ {a}) {b, c} ∧
      (∀ q ∈ S \ {a}, M.degreeIn (S \ {a}) q = 3 ∨ M.degreeIn (S \ {a}) q = 4) ∧
      M.proposition1218LowerNearProper hbond R (S \ {a, b, c}) := by
  classical
  have ba : b ≠ a := by intro equal; rw [equal] at bFour; omega
  have unrelated : ¬ M.proposition1218OvAdjacentIn S a c :=
    fun edge => distinct (noPair a ha c hc aThree cThree edge)
  have cAlive : c ∈ S \ {a} := Finset.mem_sdiff.mpr ⟨hc, by simpa using distinct.symm⟩
  have cOutside : c ∉ M.proposition1218StageTwoOvBoundary S S {a} := by
    intro boundary
    obtain ⟨_, x, singleton, near⟩ := (p1218_mem_stageTwoOvBoundary S S {a} c).mp boundary
    have equal : x = a := Finset.mem_singleton.mp singleton
    exact unrelated ((equal ▸ near).symm)
  have cDegree := p1218_boundary_degree_eq_of_not_mem path regular (Finset.Subset.refl S) cAlive cOutside
  have bDrop := M.degreeIn_erase_of_ovAdjacentIn path acyclic regular noTwo hb ba first.symm
  rw [← Finset.sdiff_singleton_eq_erase, bFour] at bDrop
  have bThree : M.degreeIn (S \ {a}) b = 3 := by omega
  have pair := p1218_pieceIsThirtyThree_of_ovAdjacent path regular
    (p1218_ovAdjacent_sdiff_singleton_of_unrelated path last distinct unrelated) bThree
    (cDegree.trans cThree)
  refine ⟨M.pieceIsThree_of_degreeIn_eq_three path regular aThree, pair, ?_,
    p1218_lower_nearProper_triple_cut path acyclic regular noTwo state noPair
      ha hb hc distinct first last aThree cThree⟩
  let U : M.proposition1217UD := ⟨S, ∅, S, Finset.empty_union S, Finset.disjoint_empty_left S⟩
  have noReverse : ∀ x ∈ U.lower, ∀ y ∈ U.upper, ¬ M.Parent x y := by
    intro _ _ y empty
    exact False.elim (Finset.notMem_empty y empty)
  have connected : ∀ x y : M.AtomIn ({a} : Finset M.Atom),
      M.proposition1218SameOvComponentWithin S {a} x y := by
    intro x y
    have equal : x = y := Subtype.ext ((Finset.mem_singleton.mp x.property).trans
      (Finset.mem_singleton.mp y.property).symm)
    subst y
    exact Relation.EqvGen.refl _
  intro q alive
  have law := p1218_boundary_degree_law path acyclic regular noTwo hbond (U := U)
    state.proper.1 noReverse (Finset.singleton_subset_iff.mpr ha)
    (Finset.singleton_nonempty a) connected alive
  change M.degreeIn (S \ {a}) q +
    (if q ∈ M.proposition1218StageTwoOvBoundary S S {a} then 1 else 0) = M.degreeIn S q at law
  by_cases boundary : q ∈ M.proposition1218StageTwoOvBoundary S S {a}
  · obtain ⟨_, x, singleton, near⟩ := (p1218_mem_stageTwoOvBoundary S S {a} q).mp boundary
    have qa : q ≠ a := fun equal => (Finset.mem_sdiff.mp alive).2 (by simp [equal])
    have edge : M.proposition1218OvAdjacentIn S q a := (Finset.mem_singleton.mp singleton) ▸ near
    have four : M.degreeIn S q = 4 := by
      rcases p1218_lower_nearProper_degrees state q (Finset.mem_sdiff.mp alive).1 with three | four
      · exact False.elim (qa (noPair q (Finset.mem_sdiff.mp alive).1 a ha three aThree edge))
      · exact four
    rw [ite_eq_left boundary, four] at law
    exact Or.inl (by omega)
  · rw [ite_eq_right boundary, Nat.add_zero] at law
    rw [law]
    exact p1218_lower_nearProper_degrees state q (Finset.mem_sdiff.mp alive).1

end Boltzmann.Molecule.RawIncidence
