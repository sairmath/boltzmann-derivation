module

public import Boltzmann.Molecule.Cutting.Prop1218StageThreeSelectProper
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoCycleClosure

/-!
# The first lower cut in Definition 13.12(8)

In a general C/O ov-proper state every neighbour of a marked atom has
degree four. The exact forest boundary law therefore shows that deleting
that atom leaves only degrees three and four. Its new marks are precisely
the old boundary, and each actual surviving component contains at most
one such new mark. These are source-derived local facts for Lemma 13.14.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Properness forces every distinct current ov-neighbour of a degree-three
atom to have degree four, for both C and O atoms. -/
theorem p1218_lower_proper_neighbour_four
    {hbond : M.BondOrientationWellFormed} {S L : Finset M.Atom}
    (proper : M.proposition1218StageThreeOvProper hbond S L)
    {n q : M.Atom} (member : n ∈ L) (three : M.degreeIn S n = 3)
    (alive : q ∈ L) (distinct : q ≠ n)
    (near : M.proposition1218OvAdjacentIn S q n) : M.degreeIn S q = 4 := by
  rcases proper.2.1 q alive with marked | four
  · exact False.elim (distinct (proper.2.2 q alive n member marked three
      (Or.inr (Or.inl near))))
  · exact four

/-- The entire original boundary of the singleton selected by (8) has
degree four; this is inferred from source properness. -/
theorem p1218_lower_proper_single_boundary_four
    {hbond : M.BondOrientationWellFormed} {S : Finset M.Atom}
    (proper : M.proposition1218StageThreeOvProper hbond S S)
    {n : M.Atom} (member : n ∈ S) (three : M.degreeIn S n = 3) :
    ∀ q ∈ M.proposition1218StageTwoOvBoundary S S {n}, M.degreeIn S q = 4 := by
  intro q boundary
  obtain ⟨alive, b, singleton, near⟩ := (p1218_mem_stageTwoOvBoundary S S {n} q).mp boundary
  have same : b = n := Finset.mem_singleton.mp singleton
  subst b
  exact p1218_lower_proper_neighbour_four proper member three
    (Finset.mem_sdiff.mp alive).1
    (fun equal => (Finset.mem_sdiff.mp alive).2 (Finset.mem_singleton.mpr equal)) near

/-- The actual degree-three singleton cut creates no degree-two atom.
Its exact new-mark set has at most one atom in each actual remaining
component; properness itself is restored by the subsequent (4)--(5) steps. -/
theorem p1218_lower_proper_single_cut
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {S : Finset M.Atom}
    (proper : M.proposition1218StageThreeOvProper hbond S S)
    {n : M.Atom} (member : n ∈ S) (three : M.degreeIn S n = 3) :
    let Q := M.proposition1218StageTwoOvBoundary S S {n}
    M.PieceIsThree S {n} ∧
      M.IsForestIn hbond (S \ {n}) ∧
      (∀ q ∈ S \ {n}, M.degreeIn (S \ {n}) q = 3 ∨ M.degreeIn (S \ {n}) q = 4) ∧
      M.proposition1218StageTwoDegreeThree (S \ {n}) (S \ {n}) =
        (M.proposition1218StageTwoDegreeThree S S \ {n}) ∪ Q ∧
      ∀ a ∈ S \ {n},
        (M.proposition1218StageTwoLowerComponent (S \ {n}) (S \ {n}) a ∩ Q).card ≤ 1 := by
  classical
  let Q := M.proposition1218StageTwoOvBoundary S S {n}
  let U : M.proposition1217UD := ⟨S, ∅, S, Finset.empty_union S, Finset.disjoint_empty_left S⟩
  have noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b := by
    intro _ _ b empty
    exact False.elim (Finset.notMem_empty b empty)
  have inside : ({n} : Finset M.Atom) ⊆ U.lower := Finset.singleton_subset_iff.mpr member
  have nonempty : ({n} : Finset M.Atom).Nonempty := Finset.singleton_nonempty n
  have connected : ∀ x y : M.AtomIn ({n} : Finset M.Atom),
      M.proposition1218SameOvComponentWithin U.state {n} x y := by
    intro x y
    have equal : x = y := Subtype.ext ((Finset.mem_singleton.mp x.property).trans
      (Finset.mem_singleton.mp y.property).symm)
    subst y
    exact Relation.EqvGen.refl _
  have boundaryFour := p1218_lower_proper_single_boundary_four proper member three
  refine ⟨M.pieceIsThree_of_degreeIn_eq_three path regular three,
    M.opt1_isForestIn_of_subset hbond Finset.sdiff_subset proper.1, ?_,
    p1218_boundary_degreeThree_eq_of_old_four path acyclic regular noTwo
      (U := U) proper.1 noReverse inside nonempty connected boundaryFour, ?_⟩
  · intro q alive
    have law := p1218_boundary_degree_law path acyclic regular noTwo hbond
      (U := U) proper.1 noReverse inside nonempty connected alive
    change M.degreeIn (S \ {n}) q + (if q ∈ Q then 1 else 0) = M.degreeIn S q at law
    by_cases boundary : q ∈ Q
    · have four := boundaryFour q boundary
      simp only [ite_eq_left boundary] at law
      exact Or.inl (by omega)
    · have original := proper.2.1 q (Finset.mem_sdiff.mp alive).1
      simp only [ite_eq_right boundary, Nat.add_zero] at law
      rw [law]
      exact original
  · intro a _
    by_cases empty : M.proposition1218StageTwoLowerComponent (S \ {n}) (S \ {n}) a ∩ Q = ∅
    · rw [empty, Finset.card_empty]
      exact Nat.zero_le _
    · obtain ⟨q, member⟩ := Finset.nonempty_iff_ne_empty.mpr empty
      obtain ⟨inComponent, boundary⟩ := Finset.mem_inter.mp member
      have same := p1218_lowerComponent_eq_of_mem inComponent
      have unique := p1218_boundaryComponent_boundary_eq_singleton path noTwo hbond
        (U := U) proper.1 noReverse inside nonempty connected boundary
      change M.proposition1218StageTwoLowerComponent (S \ {n}) (S \ {n}) q ∩ Q = {q} at unique
      rw [same] at unique
      rw [unique, Finset.card_singleton]

end Boltzmann.Molecule.RawIncidence
