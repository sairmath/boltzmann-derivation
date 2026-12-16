module

public import Boltzmann.Molecule.Cutting.Prop1218LowerNearProper

/-!
# The initial Four cut in a full lower component

A full actual component has degree four at every boundary neighbour of a
selected atom. The same exact singleton boundary law therefore creates
the single-loss reference geometry after cutting that Four atom. This is
the Stage 5 modification of Definition 13.12(8) for a full component.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- An original proper singleton cut with four-degree boundary constructs
the single-loss geometry, whether its selected atom is three or four. -/
theorem p1218_proper_single_nearProper_of_boundary_four
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {S : Finset M.Atom}
    (proper : M.proposition1218StageThreeOvProper hbond S S)
    {n : M.Atom} (member : n ∈ S)
    (boundaryFour : ∀ q ∈ M.proposition1218StageTwoOvBoundary S S {n}, M.degreeIn S q = 4) :
    M.proposition1218LowerNearProper hbond S (S \ {n}) := by
  classical
  let Q := M.proposition1218StageTwoOvBoundary S S {n}
  let U : M.proposition1217UD := ⟨S, ∅, S, Finset.empty_union S, Finset.disjoint_empty_left S⟩
  have noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b := by
    intro _ _ b empty
    exact False.elim (Finset.notMem_empty b empty)
  have inside : ({n} : Finset M.Atom) ⊆ S := Finset.singleton_subset_iff.mpr member
  have connected : ∀ x y : M.AtomIn ({n} : Finset M.Atom),
      M.proposition1218SameOvComponentWithin S {n} x y := by
    intro x y
    have equal : x = y := Subtype.ext ((Finset.mem_singleton.mp x.property).trans
      (Finset.mem_singleton.mp y.property).symm)
    subst y
    exact Relation.EqvGen.refl _
  have unchanged {q : M.Atom} (alive : q ∈ S \ {n}) (outside : q ∉ Q) :
      M.degreeIn (S \ {n}) q = M.degreeIn S q :=
    p1218_boundary_degree_eq_of_not_mem path regular (Finset.Subset.refl S) alive outside
  have changedBoundary {q : M.Atom} (alive : q ∈ S \ {n})
      (changed : M.degreeIn (S \ {n}) q ≠ M.degreeIn S q) : q ∈ Q := by
    by_contra outside
    exact changed (unchanged alive outside)
  refine ⟨Finset.sdiff_subset, p1218_ovProper_restrict_carrier proper Finset.sdiff_subset, ?_, ?_⟩
  · intro q alive
    by_cases boundary : q ∈ Q
    · have four := boundaryFour q boundary
      have law := p1218_boundary_degree_law path acyclic regular noTwo hbond
        (U := U) proper.1 noReverse inside (Finset.singleton_nonempty n) connected alive
      change M.degreeIn (S \ {n}) q + (if q ∈ Q then 1 else 0) = M.degreeIn S q at law
      rw [ite_eq_left boundary, four] at law
      exact Or.inr ⟨four, by omega⟩
    · exact Or.inl (unchanged alive boundary)
  · intro q r same qChanged rChanged
    have qBoundary := changedBoundary q.property qChanged
    have rBoundary := changedBoundary r.property rChanged
    have rComp := (p1218_mem_lowerComponent_iff q.property r.property).mpr
      (M.postCutSameComponentWithin_symm same)
    have equal := p1218_boundaryComponent_eq_imp_eq path noTwo hbond (U := U)
      proper.1 noReverse inside (Finset.singleton_nonempty n) connected rBoundary qBoundary
      (p1218_boundaryComponent_eq_of_mem rComp)
    exact Subtype.ext equal.symm

/-- A selected atom of a full actual component is a Four, and cutting it
constructs the same-reference geometry required by the actual repair. -/
theorem p1218_lower_full_single_nearProper
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {S : Finset M.Atom}
    (proper : M.proposition1218StageThreeOvProper hbond S S)
    {n : M.Atom} (member : n ∈ S)
    (full : M.r106IsFullIn S (M.proposition1218StageTwoLowerComponent S S n)) :
    M.PieceIsFour S {n} ∧ M.proposition1218LowerNearProper hbond S (S \ {n}) := by
  have degree : M.degreeIn S n = 4 := full n (p1218_lowerComponent_self member)
  refine ⟨M.pieceIsFour_of_degreeIn_eq_four path regular degree,
    p1218_proper_single_nearProper_of_boundary_four path acyclic regular noTwo hbond proper member ?_⟩
  let U : M.proposition1217UD := ⟨S, ∅, S, Finset.empty_union S, Finset.disjoint_empty_left S⟩
  have noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b := by
    intro _ _ b empty
    exact False.elim (Finset.notMem_empty b empty)
  intro q boundary
  obtain ⟨alive, b, singleton, near⟩ := (p1218_mem_stageTwoOvBoundary S S {n} q).mp boundary
  have equal : b = n := Finset.mem_singleton.mp singleton
  apply full
  exact p1218_component_ovNeighbour path (U := U) noReverse (Finset.Subset.refl S)
    (p1218_lowerComponent_self member) (Finset.mem_sdiff.mp alive).1 (equal ▸ near.symm)

end Boltzmann.Molecule.RawIncidence
