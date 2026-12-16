module

public import Boltzmann.Molecule.Cutting.Prop1218UpperLowerSegment

/-!
# MAINUD (3)(b): the actual upper/lower pair has the lower singleton effect

The source unique upper-to-lower segment shows that, once the selected
lower neighbour is removed, cutting the upper atom breaks no further
segment incident to a lower atom. Thus every surviving lower degree is
exactly its degree after the lower singleton alone. Monotonicity of actual
remaining bond paths transports the proved component single-loss geometry.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Removing one lower neighbour breaks every intact upper-to-lower
segment of this upper atom, directly from absence of source two-connections. -/
theorem p1218_upper_pair_no_remaining_lower_neighbour
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (noTwo : M.NoTwoOvSegments)
    {U : M.proposition1217UD}
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (none : M.proposition1218SourceUpperTwoConnections U = ∅)
    {p q : M.Atom} (hp : p ∈ U.upper) (hq : q ∈ U.lower)
    (near : M.proposition1218OvAdjacentIn U.state p q) :
    ∀ x ∈ U.lower, ¬ M.proposition1218OvAdjacentIn (U.state \ {q}) x p := by
  intro x hx adjacent
  obtain ⟨e, intact, hxe, hpe⟩ := p1218_boundary_ovAdjacent_segment adjacent
  obtain ⟨f, original, hpf, hqf⟩ := p1218_boundary_ovAdjacent_segment near
  have same := p1218_upper_lower_segment_unique path acyclic noTwo noReverse none
    hp hx hq (intact.mono Finset.sdiff_subset) original hpe hxe hpf hqf
  have hqe : q ∈ M.segmentAtoms e := (M.segmentAtoms_congr same).symm ▸ hqf
  exact (Finset.mem_sdiff.mp (intact hqe)).2 (Finset.mem_singleton_self q)

/-- The lower degrees after cutting the actual upper/lower pair equal
those after its lower singleton alone. This is an equality of actual
whole-state degrees, including intermediate O-atoms on the affected line. -/
theorem p1218_upper_pair_lower_degree_eq_single
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    {U : M.proposition1217UD}
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (none : M.proposition1218SourceUpperTwoConnections U = ∅)
    {p q : M.Atom} (hp : p ∈ U.upper) (hq : q ∈ U.lower)
    (near : M.proposition1218OvAdjacentIn U.state p q)
    {x : M.Atom} (hx : x ∈ U.lower \ {q}) :
    M.degreeIn (U.state \ {p, q}) x = M.degreeIn (U.state \ {q}) x := by
  classical
  have xp : x ≠ p := by
    intro equal
    exact Finset.disjoint_left.mp U.disjoint_parts (equal.symm ▸ hp) (Finset.mem_sdiff.mp hx).1
  have carrier : U.lower \ {q} ⊆ U.state \ {q} := by
    intro y hy
    exact Finset.mem_sdiff.mpr ⟨proposition1217_lower_subset_state U (Finset.mem_sdiff.mp hy).1,
      (Finset.mem_sdiff.mp hy).2⟩
  have alive : x ∈ (U.lower \ {q}) \ {p} := Finset.mem_sdiff.mpr ⟨hx, by simpa using xp⟩
  have outside : x ∉ M.proposition1218StageTwoOvBoundary (U.state \ {q}) (U.lower \ {q}) {p} := by
    intro boundary
    obtain ⟨_, y, singleton, adjacent⟩ :=
      (p1218_mem_stageTwoOvBoundary (U.state \ {q}) (U.lower \ {q}) {p} x).mp boundary
    exact p1218_upper_pair_no_remaining_lower_neighbour path acyclic noTwo noReverse none
      hp hq near x (Finset.mem_sdiff.mp hx).1 ((Finset.mem_singleton.mp singleton) ▸ adjacent)
  have law := p1218_boundary_degree_eq_of_not_mem path regular carrier alive outside
  have states : (U.state \ {q}) \ {p} = U.state \ {p, q} := by
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    tauto
  rwa [states] at law

/-- The legal upper/lower pair branch produces the geometric input to
lower normalization. Properness and the selected lower atom's degree
supply the singleton geometry; the actual source segment proves transport. -/
theorem p1218_upper_pair_lower_nearProper
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (proper : M.proposition1218StageThreeOvProper hbond U.state U.lower)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (none : M.proposition1218SourceUpperTwoConnections U = ∅)
    {p q : M.Atom} (hp : p ∈ U.upper) (hq : q ∈ U.lower)
    (near : M.proposition1218OvAdjacentIn U.state p q) (three : M.degreeIn U.state q = 3) :
    M.proposition1218LowerLayerNearProper hbond U.state (U.state \ {p, q}) (U.lower \ {q}) := by
  classical
  have single := p1218_lowerLayer_proper_single_nearProper path acyclic regular noTwo hbond U
    noReverse proper hq three
  have degrees {x : M.Atom} (hx : x ∈ U.lower \ {q}) :
      M.degreeIn (U.state \ {p, q}) x = M.degreeIn (U.state \ {q}) x :=
    p1218_upper_pair_lower_degree_eq_single path acyclic regular noTwo noReverse none hp hq near hx
  have subset : U.state \ {p, q} ⊆ U.state \ {q} := by
    intro x hx
    obtain ⟨member, outside⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨member, fun equal => outside (Finset.mem_insert_of_mem equal)⟩
  refine ⟨Finset.sdiff_subset, ?_, single.proper, ?_, ?_⟩
  · intro x hx
    obtain ⟨member, outside⟩ := Finset.mem_sdiff.mp hx
    refine Finset.mem_sdiff.mpr ⟨proposition1217_lower_subset_state U member, ?_⟩
    intro pair
    rcases Finset.mem_insert.mp pair with equal | atQ
    · exact Finset.disjoint_left.mp U.disjoint_parts (equal.symm ▸ hp) member
    · exact outside atQ
  · intro x hx
    rw [degrees hx]
    exact single.changes x hx
  · intro x y same xChanged yChanged
    have oldSame : M.PostCutSameComponentWithin (U.state \ {q}) (U.lower \ {q}) x y :=
      p1218_postCutSameComponentWithin_map (Finset.Subset.refl _)
        (fun _ _ _ _ adjacent => M.postCutBondAdjacent_mono subset adjacent) same
    apply single.separated x y oldSame
    · rwa [← degrees x.property]
    · rwa [← degrees y.property]

end Boltzmann.Molecule.RawIncidence
