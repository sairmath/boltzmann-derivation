module

public import Boltzmann.Molecule.Cutting.Prop132UpperBrokenLabels

/-!
# Exactly one original crossing label at an M1 atom

A lower degree-three atom cannot have two different intact upper-crossing
segments. Removing an upper witness of one segment would leave the other
intact while lowering that atom to degree two, contrary to actual lower
no-bottom retention. Thus the literal M1 source has exactly one label.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Two intact upper-crossing segments at a lower degree-three atom are
the same maximal segment. The proof uses an actual upper singleton and
its degree drop, and works for ordinary C/O atoms. -/
theorem p132_lower_three_crossing_segment_unique
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {U : M.proposition1217UD}
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noBottom : M.NoCBottomFixedEndIn U.state U.lower)
    {n x y : M.Atom} (lower : n ∈ U.lower) (degree : M.degreeIn U.state n = 3)
    (xUpper : x ∈ U.upper) (yUpper : y ∈ U.upper) {e f : M.Edge}
    (eIntact : M.SegmentIntact U.state e) (fIntact : M.SegmentIntact U.state f)
    (ne : n ∈ M.segmentAtoms e) (xe : x ∈ M.segmentAtoms e)
    (nf : n ∈ M.segmentAtoms f) (yf : y ∈ M.segmentAtoms f) : M.SameMaximalOvSegment e f := by
  classical
  by_contra differentSegments
  have different : n ≠ x := fun equal => Finset.disjoint_left.mp U.disjoint_parts (equal ▸ xUpper) lower
  have notOnF : x ∉ M.segmentAtoms f := fun xf =>
    differentSegments (noTwo n x different e f ne xe nf xf)
  have parent : M.OvParentIn U.state x n :=
    (M.ovParentIn_or_of_common_segment path eIntact xe ne different.symm).resolve_right
      (p1218_not_ovParentIn_lower_upper path noReverse lower xUpper)
  let V := U.afterFreeCut {x}
  have retained : M.SegmentIntact V.state f := by
    intro a onF
    exact Finset.mem_sdiff.mpr ⟨fIntact onF,
      fun singleton => notOnF ((Finset.mem_singleton.mp singleton) ▸ onF)⟩
  have nLower : n ∈ V.lower := Finset.mem_inter.mpr ⟨lower, retained nf⟩
  have yCurrent : y ∈ V.upper := Finset.mem_inter.mpr ⟨yUpper, retained yf⟩
  have vReverse : ∀ a ∈ V.lower, ∀ b ∈ V.upper, ¬ M.Parent a b :=
    fun a ha b hb => noReverse a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1
  have vBottom : M.NoCBottomFixedEndIn V.state V.lower := by
    change M.NoCBottomFixedEndIn (U.state \ {x}) (U.lower ∩ (U.state \ {x}))
    rw [p1218_inter_sdiff_singleton_eq_erase (proposition1217_lower_subset_state U)]
    simpa only [Finset.sdiff_singleton_eq_erase] using p1218_noBottom_erase_upper path noReverse noBottom xUpper
  have drop := M.degreeIn_erase_of_ovAdjacentIn path acyclic regular noTwo
    (proposition1217_lower_subset_state U lower) different (Or.inr parent)
  have two : M.degreeIn V.state n = 2 := by
    change M.degreeIn (U.state \ {x}) n = 2
    rw [Finset.sdiff_singleton_eq_erase]
    omega
  exact p132_lower_degreeTwo_not_mem_upper_segment path acyclic regular top bottom
    vReverse vBottom nLower two yCurrent retained yf nf

/-- A lower degree-three atom has at most one original crossing label. -/
theorem p132_lower_three_crossing_labels_card_le_one
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {U : M.proposition1217UD}
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noBottom : M.NoCBottomFixedEndIn U.state U.lower)
    {n : M.Atom} (lower : n ∈ U.lower) (degree : M.degreeIn U.state n = 3) :
    (M.proposition1218StageThreeUpperCrossingSegments U {n}).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨e, he, eLabel⟩ := Finset.mem_image.mp hi
  obtain ⟨f, hf, fLabel⟩ := Finset.mem_image.mp hj
  obtain ⟨_, eIntact, a, aSingle, ae, x, xUpper, xe⟩ := Finset.mem_filter.mp he
  obtain ⟨_, fIntact, b, bSingle, bf, y, yUpper, yf⟩ := Finset.mem_filter.mp hf
  obtain rfl := Finset.mem_singleton.mp aSingle
  obtain rfl := Finset.mem_singleton.mp bSingle
  have same := p132_lower_three_crossing_segment_unique path acyclic regular noTwo top bottom
    noReverse noBottom lower degree xUpper yUpper eIntact fIntact ae xe bf yf
  exact eLabel.symm.trans (((p1218_boundary_segmentOf_eq e f).mpr same).trans fLabel)

/-- The original M1 witness supplies its unique crossing label; the
uniqueness follows from actual degree-three source geometry. -/
theorem p132_lower_one_exact_one_label
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {U : M.proposition1217UD}
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noBottom : M.NoCBottomFixedEndIn U.state U.lower)
    {n : M.Atom} (member : n ∈ M.proposition132LowerOneConnections U) :
    ∃ label : M.MaximalOvSegment, M.proposition1218StageThreeUpperCrossingSegments U {n} = {label} := by
  classical
  obtain ⟨lower, degree, e, intact, ne, x, xUpper, xe, _⟩ := (Finset.mem_filter.mp member).2
  have bounded := p132_lower_three_crossing_labels_card_le_one path acyclic regular noTwo top bottom
    noReverse noBottom lower degree
  have nonempty : (M.proposition1218StageThreeUpperCrossingSegments U {n}).Nonempty :=
    ⟨M.maximalOvSegmentOf e, Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, intact, n, Finset.mem_singleton_self _, ne, x, xUpper, xe⟩, rfl⟩⟩
  have positive := Finset.card_pos.mpr nonempty
  exact Finset.card_eq_one.mp (by omega)

end Boltzmann.Molecule.RawIncidence
