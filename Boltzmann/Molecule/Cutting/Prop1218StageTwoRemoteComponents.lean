module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoBoundaryCharge
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoNextAnchor

/-!
# Protection of an actual component behind an intact attachment segment

The component is the ordinary lower component after the hypothetical
free cut of the fixed original region A. Until that component is touched,
an intact attachment segment prevents any change of its whole-state
degrees. Upper atoms are retained; all other cuts may occur elsewhere.

Every current ov-adjacency from this component to A uses its unique
boundary anchor and its original attachment segment. These are geometric
statements, not a bound on how many remote segments one pair can touch.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- A segment still intact after removing A connects its lower atoms
inside the same actual remaining component. -/
theorem p1218_remoteComponent_mem_of_intact_after_region
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {A : Finset M.Atom} {q r b : M.Atom} {e : M.Edge}
    (intact : M.SegmentIntact (U.state \ A) e)
    (hr : r ∈ M.proposition1218StageTwoBoundaryComponent U.state U.lower A q)
    (rSegment : r ∈ M.segmentAtoms e) (hb : b ∈ U.lower \ A)
    (bSegment : b ∈ M.segmentAtoms e) :
    b ∈ M.proposition1218StageTwoBoundaryComponent U.state U.lower A q := by
  let V := U.restrictTo (U.state \ A) Finset.sdiff_subset
  have lower : V.lower = U.lower \ A := by
    change U.lower ∩ (U.state \ A) = U.lower \ A
    ext a
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · exact fun member => ⟨member.1, member.2.2⟩
    · exact fun member =>
        ⟨member.1, proposition1217_lower_subset_state U member.1, member.2⟩
  have hrV : r ∈ M.proposition1218StageTwoLowerComponent V.state V.lower q := by
    change r ∈ M.proposition1218StageTwoLowerComponent (U.state \ A) V.lower q
    rw [lower]
    exact hr
  have hbV : b ∈ V.lower := lower.symm ▸ hb
  have result := p1218_component_same_intact_segment hpath
    (p1218_noReverse_restrictTo (T := U.state \ A) Finset.sdiff_subset hno)
    intact hrV rSegment hbV bSegment
  change b ∈ M.proposition1218StageTwoLowerComponent (U.state \ A) V.lower q at result
  rw [lower] at result
  exact result

/-- Any current ov-neighbour of A inside this component is its original
full-boundary anchor. Only current-to-original adjacency is transported. -/
theorem p1218_remoteComponent_adjacent_eq_anchor
    (hpath : M.LinePathWellFormed) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {U : M.proposition1217UD}
    {A : Finset M.Atom} (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (hA : A ⊆ U.lower) (nonempty : A.Nonempty)
    (connected : ∀ x y : M.AtomIn A,
      M.proposition1218SameOvComponentWithin U.state A x y)
    {q : M.Atom} (hq : q ∈ M.proposition1218StageTwoOvBoundary U.state U.lower A)
    {T : Finset M.Atom} (subset : T ⊆ U.state) {r a : M.Atom}
    (hr : r ∈ M.proposition1218StageTwoBoundaryComponent U.state U.lower A q)
    (ha : a ∈ A) (adjacent : M.OvParentIn T r a ∨ M.OvParentIn T a r) : r = q := by
  have oldAdjacent : M.proposition1218OvAdjacentIn U.state r a := by
    rcases adjacent with forward | backward
    · exact Or.inl (p1218_ovParentIn_mono subset forward)
    · exact Or.inr (p1218_ovParentIn_mono subset backward)
  have boundary := (p1218_mem_stageTwoOvBoundary U.state U.lower A r).mpr
    ⟨p1218_boundaryComponent_subset U.state U.lower A q hr, a, ha, oldAdjacent⟩
  have single := p1218_boundaryComponent_boundary_eq_singleton hpath hnoTwo hbond
    forest hno hA nonempty connected hq
  have member := Finset.mem_inter.mpr ⟨hr, boundary⟩
  rw [single] at member
  exact Finset.mem_singleton.mp member

/-- Every intact segment from this component to A is the same maximal
segment as its fixed original attachment. -/
theorem p1218_remoteComponent_segment_eq
    (hpath : M.LinePathWellFormed) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {U : M.proposition1217UD}
    {A : Finset M.Atom} (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (hA : A ⊆ U.lower) (nonempty : A.Nonempty)
    (connected : ∀ x y : M.AtomIn A,
      M.proposition1218SameOvComponentWithin U.state A x y)
    {q : M.Atom} (hq : q ∈ M.proposition1218StageTwoOvBoundary U.state U.lower A)
    {sigma : M.Edge} (oldIntact : M.SegmentIntact U.state sigma)
    (qSegment : q ∈ M.segmentAtoms sigma)
    (meets : ∃ a ∈ A, a ∈ M.segmentAtoms sigma)
    {T : Finset M.Atom} {e : M.Edge} (subset : T ⊆ U.state)
    (intact : M.SegmentIntact T e) {r a : M.Atom}
    (rSegment : r ∈ M.segmentAtoms e) (aSegment : a ∈ M.segmentAtoms e)
    (hr : r ∈ M.proposition1218StageTwoBoundaryComponent U.state U.lower A q)
    (ha : a ∈ A) : M.SameMaximalOvSegment e sigma := by
  have different : r ≠ a := by
    intro equal
    exact (Finset.mem_sdiff.mp
      (p1218_boundaryComponent_subset U.state U.lower A q hr)).2 (equal.symm ▸ ha)
  have equal := p1218_remoteComponent_adjacent_eq_anchor hpath hnoTwo hbond
    forest hno hA nonempty connected hq subset hr ha
    (M.ovParentIn_or_of_common_segment hpath intact rSegment aSegment different)
  exact p1218_boundary_affected_segment_unique hpath hnoTwo hbond forest hno hA
    nonempty connected (p1218_stageTwoOvBoundary_subset U.state U.lower A hq)
    (intact.mono subset) oldIntact (equal ▸ rSegment) qSegment ⟨a, ha, aSegment⟩ meets

/-- In particular, a current adjacency to A both identifies the boundary
anchor and certifies that the A endpoint lies on the original segment. -/
theorem p1218_remoteComponent_ovAdjacent_attachment
    (hpath : M.LinePathWellFormed) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {U : M.proposition1217UD}
    {A : Finset M.Atom} (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (hA : A ⊆ U.lower) (nonempty : A.Nonempty)
    (connected : ∀ x y : M.AtomIn A,
      M.proposition1218SameOvComponentWithin U.state A x y)
    {q : M.Atom} (hq : q ∈ M.proposition1218StageTwoOvBoundary U.state U.lower A)
    {sigma : M.Edge} (oldIntact : M.SegmentIntact U.state sigma)
    (qSegment : q ∈ M.segmentAtoms sigma)
    (meets : ∃ a ∈ A, a ∈ M.segmentAtoms sigma)
    {T : Finset M.Atom} (subset : T ⊆ U.state) {r a : M.Atom}
    (hr : r ∈ M.proposition1218StageTwoBoundaryComponent U.state U.lower A q)
    (ha : a ∈ A) (adjacent : M.OvParentIn T r a ∨ M.OvParentIn T a r) :
    r = q ∧ a ∈ M.segmentAtoms sigma := by
  have equal := p1218_remoteComponent_adjacent_eq_anchor hpath hnoTwo hbond
    forest hno hA nonempty connected hq subset hr ha adjacent
  obtain ⟨p, pAtom, intact, aSegment⟩ := M.exists_port_facing_of_ovAdjacentIn adjacent
  have same := p1218_remoteComponent_segment_eq hpath hnoTwo hbond forest hno hA
    nonempty connected hq oldIntact qSegment meets subset intact
    (pAtom ▸ M.portAtom_mem_segmentAtoms p) aSegment hr ha
  exact ⟨equal, M.segmentAtoms_congr same ▸ aSegment⟩

/-- A component that has not yet been touched gains no fixed port while
its attachment segment remains intact. A missing lower atom on a segment
avoiding A would belong to this same component; every other affected
segment would be the still-intact attachment. -/
theorem p1218_remoteComponent_newlyFixed_eq_empty
    (hpath : M.LinePathWellFormed) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {U : M.proposition1217UD}
    {A : Finset M.Atom} (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (hA : A ⊆ U.lower) (nonempty : A.Nonempty)
    (connected : ∀ x y : M.AtomIn A,
      M.proposition1218SameOvComponentWithin U.state A x y)
    {q : M.Atom} (hq : q ∈ M.proposition1218StageTwoOvBoundary U.state U.lower A)
    {sigma : M.Edge} (oldIntact : M.SegmentIntact U.state sigma)
    (qSegment : q ∈ M.segmentAtoms sigma)
    (meets : ∃ a ∈ A, a ∈ M.segmentAtoms sigma)
    {T : Finset M.Atom} (subset : T ⊆ U.state) (keepUpper : U.upper ⊆ T)
    (keepComponent : M.proposition1218StageTwoBoundaryComponent U.state U.lower A q ⊆ T)
    (currentIntact : M.SegmentIntact T sigma) {r : M.Atom}
    (hr : r ∈ M.proposition1218StageTwoBoundaryComponent U.state U.lower A q) :
    M.newlyFixedPortsAt U.state T r = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p member
  obtain ⟨intact, broken, b, bSegment, bOld, bMissing⟩ :=
    M.exists_cut_atom_of_mem_newlyFixedPortsAt subset member
  have pAtom := ((M.mem_newlyFixedPortsAt U.state T r p).mp member).1
  have rSegment : r ∈ M.segmentAtoms (M.portEdge p) :=
    pAtom ▸ M.portAtom_mem_segmentAtoms p
  by_cases touching : ∃ a ∈ A, a ∈ M.segmentAtoms (M.portEdge p)
  · obtain ⟨a, ha, aSegment⟩ := touching
    have same := p1218_remoteComponent_segment_eq hpath hnoTwo hbond forest hno hA
      nonempty connected hq oldIntact qSegment meets (Finset.Subset.refl U.state)
      intact rSegment aSegment hr ha
    exact broken ((M.segmentIntact_congr T same).mpr currentIntact)
  · have bLower : b ∈ U.lower := by
      have member : b ∈ U.upper ∪ U.lower := U.union_eq.symm ▸ bOld
      rcases Finset.mem_union.mp member with upper | lower
      · exact False.elim (bMissing (keepUpper upper))
      · exact lower
    have bOutside : b ∉ A := fun ha => touching ⟨b, ha, bSegment⟩
    have afterIntact : M.SegmentIntact (U.state \ A) (M.portEdge p) := by
      intro a ha
      exact Finset.mem_sdiff.mpr ⟨intact ha, fun member => touching ⟨a, member, ha⟩⟩
    have bComponent := p1218_remoteComponent_mem_of_intact_after_region hpath hno
      afterIntact hr rSegment (Finset.mem_sdiff.mpr ⟨bLower, bOutside⟩) bSegment
    exact bMissing (keepComponent bComponent)

/-- Whole-current-state degrees remain exactly their entry values until
the component or its original attachment segment is touched. -/
theorem p1218_remoteComponent_degree_eq
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    (hnoTwo : M.NoTwoOvSegments) (hbond : M.BondOrientationWellFormed)
    {U : M.proposition1217UD} {A : Finset M.Atom}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (hA : A ⊆ U.lower) (nonempty : A.Nonempty)
    (connected : ∀ x y : M.AtomIn A,
      M.proposition1218SameOvComponentWithin U.state A x y)
    {q : M.Atom} (hq : q ∈ M.proposition1218StageTwoOvBoundary U.state U.lower A)
    {sigma : M.Edge} (oldIntact : M.SegmentIntact U.state sigma)
    (qSegment : q ∈ M.segmentAtoms sigma)
    (meets : ∃ a ∈ A, a ∈ M.segmentAtoms sigma)
    {T : Finset M.Atom} (subset : T ⊆ U.state) (keepUpper : U.upper ⊆ T)
    (keepComponent : M.proposition1218StageTwoBoundaryComponent U.state U.lower A q ⊆ T)
    (currentIntact : M.SegmentIntact T sigma) {r : M.Atom}
    (hr : r ∈ M.proposition1218StageTwoBoundaryComponent U.state U.lower A q) :
    M.degreeIn T r = M.degreeIn U.state r := by
  have empty := p1218_remoteComponent_newlyFixed_eq_empty hpath hnoTwo hbond forest
    hno hA nonempty connected hq oldIntact qSegment meets subset keepUpper
    keepComponent currentIntact hr
  have law := M.degreeIn_add_card_newlyFixedPortsAt hpath hreg subset (keepComponent hr)
  rw [empty, Finset.card_empty, Nat.add_zero] at law
  exact law

end Boltzmann.Molecule.RawIncidence
