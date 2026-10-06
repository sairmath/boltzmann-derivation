module

public import Boltzmann.Molecule.Cutting.Prop132OriginalDualGoodGain
public import Boltzmann.Molecule.Cutting.SegmentSaturation

/-!
# The original detached full upper components in Proposition 13.3

An original full upper component with no actual intact bond to the lower
layer is closed under every ambient bond and maximal ov-segment. The
source-selected union of precisely these components is therefore isolated,
without a whole-state or all-C assumption.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Fullness turns every ambient adjacent edge into an actual intact edge.
The original upper component and its absent lower boundary then contain
its other endpoint. -/
theorem p133_detached_upper_component_bond_closed
    (path : M.LinePathWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (c : M.BondComponent U.upper)
    (full : M.r106IsFullIn U.state (M.componentOfClass U.upper c))
    (detached : M.udIntactBondsBetween hbond U.state (M.componentOfClass U.upper c) U.lower = ∅)
    {a b : M.Atom} (member : a ∈ M.componentOfClass U.upper c)
    (adjacent : M.BondAdjacent a b) : b ∈ M.componentOfClass U.upper c := by
  classical
  have live := M.postCutBondAdjacent_of_bondAdjacent_of_degreeIn path top bottom
    (full a member) adjacent
  have inState : b ∈ U.state := (M.mem_of_postCutBondAdjacent live).2
  have notLower : b ∉ U.lower := by
    intro lower
    obtain ⟨e, intact, direction⟩ := live
    rcases direction with via | via
    · let edge : M.BondEdge := ⟨e, via.1⟩
      have crossing : edge ∈ M.udIntactBondsBetween hbond U.state
          (M.componentOfClass U.upper c) U.lower :=
        (M.ud_mem_udIntactBondsBetween hbond U.state _ _ edge).mpr
          ⟨Or.inl ⟨hbond.eq_parentAtom_of_parentVia via ▸ member,
            hbond.eq_childAtom_of_parentVia via ▸ lower⟩, intact⟩
      exact Finset.notMem_empty edge (detached ▸ crossing)
    · let edge : M.BondEdge := ⟨e, via.1⟩
      have crossing : edge ∈ M.udIntactBondsBetween hbond U.state
          (M.componentOfClass U.upper c) U.lower :=
        (M.ud_mem_udIntactBondsBetween hbond U.state _ _ edge).mpr
          ⟨Or.inr ⟨hbond.eq_parentAtom_of_parentVia via ▸ lower,
            hbond.eq_childAtom_of_parentVia via ▸ member⟩, intact⟩
      exact Finset.notMem_empty edge (detached ▸ crossing)
  have upper : b ∈ U.upper :=
    (Finset.mem_union.mp (U.union_eq.symm ▸ inState)).resolve_right notLower
  obtain ⟨aUpper, original⟩ := (M.mem_componentOfClass U.upper c a).mp member
  have same : M.atomBondComponent U.upper ⟨b, upper⟩ =
      M.atomBondComponent U.upper ⟨a, aUpper⟩ :=
    (M.bondComponentMk_eq_iff U.upper _ _).mpr (Relation.EqvGen.rel _ _ adjacent.symm)
  exact (M.mem_componentOfClass U.upper c b).mpr ⟨upper, same.trans original⟩

/-- Each detached full original upper component contains every maximal
segment it meets, including all intermediate O-atoms. -/
theorem p133_detached_upper_component_segmentClosed
    (path : M.LinePathWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (c : M.BondComponent U.upper)
    (full : M.r106IsFullIn U.state (M.componentOfClass U.upper c))
    (detached : M.udIntactBondsBetween hbond U.state (M.componentOfClass U.upper c) U.lower = ∅) :
    M.SegmentClosed (M.componentOfClass U.upper c) := by
  have closed {a b : M.Atom} (member : a ∈ M.componentOfClass U.upper c)
      (adjacent : M.BondAdjacent a b) : b ∈ M.componentOfClass U.upper c :=
    p133_detached_upper_component_bond_closed path top bottom c full detached member adjacent
  have stable : ∀ a b : M.AtomIn Finset.univ, M.SameBondComponentWithin Finset.univ a b →
      (a.val ∈ M.componentOfClass U.upper c ↔ b.val ∈ M.componentOfClass U.upper c) := by
    intro a b connected
    induction connected with
    | rel a b adjacent => exact ⟨fun member => closed member adjacent,
        fun member => closed member adjacent.symm⟩
    | refl a => exact Iff.rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ first last => exact first.trans last
  intro e a onSegment member b other
  have same := M.sat_segmentAtoms_sameBondComponent path.bondOrientation
    path.nonemptyEndArity path.emptyEndArity (S := Finset.univ)
    (Finset.subset_univ _) onSegment other
  exact (stable _ _ same).mp member

/-- The original paper's selected family: full upper components with no
intact bond connecting to the original lower layer. -/
noncomputable def proposition133DetachedUpperComponents (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (U : M.proposition1217UD) :
    Finset (M.BondComponent U.upper) := by
  classical
  exact Finset.univ.filter fun c => M.r106IsFullIn U.state (M.componentOfClass U.upper c) ∧
    M.udIntactBondsBetween hbond U.state (M.componentOfClass U.upper c) U.lower = ∅

/-- The literal original atom carrier of the detached preprocessing. -/
noncomputable def proposition133DetachedUpper (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (U : M.proposition1217UD) : Finset M.Atom := by
  classical
  exact (M.proposition133DetachedUpperComponents hbond U).biUnion (M.componentOfClass U.upper)

/-- The whole source-selected preprocessing carrier is full, upper and
closed under maximal segments, directly from its defining components. -/
theorem p133_detached_upper_properties
    (path : M.LinePathWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (hbond : M.BondOrientationWellFormed) (U : M.proposition1217UD) :
    let A := M.proposition133DetachedUpper hbond U
    A ⊆ U.upper ∧ M.r106IsFullIn U.state A ∧ M.SegmentClosed A := by
  classical
  intro A
  have selected {a : M.Atom} (member : a ∈ A) : ∃ c : M.BondComponent U.upper,
      c ∈ M.proposition133DetachedUpperComponents hbond U ∧ a ∈ M.componentOfClass U.upper c :=
    Finset.mem_biUnion.mp member
  refine ⟨?_, ?_, ?_⟩
  · intro a member
    obtain ⟨c, _, inside⟩ := selected member
    exact M.componentOfClass_subset U.upper c inside
  · intro a member
    obtain ⟨c, chosen, inside⟩ := selected member
    exact (Finset.mem_filter.mp chosen).2.1 a inside
  · intro e a onSegment member b other
    obtain ⟨c, chosen, inside⟩ := selected member
    obtain ⟨full, detached⟩ := (Finset.mem_filter.mp chosen).2
    exact Finset.mem_biUnion.mpr ⟨c, chosen,
      p133_detached_upper_component_segmentClosed path top bottom c full detached e a onSegment inside other⟩

end Boltzmann.Molecule.RawIncidence
