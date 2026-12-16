module

public import Boltzmann.Molecule.Cutting.Prop133ConnectionComponents
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoComponentIsolation

/-!
# The first original lower degree-three atom on an upper crossing

Every intact segment meets at most one original lower bond component.
If that component contains a degree-three atom on an upper crossing,
choose its highest degree-three atom on that same segment. It satisfies
the literal original M1 intermediate-atom clause. Thus a component with
no original connections has no degree-three upper-crossing atom.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Intact lower segment connectivity identifies the original lower
component, including the general serial O paths. -/
theorem p133_original_lower_component_same_segment
    (path : M.LinePathWellFormed) {U : M.proposition1217UD}
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (c : M.BondComponent U.lower) {n k : M.Atom} {e : M.Edge}
    (member : n ∈ M.componentOfClass U.lower c) (intact : M.SegmentIntact U.state e)
    (nSegment : n ∈ M.segmentAtoms e) (lower : k ∈ U.lower) (kSegment : k ∈ M.segmentAtoms e) :
    k ∈ M.componentOfClass U.lower c := by
  obtain ⟨nLower, original⟩ := (M.mem_componentOfClass U.lower c n).mp member
  have current := p1218_component_same_intact_segment path noReverse intact
    (p1218_lowerComponent_self nLower) nSegment lower kSegment
  have same := (p1218_mem_lowerComponent_iff nLower lower).mp current
  have ambient := M.sameBondComponentWithin_of_postCutSameComponentWithin same
  have equal := (M.bondComponentMk_eq_iff U.lower _ _).mpr ambient
  exact (M.mem_componentOfClass U.lower c k).mpr ⟨lower, equal.trans original⟩

/-- A source degree-three upper crossing supplies an actual original M1
atom in the very same original lower component. -/
theorem p133_lower_three_crossing_has_oneConnection
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    {U : M.proposition1217UD}
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (c : M.BondComponent U.lower) {n x : M.Atom} {e : M.Edge}
    (member : n ∈ M.componentOfClass U.lower c) (degree : M.degreeIn U.state n = 3)
    (upper : x ∈ U.upper) (intact : M.SegmentIntact U.state e)
    (nSegment : n ∈ M.segmentAtoms e) (xSegment : x ∈ M.segmentAtoms e) :
    (M.componentOfClass U.lower c ∩ M.proposition132LowerOneConnections U).Nonempty := by
  classical
  let candidates := (M.componentOfClass U.lower c ∩ M.segmentAtoms e).filter
    (fun k => M.degreeIn U.state k = 3)
  have nonempty : candidates.Nonempty :=
    ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨member, nSegment⟩, degree⟩⟩
  obtain ⟨first, highest⟩ := M.exists_isHighestIn acyclic nonempty
  obtain ⟨firstBoth, firstDegree⟩ := Finset.mem_filter.mp highest.1
  obtain ⟨firstComponent, firstSegment⟩ := Finset.mem_inter.mp firstBoth
  have firstLower := M.componentOfClass_subset U.lower c firstComponent
  have one : M.proposition132LowerOneConnection U first := by
    refine ⟨firstLower, firstDegree, e, intact, firstSegment, x, upper, xSegment, ?_⟩
    intro k lower kSegment _parent child three
    have inComponent := p133_original_lower_component_same_segment path noReverse c
      firstComponent intact firstSegment lower kSegment
    have candidate : k ∈ candidates :=
      Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨inComponent, kSegment⟩, three⟩
    exact highest.2 k candidate (M.precedes_of_ovParent path (M.ovParent_of_ovParentIn child))
  exact ⟨first, Finset.mem_inter.mpr ⟨firstComponent, Finset.mem_filter.mpr ⟨firstLower, one⟩⟩⟩

/-- On a connection-free original lower component, every original degree
three atom avoids every intact upper-crossing segment. -/
theorem p133_connection_free_no_three_crossing
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    {U : M.proposition1217UD}
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (c : M.BondComponent U.lower)
    (absent : c ∉ M.proposition133ConnectionComponents U)
    {n x : M.Atom} {e : M.Edge}
    (member : n ∈ M.componentOfClass U.lower c) (degree : M.degreeIn U.state n = 3)
    (upper : x ∈ U.upper) (intact : M.SegmentIntact U.state e)
    (nSegment : n ∈ M.segmentAtoms e) (xSegment : x ∈ M.segmentAtoms e) : False := by
  classical
  obtain ⟨k, both⟩ := p133_lower_three_crossing_has_oneConnection path acyclic noReverse c
    member degree upper intact nSegment xSegment
  obtain ⟨inComponent, one⟩ := Finset.mem_inter.mp both
  exact absent (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k,
    Finset.mem_inter.mpr ⟨inComponent, Finset.mem_union_left _ one⟩⟩)

end Boltzmann.Molecule.RawIncidence
