module

public import Boltzmann.Molecule.Cutting.Prop133ConnectionFreeNoTwo

/-!
# Two actual marks in a native connection-free source component

Original degree-three atoms keep degree three, and every intact upper
crossing becomes degree three. Distinct original boundary bonds have
distinct lower endpoints on a connection-free component. Reduction 2(ii)
therefore supplies two distinct marks on the whole native source carrier.
This does not yet assert that these marks lie in the same post-cut component.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- An original three-degree atom of a connection-free component retains
degree three after the actual upper cut. -/
theorem p133_connection_free_old_three_survives
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    (c : M.BondComponent U.lower) (absent : c ∉ M.proposition133ConnectionComponents U)
    {n : M.Atom} (member : n ∈ M.componentOfClass U.lower c)
    (three : M.degreeIn U.state n = 3) : M.degreeIn U.lower n = 3 := by
  have degrees := p133_connection_free_lower_degrees path acyclic regular noTwo top bottom
    canonical c absent member
  have law := M.degreeIn_add_card_newlyFixedPortsAt path regular
    (proposition1217_lower_subset_state U) (M.componentOfClass_subset U.lower c member)
  omega

/-- Every intact original upper crossing in a connection-free component
becomes an actual degree-three atom after upper is cut. -/
theorem p133_connection_free_crossing_three
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    (c : M.BondComponent U.lower) (absent : c ∉ M.proposition133ConnectionComponents U)
    {n x : M.Atom} {e : M.Edge} (member : n ∈ M.componentOfClass U.lower c)
    (upper : x ∈ U.upper) (intact : M.SegmentIntact U.state e)
    (nSegment : n ∈ M.segmentAtoms e) (xSegment : x ∈ M.segmentAtoms e) :
    M.degreeIn U.lower n = 3 := by
  have lower := M.componentOfClass_subset U.lower c member
  have broken : ¬ M.SegmentIntact U.lower e := fun keep =>
    Finset.disjoint_left.mp U.disjoint_parts upper (keep xSegment)
  have positive := Finset.card_pos.mpr
    (M.r106_newlyFixedPortsAt_nonempty_of_segment_broken path regular intact broken nSegment lower)
  have law := M.degreeIn_add_card_newlyFixedPortsAt path regular
    (proposition1217_lower_subset_state U) lower
  have total := M.degreeIn_add_card_fixedPortsIn top bottom U.state n
  have degrees := p133_connection_free_lower_degrees path acyclic regular noTwo top bottom
    canonical c absent member
  omega

/-- Two different intact source boundary bonds cannot share a lower
endpoint in a connection-free original component. -/
theorem p133_connection_free_boundary_endpoints_ne
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (noTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (c : M.BondComponent U.lower) (absent : c ∉ M.proposition133ConnectionComponents U)
    {n k : M.Atom} {e f : M.Edge} (member : n ∈ M.componentOfClass U.lower c)
    (endpointE : M.proposition1217LowerEndpoint U e n)
    (endpointF : M.proposition1217LowerEndpoint U f k)
    (intactE : M.SegmentIntact U.state e) (intactF : M.SegmentIntact U.state f)
    (different : e ≠ f) : n ≠ k := by
  classical
  intro equal
  subst k
  obtain ⟨lower, x, upperX, viaE⟩ := endpointE
  obtain ⟨_, y, upperY, viaF⟩ := endpointF
  have viaE : M.ParentVia e x n := viaE.resolve_right
    (fun via => noReverse n lower x upperX ⟨e, via⟩)
  have viaF : M.ParentVia f y n := viaF.resolve_right
    (fun via => noReverse n lower y upperY ⟨f, via⟩)
  have lines : M.lineOfEdge e ≠ M.lineOfEdge f := by
    intro same
    have owners : M.portAtom (hbond.portOnSide ⟨e, viaE.1⟩ .top) =
        M.portAtom (hbond.portOnSide ⟨f, viaF.1⟩ .top) :=
      (hbond.eq_childAtom_of_parentVia viaE).symm.trans
        (hbond.eq_childAtom_of_parentVia viaF)
    have ports := M.port_eq_of_same_atom_side_line path acyclic owners
      ((hbond.portSide_portOnSide _ _).trans (hbond.portSide_portOnSide _ _).symm)
      (by simpa only [hbond.portEdge_portOnSide] using same)
    exact different (by simpa only [hbond.portEdge_portOnSide] using congrArg M.portEdge ports)
  obtain ⟨xSegment, nSegment⟩ := M.r106_mem_segmentAtoms_of_parentVia viaE
  obtain ⟨ySegment, nSegmentF⟩ := M.r106_mem_segmentAtoms_of_parentVia viaF
  have distinct : x ≠ y := by
    intro same
    have nx : n ≠ x := fun equal =>
      Finset.disjoint_left.mp U.disjoint_parts (equal.symm ▸ upperX) lower
    exact lines (M.lineOfEdge_eq_of_sameMaximalOvSegment
      (noTwo n x nx e f nSegment xSegment nSegmentF (same.symm ▸ ySegment)))
  have connection : n ∈ M.proposition132LowerTwoConnections U :=
    (p132_mem_lowerTwoConnections U n).mpr
      ⟨lower, e, f, lines, x, upperX, y, upperY, distinct,
        intactE, intactF, nSegment, xSegment, nSegmentF, ySegment⟩
  exact absent (Finset.mem_filter.mpr ⟨Finset.mem_univ _, n,
    Finset.mem_inter.mpr ⟨member, Finset.mem_union_right _ connection⟩⟩)

/-- On the whole native source molecule, the original Reduction 2(ii)
produces two distinct actual lower-degree-three atoms in every original
connection-free component. Whole-carrier intactness is proved internally. -/
theorem p133_connection_free_native_two_source_marks
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (whole : U.state = Finset.univ)
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    (condition : M.proposition1217LowerComponentsCondition U)
    (c : M.BondComponent U.lower) (absent : c ∉ M.proposition133ConnectionComponents U) :
    ∃ n ∈ M.componentOfClass U.lower c, ∃ k ∈ M.componentOfClass U.lower c,
      n ≠ k ∧ M.degreeIn U.lower n = 3 ∧ M.degreeIn U.lower k = 3 := by
  classical
  let b : M.AtomIn U.lower := Quotient.out c
  have represented : M.atomBondComponent U.lower b = c := Quotient.out_eq c
  have component {n : M.Atom} (same : M.proposition1217SameLowerComponent U n b.1) :
      n ∈ M.componentOfClass U.lower c := by
    have member := (p1218_sameLowerComponent_iff_mem b.2).mp same
    change n ∈ M.componentOfClass U.lower (M.atomBondComponent U.lower b) at member
    exact represented ▸ member
  have intact (e : M.Edge) : M.SegmentIntact U.state e := whole.symm ▸ M.segmentIntact_univ e
  have crossing {e : M.Edge} {n : M.Atom}
      (endpoint : M.proposition1217LowerEndpoint U e n)
      (member : n ∈ M.componentOfClass U.lower c) : M.degreeIn U.lower n = 3 := by
    obtain ⟨_, x, upper, via⟩ := endpoint
    have segments : n ∈ M.segmentAtoms e ∧ x ∈ M.segmentAtoms e := by
      rcases via with via | via
      · exact (M.r106_mem_segmentAtoms_of_parentVia via).symm
      · exact M.r106_mem_segmentAtoms_of_parentVia via
    exact p133_connection_free_crossing_three path acyclic regular noTwo top bottom
      canonical c absent member upper (intact e) segments.1 segments.2
  rcases condition b.1 b.2 with pair | single
  · obtain ⟨e, f, different, ⟨n, endpointE, sameN⟩, k, endpointF, sameK⟩ := pair
    exact ⟨n, component sameN, k, component sameK,
      p133_connection_free_boundary_endpoints_ne path acyclic noTwo (hbond := hbond) canonical.1.2.2.2.2
        c absent (component sameN) endpointE endpointF (intact e) (intact f) different,
      crossing endpointE (component sameN), crossing endpointF (component sameK)⟩
  · obtain ⟨⟨e, n, endpoint, sameN⟩, k, sameK, three⟩ := single
    refine ⟨n, component sameN, k, component sameK, ?_, crossing endpoint (component sameN),
      p133_connection_free_old_three_survives path acyclic regular noTwo top bottom
        canonical c absent (component sameK) three⟩
    intro equal
    obtain ⟨_, x, upper, via⟩ := endpoint
    have segments : n ∈ M.segmentAtoms e ∧ x ∈ M.segmentAtoms e := by
      rcases via with via | via
      · exact (M.r106_mem_segmentAtoms_of_parentVia via).symm
      · exact M.r106_mem_segmentAtoms_of_parentVia via
    exact p133_connection_free_no_three_crossing path acyclic canonical.1.2.2.2.2
      c absent (component sameN) (equal.symm ▸ three) upper (intact e) segments.1 segments.2

end Boltzmann.Molecule.RawIncidence
