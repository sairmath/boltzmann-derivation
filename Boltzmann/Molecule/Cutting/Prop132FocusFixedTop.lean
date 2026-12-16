module

public import Boltzmann.Molecule.Cutting.Prop132FocusForest

/-!
# Fixed top ports created during an original 2CONNUP focus phase

All removed upper atoms lie in the frozen live focus. An initially
nonfixed top port at a surviving upper C-atom can therefore be broken
only through a focus ancestor. The direct parent on that same segment
also belongs to the live focus, including serial O intermediates.
The original forest then bounds actual fixed top ports by one.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- A focus ancestor on a C-top segment puts that port's direct parent
in the same frozen live focus. All serial intermediates use source-intact
segments, so no ambient/live descendant identification is made. -/
theorem p132_direct_parent_in_focus_of_top_segment
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    {U : M.proposition1217UD}
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {n p a : M.Atom} {r : M.Port}
    (upper : p ∈ U.upper) (aFocus : a ∈ M.proposition132UpperFocus U n)
    (owner : M.portAtom r = p) (side : M.portSide r = .top)
    (intact : M.SegmentIntact U.state (M.portEdge r)) (seen : M.SeesAtom r a) :
    ∃ b ∈ M.proposition132UpperFocus U n, M.ParentVia (M.portEdge r) b p := by
  have pEdge : M.EdgeAtAtomOnSide p .top (M.portEdge r) :=
    (M.edgeAtAtomOnSide_iff p .top (M.portEdge r)).mpr ⟨r, owner, side, rfl⟩
  rcases seen with ⟨bottomSide, _⟩ | ⟨_, high, aEdge, chain⟩
  · exact False.elim (Side.noConfusion (side.symm.trans bottomSide))
  · rcases Relation.ReflTransGen.cases_head chain with equal | ⟨next, step, suffix⟩
    · have aPort : M.EdgeAtAtomOnSide a .bottom (M.portEdge r) := by
        simpa only [equal] using aEdge
      exact ⟨a, aFocus, M.parentVia_of_edgeAtAtomOnSide path aPort pEdge⟩
    · obtain ⟨o, _, serial⟩ := step
      have parent : M.ParentVia (M.portEdge r) o p :=
        M.parentVia_of_edgeAtAtomOnSide path serial.1 pEdge
      have oState : o ∈ U.state := intact (M.r106_mem_segmentAtoms_of_parentVia parent).1
      have oParts : o ∈ U.upper ∪ U.lower := U.union_eq.symm ▸ oState
      have oUpper := (Finset.mem_union.mp oParts).resolve_right
        (fun lower => noReverse o lower p upper ⟨_, parent⟩)
      obtain ⟨q, qOwner, qSide, qEdge⟩ := M.exists_port_of_edgeAtAtomOnSide aEdge
      have same : M.SameMaximalOvSegment (M.portEdge r) high :=
        Relation.ReflTransGen.mono (fun _ _ h => Or.inl h) _ _ chain
      have qIntact : M.SegmentIntact U.state (M.portEdge q) := by
        rw [qEdge]
        exact (M.segmentIntact_congr U.state same).mp intact
      have precedes := M.precedes_of_chain path serial.2.1 suffix aEdge
      have different : o ≠ a := by
        intro equal
        subst o
        exact acyclic a precedes
      have child : M.OvParentIn U.state a o :=
        ⟨q, qOwner, qSide, qIntact, different, Or.inl ⟨qSide, next, serial.2.1, by rwa [qEdge]⟩⟩
      exact ⟨o, Finset.mem_inter.mpr ⟨oUpper,
        p1218_stageFive_focus_of_ovChildIn path (Finset.mem_inter.mp aFocus).2 child⟩, parent⟩

/-- Actual source-to-current deletion geometry gives each fixed C-top
port a direct parent in the original frozen focus. -/
theorem p132_fixed_top_parent_in_focus
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    {U : M.proposition1217UD}
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noTop : M.NoCTopFixedEndIn U.state U.upper)
    {T : Finset M.Atom} (subset : T ⊆ U.state) {n : M.Atom}
    (removed : U.upper \ T ⊆ M.proposition132UpperFocus U n)
    {p : M.Atom} (upper : p ∈ U.upper) (alive : p ∈ T) (kind : M.atomKind p = .C)
    {r : M.Port} (owner : M.portAtom r = p) (side : M.portSide r = .top)
    (fixed : M.portForm T r = .nonemptyEnd .fixed) :
    ∃ b ∈ M.proposition132UpperFocus U n, M.ParentVia (M.portEdge r) b p := by
  have old := noTop r (owner ▸ upper) (owner ▸ kind) side
  obtain ⟨a, aState, aGone, parent, intact, _, sees⟩ :=
    M.exists_cut_ovParent_of_newlyFixed_top path subset (owner ▸ kind) side (owner ▸ alive) old fixed
  have originalParent : M.OvParentIn U.state a p := owner ▸ parent
  have parts : a ∈ U.upper ∪ U.lower := U.union_eq.symm ▸ aState
  have aUpper := (Finset.mem_union.mp parts).resolve_right
    (fun lower => p1218_not_ovParentIn_lower_upper path noReverse lower upper originalParent)
  exact p132_direct_parent_in_focus_of_top_segment path acyclic noReverse upper
    (removed (Finset.mem_sdiff.mpr ⟨aUpper, aGone⟩)) owner side intact sees

/-- At most one top port is fixed at a surviving upper C-atom during a
phase whose removed upper atoms all lie in its original live focus. -/
theorem p132_focus_fixed_top_card_le_one
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (noTwo : M.NoTwoOvSegments) (hbond : M.BondOrientationWellFormed)
    {U : M.proposition1217UD} (forest : M.IsForestIn hbond U.upper)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noTop : M.NoCTopFixedEndIn U.state U.upper)
    {T : Finset M.Atom} (subset : T ⊆ U.state) {n : M.Atom}
    (anchor : n ∈ U.upper) (removed : U.upper \ T ⊆ M.proposition132UpperFocus U n)
    {p : M.Atom} (upper : p ∈ U.upper) (alive : p ∈ T) (kind : M.atomKind p = .C) :
    (M.fixedPortsIn T p ∩ M.topPortsAt p).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro r hr s hs
  obtain ⟨rFixed, rTop⟩ := Finset.mem_inter.mp hr
  obtain ⟨sFixed, sTop⟩ := Finset.mem_inter.mp hs
  obtain ⟨rOwner, rSide⟩ := (M.mem_topPortsAt p r).mp rTop
  obtain ⟨sOwner, sSide⟩ := (M.mem_topPortsAt p s).mp sTop
  obtain ⟨b, bFocus, bParent⟩ := p132_fixed_top_parent_in_focus path acyclic noReverse noTop subset
    removed upper alive kind rOwner rSide ((M.mem_fixedPortsIn T p r).mp rFixed).2
  obtain ⟨c, cFocus, cParent⟩ := p132_fixed_top_parent_in_focus path acyclic noReverse noTop subset
    removed upper alive kind sOwner sSide ((M.mem_fixedPortsIn T p s).mp sFixed).2
  have edges := p132_focus_parent_bond_unique path acyclic noTwo hbond forest noReverse
    anchor upper bFocus cFocus bParent cParent
  exact M.port_eq_of_same_atom_side_line path acyclic (rOwner.trans sOwner.symm)
    (rSide.trans sSide.symm) (congrArg M.lineOfEdge edges)

/-- Local no-bottom geometry turns the actual forest top-port bound
into degree at least three at every surviving upper C-atom in the focus. -/
theorem p132_focus_C_degree_ge_three
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (noTwo : M.NoTwoOvSegments) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (hbond : M.BondOrientationWellFormed)
    {U : M.proposition1217UD} (forest : M.IsForestIn hbond U.upper)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noTop : M.NoCTopFixedEndIn U.state U.upper)
    {T : Finset M.Atom} (subset : T ⊆ U.state) {n : M.Atom}
    (anchor : n ∈ U.upper) (removed : U.upper \ T ⊆ M.proposition132UpperFocus U n)
    {p : M.Atom} (upper : p ∈ U.upper) (alive : p ∈ T) (kind : M.atomKind p = .C)
    (noBottom : M.NoCBottomFixedEndIn T {p}) : 3 ≤ M.degreeIn T p := by
  classical
  have bounded := p132_focus_fixed_top_card_le_one path acyclic noTwo hbond forest noReverse
    noTop subset anchor removed upper alive kind
  have fixedTop : M.fixedPortsIn T p ⊆ M.topPortsAt p := by
    intro r member
    obtain ⟨owner, fixed⟩ := (M.mem_fixedPortsIn T p r).mp member
    refine (M.mem_topPortsAt p r).mpr ⟨owner, ?_⟩
    cases side : M.portSide r with
    | top => rfl
    | bottom => exact False.elim (noBottom r (Finset.mem_singleton.mpr owner) (owner ▸ kind) side fixed)
  rw [Finset.inter_eq_left.mpr fixedTop] at bounded
  have total := M.degreeIn_add_card_fixedPortsIn top bottom T p
  omega

end Boltzmann.Molecule.RawIncidence
