module

public import Boltzmann.Molecule.Cutting.Prop1218StageOneSource

/-!
# Definition 13.1: the original lower two-connection selection

The full 2CONNUP preprocessing cuts lower atoms on crowded ov-segments.
This is the literal lower M2 selection: two distinct upper witnesses on
different intact particle lines. It includes O-atoms. The source condition
forces every top port to see the upper layer, and cutting any subset of
the original selection preserves both fixed-end conditions and forests.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- The set M2 in Definition 13.1, before any crowded-segment cuts. -/
def proposition132LowerTwoConnection (M : RawIncidence)
    (U : M.proposition1217UD) (n : M.Atom) : Prop :=
  n ∈ U.lower ∧ ∃ e f : M.Edge, M.lineOfEdge e ≠ M.lineOfEdge f ∧
    ∃ b ∈ U.upper, ∃ c ∈ U.upper, b ≠ c ∧
      M.SegmentIntact U.state e ∧ M.SegmentIntact U.state f ∧
      n ∈ M.segmentAtoms e ∧ b ∈ M.segmentAtoms e ∧
      n ∈ M.segmentAtoms f ∧ c ∈ M.segmentAtoms f

/-- Original atom identities selected by the lower two-connection predicate. -/
noncomputable def proposition132LowerTwoConnections (M : RawIncidence)
    (U : M.proposition1217UD) : Finset M.Atom := by
  classical
  exact U.lower.filter (M.proposition132LowerTwoConnection U)

@[simp] theorem p132_mem_lowerTwoConnections (U : M.proposition1217UD) (n : M.Atom) :
    n ∈ M.proposition132LowerTwoConnections U ↔ M.proposition132LowerTwoConnection U n := by
  classical
  simp only [proposition132LowerTwoConnections, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

/-- Every selected atom is in the lower layer. -/
theorem p132_lowerTwoConnections_subset (U : M.proposition1217UD) :
    M.proposition132LowerTwoConnections U ⊆ U.lower := by
  intro n hn
  exact ((p132_mem_lowerTwoConnections U n).mp hn).1

private theorem topPort_to_upper
    (path : M.LinePathWellFormed) (noTwo : M.NoTwoOvSegments)
    {U : M.proposition1217UD}
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {n b : M.Atom} {e : M.Edge} (hn : n ∈ U.lower) (hb : b ∈ U.upper)
    (intact : M.SegmentIntact U.state e)
    (nSegment : n ∈ M.segmentAtoms e) (bSegment : b ∈ M.segmentAtoms e) :
    ∃ p ∈ M.topPortsAt n, M.SameMaximalOvSegment e (M.portEdge p) ∧
      M.SegmentIntact U.state (M.portEdge p) ∧ M.SeesAtom p b := by
  obtain ⟨q, hq, same, qIntact, sees⟩ :=
    p1218_bottomPort_to_lower_of_common_segment path noTwo noReverse hb hn intact bSegment nSegment
  obtain ⟨p, owner, side, samePort, seesBack⟩ :=
    M.exists_top_port_of_seesAtom_bottom ((M.mem_bottomPortsAt b q).mp hq).2 sees
  exact ⟨p, (M.mem_topPortsAt n p).mpr ⟨owner, side⟩,
    M.sameMaximalOvSegment_trans same samePort,
    (M.segmentIntact_congr U.state samePort).mp qIntact,
    ((M.mem_bottomPortsAt b q).mp hq).1 ▸ seesBack⟩

/-- The two original source lines exhaust the atom's two top ports.
This does not assume that the atom is a C-atom or that a witness is adjacent
by a single bond. -/
theorem p132_lowerTwoConnection_every_top
    (path : M.LinePathWellFormed) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) {U : M.proposition1217UD}
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {n : M.Atom} (seed : M.proposition132LowerTwoConnection U n)
    {r : M.Port} (hr : r ∈ M.topPortsAt n) :
    M.SegmentIntact U.state (M.portEdge r) ∧ ∃ b ∈ U.upper, M.SeesAtom r b := by
  classical
  obtain ⟨hn, e, f, lines, b, hb, c, hc, _, ie, iff, ne, be, nf, cf⟩ := seed
  obtain ⟨p, hp, ep, ip, pb⟩ := topPort_to_upper path noTwo noReverse hn hb ie ne be
  obtain ⟨q, hq, fq, iq, qc⟩ := topPort_to_upper path noTwo noReverse hn hc iff nf cf
  have different : p ≠ q := by
    intro equal
    apply lines
    exact (M.lineOfEdge_eq_of_sameMaximalOvSegment ep).trans
      ((congrArg (fun s : M.Port => M.lineOfEdge (M.portEdge s)) equal).trans
        (M.lineOfEdge_eq_of_sameMaximalOvSegment fq).symm)
  have ports : ({p, q} : Finset M.Port) = M.topPortsAt n := by
    apply Finset.eq_of_subset_of_card_le
    · intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact hp
      · obtain rfl := Finset.mem_singleton.mp hs
        exact hq
    · rw [Finset.card_pair different, M.card_topPortsAt top n]
  rw [← ports] at hr
  rcases Finset.mem_insert.mp hr with rfl | hr
  · exact ⟨ip, b, hb, pb⟩
  · obtain rfl := Finset.mem_singleton.mp hr
    exact ⟨iq, c, hc, qc⟩

/-- Any original lower two-connection prefix preserves the upper no-top
condition. An alleged new fixed top end would require a lower ov-parent. -/
theorem p132_lowerTwo_noTop_afterFreeCut
    (path : M.LinePathWellFormed) (U : M.proposition1217UD)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noTop : M.NoCTopFixedEndIn U.state U.upper)
    {A : Finset M.Atom} (selected : A ⊆ M.proposition132LowerTwoConnections U) :
    M.NoCTopFixedEndIn (U.afterFreeCut A).state (U.afterFreeCut A).upper := by
  intro p hp kind side fixed
  obtain ⟨upper, remaining⟩ := Finset.mem_inter.mp hp
  obtain ⟨n, old, removed, parent, _, _, _⟩ :=
    M.exists_cut_ovParent_of_newlyFixed_top path Finset.sdiff_subset
      kind side remaining (noTop p upper kind side) fixed
  have cut : n ∈ A := by
    by_contra absent
    exact removed (Finset.mem_sdiff.mpr ⟨old, absent⟩)
  exact p1218_not_ovParentIn_lower_upper path noReverse
    (p132_lowerTwoConnections_subset U (selected cut)) upper parent

/-- The upper witness on every top port prevents a newly fixed C-bottom
end at a retained lower atom, even after several original seeds were cut. -/
theorem p132_lowerTwo_noBottom_afterFreeCut
    (path : M.LinePathWellFormed) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (U : M.proposition1217UD)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noBottom : M.NoCBottomFixedEndIn U.state U.lower)
    {A : Finset M.Atom} (selected : A ⊆ M.proposition132LowerTwoConnections U) :
    M.NoCBottomFixedEndIn (U.afterFreeCut A).state (U.afterFreeCut A).lower := by
  intro p hp kind side fixed
  obtain ⟨lower, remaining⟩ := Finset.mem_inter.mp hp
  obtain ⟨n, old, removed, _, intact, _, seen⟩ :=
    M.exists_cut_ovChild_of_newlyFixed_bottom path Finset.sdiff_subset
      kind side remaining (noBottom p lower kind side) fixed
  have cut : n ∈ A := by
    by_contra absent
    exact removed (Finset.mem_sdiff.mpr ⟨old, absent⟩)
  obtain ⟨r, owner, rSide, same, _⟩ := M.exists_top_port_of_seesAtom_bottom side seen
  obtain ⟨_, b, upper, bSeen⟩ := p132_lowerTwoConnection_every_top path noTwo top noReverse
    ((p132_mem_lowerTwoConnections U n).mp (selected cut))
    ((M.mem_topPortsAt n r).mpr ⟨owner, rSide⟩)
  have bSegment : b ∈ M.segmentAtoms (M.portEdge p) := by
    rw [M.segmentAtoms_congr same]
    exact M.mem_segmentAtoms_of_seesAtom bSeen
  have different : b ≠ M.portAtom p := by
    intro equal
    exact Finset.disjoint_left.mp U.disjoint_parts (equal ▸ upper) lower
  have sees : M.SeesAtom p b := M.seesAtom_of_cAtom_bottom path side kind bSegment different
  exact p1218_not_ovParentIn_lower_upper path noReverse lower upper
    ⟨p, rfl, side, intact, different, sees⟩

/-- Every prefix of Definition 13.1(1) preserves the same geometric stage
invariant; degree-two atoms are left for the prescribed later cleanup. -/
theorem proposition1218StageOneInvariant.afterFreeCutLowerTwoConnections
    (path : M.LinePathWellFormed) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (inv : M.proposition1218StageOneInvariant hbond U)
    {A : Finset M.Atom} (selected : A ⊆ M.proposition132LowerTwoConnections U) :
    M.proposition1218StageOneInvariant hbond (U.afterFreeCut A) where
  upperForest := M.opt1_isForestIn_of_subset hbond Finset.inter_subset_left inv.upperForest
  lowerForest := M.opt1_isForestIn_of_subset hbond Finset.inter_subset_left inv.lowerForest
  noReverse := fun a ha b hb =>
    inv.noReverse a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1
  noTop := p132_lowerTwo_noTop_afterFreeCut path U inv.noReverse inv.noTop selected
  noBottom := p132_lowerTwo_noBottom_afterFreeCut path noTwo top U inv.noReverse inv.noBottom selected

end Boltzmann.Molecule.RawIncidence
