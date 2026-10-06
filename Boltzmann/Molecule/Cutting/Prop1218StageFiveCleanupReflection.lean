module

public import Boltzmann.Molecule.Cutting.Prop1218StageFiveX0Cleanup
public import Boltzmann.Molecule.DeletedClusterGraph
public import Boltzmann.Molecule.Cutting.Prop122Three

/-!
# Original X0 reflects every C-atom cut by Stage 5 cleanup

An O-atom of degree two cannot break a still-intact segment containing a
different surviving atom. Track this fact through the literal cleanup trace.
At a C-atom, every new fixed bottom port therefore reflects a child in the
original lower or X0 set. The original degree and new fixed-port count then
put each degree-two C-cut in X0. In particular X1 survives the same trace.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

private def protectedSegments (U : M.proposition1217UD) (T : Finset M.Atom) : Prop :=
  ∀ a ∈ T, M.atomKind a = .C → ∀ p : M.Port, M.portAtom p = a →
    M.SegmentIntact U.state (M.portEdge p) →
    (∀ b ∈ M.proposition1218MainudX0 U ∪ U.lower, b ∉ M.segmentAtoms (M.portEdge p)) →
    M.SegmentIntact T (M.portEdge p)

private theorem newly_fixed_reaches
    (path : M.LinePathWellFormed) (U : M.proposition1217UD)
    {T : Finset M.Atom} (inside : T ⊆ U.upper)
    (noTop : M.NoCTopFixedEndIn T T) (safe : protectedSegments U T)
    {a : M.Atom} (alive : a ∈ T) (kind : M.atomKind a = .C)
    (notX0 : a ∉ M.proposition1218MainudX0 U)
    {p : M.Port} (newly : p ∈ M.newlyFixedPortsAt U.state T a) :
    p ∈ M.bottomPortsAt a ∧ M.SegmentIntact U.state (M.portEdge p) ∧
      ∃ b ∈ M.proposition1218MainudX0 U ∪ U.lower, b ≠ a ∧ M.SeesAtom p b := by
  classical
  obtain ⟨owner, old, fixed⟩ := (M.mem_newlyFixedPortsAt _ _ _ _).mp newly
  have side : M.portSide p = .bottom := by
    cases side : M.portSide p with
    | bottom => rfl
    | top => exact False.elim (noTop p (owner ▸ alive) (owner ▸ kind) side fixed)
  obtain ⟨intact, broken, _, _, _, _⟩ := M.exists_cut_atom_of_mem_newlyFixedPortsAt
    (inside.trans (proposition1217_upper_subset_state U)) newly
  have hit : ∃ b ∈ M.proposition1218MainudX0 U ∪ U.lower, b ∈ M.segmentAtoms (M.portEdge p) := by
    by_contra none
    push Not at none
    exact broken (safe a alive kind p owner intact none)
  obtain ⟨b, target, onSegment⟩ := hit
  have distinct : b ≠ a := by
    intro equal
    rw [equal] at target
    rcases Finset.mem_union.mp target with inX0 | lower
    · exact notX0 inX0
    · exact Finset.disjoint_left.mp U.disjoint_parts (inside alive) lower
  exact ⟨(M.mem_bottomPortsAt a p).mpr ⟨owner, side⟩, intact, b, target, distinct,
    M.seesAtom_of_cAtom_bottom path side (owner ▸ kind) onSegment
      (fun equal => distinct (equal.trans owner))⟩

private theorem c_cut_mem_x0
    (path : M.LinePathWellFormed) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (U : M.proposition1217UD) (originalNoTwo : ∀ a ∈ U.upper, M.degreeIn U.state a ≠ 2)
    {T : Finset M.Atom} (inside : T ⊆ U.upper)
    (noTop : M.NoCTopFixedEndIn T T) (safe : protectedSegments U T)
    {a : M.Atom} (alive : a ∈ T) (kind : M.atomKind a = .C)
    (degree : M.degreeIn T a = 2) : a ∈ M.proposition1218MainudX0 U := by
  classical
  by_contra notX0
  have law := M.degreeIn_add_card_newlyFixedPortsAt path regular
    (inside.trans (proposition1217_upper_subset_state U)) alive
  have total := M.degreeIn_add_card_fixedPortsIn top bottom U.state a
  have notTwo := originalNoTwo a (inside alive)
  have oldDegree : M.degreeIn U.state a = 3 ∨ M.degreeIn U.state a = 4 := by omega
  have addRule (rule : (M.degreeIn U.state a = 3 ∧
      ∃ b ∈ M.proposition1218MainudX0 U ∪ U.lower, M.OvParentIn U.state a b) ∨
        M.proposition1218MainudTwoChildren U.state (M.proposition1218MainudX0 U ∪ U.lower) a) : False := by
    apply notX0
    rw [← p1218_mainud_x0_fixed U]
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨inside alive, kind, rule⟩)
  rcases oldDegree with three | four
  · have positive : 0 < (M.newlyFixedPortsAt U.state T a).card := by omega
    obtain ⟨p, newly⟩ := Finset.card_pos.mp positive
    obtain ⟨hp, intact, b, target, distinct, sees⟩ :=
      newly_fixed_reaches path U inside noTop safe alive kind notX0 newly
    obtain ⟨owner, side⟩ := (M.mem_bottomPortsAt a p).mp hp
    exact addRule (Or.inl ⟨three, b, target, p, owner, side, intact, distinct, sees⟩)
  · have count : (M.newlyFixedPortsAt U.state T a).card = 2 := by omega
    obtain ⟨p, q, distinct, ports⟩ := Finset.card_eq_two.mp count
    have hp : p ∈ M.newlyFixedPortsAt U.state T a := by rw [ports]; simp
    have hq : q ∈ M.newlyFixedPortsAt U.state T a := by rw [ports]; simp
    obtain ⟨pBottom, ip, b, hb, _, pb⟩ :=
      newly_fixed_reaches path U inside noTop safe alive kind notX0 hp
    obtain ⟨qBottom, iq, c, hc, _, qc⟩ :=
      newly_fixed_reaches path U inside noTop safe alive kind notX0 hq
    have lines : M.lineOfEdge (M.portEdge p) ≠ M.lineOfEdge (M.portEdge q) := by
      intro same
      obtain ⟨_, serialP⟩ := path.exists_serialAt_portEdge pBottom
      obtain ⟨_, serialQ⟩ := path.exists_serialAt_portEdge qBottom
      have edges := M.serialAt_edges_eq_of_same_atom_line path same rfl serialP serialQ
      exact distinct (M.eq_of_portEdge_eq_of_portSide_eq path edges.1
        (((M.mem_bottomPortsAt a p).mp pBottom).2.trans ((M.mem_bottomPortsAt a q).mp qBottom).2.symm))
    exact addRule (Or.inr ⟨p, pBottom, q, qBottom, lines, ⟨ip, b, hb, pb⟩, iq, c, hc, qc⟩)

/-- Cutting a degree-two O-atom does not break an intact segment incident
to a distinct retained atom. The serial fixed partner would otherwise be
both fixed and nonfixed on the same intact segment. -/
theorem p1218_stageFive_o_two_segment
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) {T : Finset M.Atom}
    {n a : M.Atom} (member : n ∈ T) (kind : M.atomKind n = .O)
    (degree : M.degreeIn T n = 2) (different : n ≠ a)
    {e : M.Edge} (intact : M.SegmentIntact T e) (onSegment : a ∈ M.segmentAtoms e) :
    M.SegmentIntact (T \ {n}) e := by
  classical
  have untouched : n ∉ M.segmentAtoms e := by
    intro nSegment
    obtain ⟨r, owner, same⟩ := (M.mem_segmentAtoms e n).mp nSegment
    have nonfixed := M.portForm_ne_fixed_on_segment path regular intact
      nSegment onSegment different same
    obtain ⟨p, serial, fixed⟩ := M.serialPartner_fixed_of_degreeIn_two path acyclic regular
      top bottom member kind degree owner nonfixed
    have pSame := same.trans (M.sameMaximalOvSegment_of_serialPortsAt (owner ▸ kind) serial)
    exact M.portForm_ne_fixed_on_segment path regular intact nSegment onSegment different pSame fixed
  intro b segment
  refine Finset.mem_sdiff.mpr ⟨intact segment, ?_⟩
  intro removed
  exact untouched ((Finset.mem_singleton.mp removed) ▸ segment)

private theorem cleanup_reflection
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (U : M.proposition1217UD)
    (originalNoTwo : ∀ a ∈ U.upper, M.degreeIn U.state a ≠ 2)
    {S T : Finset M.Atom} {cuts : List M.Atom}
    (trace : M.Section15MaintrDegreeTwoRun U.upper S cuts T) :
    S ⊆ U.upper → M.NoCTopFixedEndIn S S → protectedSegments U S →
      (∀ a ∈ cuts.toFinset, M.atomKind a = .C → a ∈ M.proposition1218MainudX0 U) ∧
      protectedSegments U T ∧ M.NoCTopFixedEndIn T T := by
  classical
  induction trace with
  | nil S =>
      intro _ noTop safe
      exact ⟨by simp, safe, noTop⟩
  | @cons S T n rest member degree tail ih =>
      intro inside noTop safe
      have alive := (Finset.mem_inter.mp member).2
      have nC (kind : M.atomKind n = .C) : n ∈ M.proposition1218MainudX0 U :=
        c_cut_mem_x0 path regular top bottom U originalNoTwo inside noTop safe alive kind degree
      have nextNoTop : M.NoCTopFixedEndIn (S \ {n}) (S \ {n}) := by
        simpa only [Finset.sdiff_singleton_eq_erase] using
          M.opt1NoCTopFixedEndIn_erase path acyclic regular top bottom
            (Finset.Subset.refl S) alive degree noTop
      have nextSafe : protectedSegments U (S \ {n}) := by
        intro a aNext kind p owner initial avoid
        have aNow := (Finset.mem_sdiff.mp aNext).1
        have intact := safe a aNow kind p owner initial avoid
        cases nKind : M.atomKind n with
        | C =>
            intro b segment
            refine Finset.mem_sdiff.mpr ⟨intact segment, ?_⟩
            intro removed
            exact avoid n (Finset.mem_union_left _ (nC nKind))
              ((Finset.mem_singleton.mp removed) ▸ segment)
        | O =>
            have different : n ≠ a := by
              intro equal
              exact (Finset.mem_sdiff.mp aNext).2 (by simp [equal])
            exact p1218_stageFive_o_two_segment path acyclic regular top bottom alive nKind degree
              different intact (owner ▸ M.portAtom_mem_segmentAtoms p)
      obtain ⟨tailCuts, tailSafe, tailNoTop⟩ :=
        ih (Finset.sdiff_subset.trans inside) nextNoTop nextSafe
      refine ⟨?_, tailSafe, tailNoTop⟩
      intro a cut kind
      rw [List.toFinset_cons, Finset.mem_insert] at cut
      rcases cut with rfl | cut
      · exact nC kind
      · exact tailCuts a cut kind

private theorem initial_protected (U : M.proposition1217UD) : protectedSegments U U.upper := by
  classical
  intro _ _ _ p _ intact avoid b segment
  have member : b ∈ U.upper ∪ U.lower := U.union_eq.symm ▸ intact segment
  rcases Finset.mem_union.mp member with upper | lower
  · exact upper
  · exact False.elim (avoid b (Finset.mem_union_right _ lower) segment)

/-- On the same actual cleanup trace starting after the lower free cut,
every removed C-atom is in original X0 and every original X1 atom survives. -/
theorem p1218_stageFive_cleanup_C_cuts
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (U : M.proposition1217UD)
    (originalNoTwo : ∀ a ∈ U.upper, M.degreeIn U.state a ≠ 2)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noTop : M.NoCTopFixedEndIn U.state U.upper)
    {T : Finset M.Atom} {cuts : List M.Atom}
    (trace : M.Section15MaintrDegreeTwoRun U.upper U.upper cuts T) :
    (∀ a ∈ cuts.toFinset, M.atomKind a = .C → a ∈ M.proposition1218MainudX0 U) ∧
      M.proposition1218MainudX1 U ⊆ T := by
  classical
  have reflected := cleanup_reflection path acyclic regular top bottom U originalNoTwo trace
    (Finset.Subset.refl _) (p1218_noTop_upper path noReverse noTop) (initial_protected U)
  refine ⟨reflected.1, ?_⟩
  intro a selected
  obtain ⟨upper, kind, notX0, _⟩ := Finset.mem_filter.mp selected
  rw [trace.remaining_eq]
  exact Finset.mem_sdiff.mpr ⟨upper, fun cut => notX0 (reflected.1 a cut kind)⟩

/-- At the end of a terminal trace, the degree-three C-atoms are precisely
the surviving original X1 atoms. Both directions refer to original X1. -/
theorem p1218_stageFive_cleanup_degreeThree_C_iff
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (U : M.proposition1217UD)
    (originalNoTwo : ∀ a ∈ U.upper, M.degreeIn U.state a ≠ 2)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noTop : M.NoCTopFixedEndIn U.state U.upper)
    {T : Finset M.Atom} {cuts : List M.Atom}
    (trace : M.Section15MaintrDegreeTwoRun U.upper U.upper cuts T)
    (terminal : ∀ a ∈ T, M.degreeIn T a ≠ 2)
    {a : M.Atom} (alive : a ∈ T) (kind : M.atomKind a = .C) :
    M.degreeIn T a = 3 ↔ a ∈ M.proposition1218MainudX1 U := by
  classical
  obtain ⟨_, safe, finalNoTop⟩ := cleanup_reflection path acyclic regular top bottom U originalNoTwo trace
    (Finset.Subset.refl _) (p1218_noTop_upper path noReverse noTop) (initial_protected U)
  have inside : T ⊆ U.upper := trace.remaining_subset
  have notX0 : a ∉ M.proposition1218MainudX0 U := by
    intro inX0
    exact (Finset.mem_sdiff.mp
      (p1218_stageFive_x0_removed path regular top bottom U inside finalNoTop terminal inX0)).2 alive
  constructor
  · intro degree
    refine Finset.mem_filter.mpr ⟨inside alive, kind, notX0, ?_⟩
    have law := M.degreeIn_add_card_newlyFixedPortsAt path regular
      (inside.trans (proposition1217_upper_subset_state U)) alive
    have total := M.degreeIn_add_card_fixedPortsIn top bottom U.state a
    by_cases three : M.degreeIn U.state a = 3
    · exact Or.inl three
    · have positive : 0 < (M.newlyFixedPortsAt U.state T a).card := by omega
      obtain ⟨p, newly⟩ := Finset.card_pos.mp positive
      obtain ⟨hp, intact, b, target, distinct, sees⟩ :=
        newly_fixed_reaches path U inside finalNoTop safe alive kind notX0 newly
      obtain ⟨owner, side⟩ := (M.mem_bottomPortsAt a p).mp hp
      exact Or.inr ⟨b, target, p, owner, side, intact, distinct, sees⟩
  · intro selected
    exact p1218_stageFive_retained_x1_three path regular top bottom U inside
      finalNoTop terminal selected alive

/-- A single actual Stage 5 upper cleanup produces the complete C-atom
classification: its removed C-atoms are exactly original X0, and its final
degree-three C-atoms are exactly original X1, with no supplied terminal
classification, survival certificate, or output count. -/
theorem p1218_stageFive_upper_cleanup_classification
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (U : M.proposition1217UD)
    (originalNoTwo : ∀ a ∈ U.upper, M.degreeIn U.state a ≠ 2)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noTop : M.NoCTopFixedEndIn U.state U.upper) :
    ∃ (cuts : List M.Atom) (R : M.proposition1217Run),
      M.Section15MaintrDegreeTwoRun U.upper U.upper cuts R.remaining ∧
      cuts.Nodup ∧ R.start = U.state \ U.lower ∧ R.remaining = U.upper \ cuts.toFinset ∧
      R.steps = M.proposition1218DegreeTwoSteps U.upper cuts ∧
      (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2) ∧ R.fourCount = 0 ∧
      M.NoCTopFixedEndIn R.remaining R.remaining ∧
      (∀ a ∈ R.remaining, M.degreeIn R.remaining a ≠ 2) ∧
      M.proposition1218MainudX0 U = cuts.toFinset.filter (fun a => M.atomKind a = .C) ∧
      M.proposition1218MainudX1 U = R.remaining.filter
        (fun a => M.atomKind a = .C ∧ M.degreeIn R.remaining a = 3) := by
  classical
  obtain ⟨cuts, R, trace, nodup, start, remaining, steps, shapes, four, finalNoTop,
    terminal, removed, retained⟩ :=
    p1218_stageFive_upper_cleanup_x0 path acyclic regular top bottom U noReverse noTop
  have sameTrace : M.Section15MaintrDegreeTwoRun U.upper U.upper cuts R.remaining := remaining.symm ▸ trace
  obtain ⟨cCuts, x1Alive⟩ := p1218_stageFive_cleanup_C_cuts path acyclic regular top bottom U
    originalNoTwo noReverse noTop sameTrace
  refine ⟨cuts, R, sameTrace, nodup, start, remaining, steps, shapes, four, finalNoTop, terminal, ?_, ?_⟩
  · ext a
    constructor
    · intro inX0
      exact Finset.mem_filter.mpr ⟨removed inX0, ((p1218_mainud_sets_properties U).1 a inX0).2⟩
    · intro cut
      exact cCuts a (Finset.mem_filter.mp cut).1 (Finset.mem_filter.mp cut).2
  · ext a
    constructor
    · intro inX1
      have alive := x1Alive inX1
      exact Finset.mem_filter.mpr ⟨alive, ((p1218_mainud_sets_properties U).2.1 a inX1).2,
        retained a inX1 alive⟩
    · intro member
      obtain ⟨alive, kind, degree⟩ := Finset.mem_filter.mp member
      exact (p1218_stageFive_cleanup_degreeThree_C_iff path acyclic regular top bottom U
        originalNoTwo noReverse noTop sameTrace terminal alive kind).mp degree

end Boltzmann.Molecule.RawIncidence
