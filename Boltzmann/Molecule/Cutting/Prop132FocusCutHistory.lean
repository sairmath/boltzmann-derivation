module

public import Boltzmann.Molecule.Cutting.Prop132FocusFixedTop
public import Boltzmann.Molecule.Cutting.Prop132UpperFocusRun
public import Boltzmann.Molecule.Cutting.Prop132PairRetention

/-!
# Actual focus-cut history and the crossing atom's degree

The literal focus trace removes upper atoms only from its frozen focus;
all partners belong to the original lower connection set. Every recorded
whole state retains that history. The source forest bounds C fixed top
ports, while the ordinary O serial-port law rules out degree two on an
intact crossing. A later highest crossing atom therefore has degree three.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

private theorem removed_trans {S T V D : Finset M.Atom}
    (first : S \ T ⊆ D) (second : T \ V ⊆ D) : S \ V ⊆ D := by
  intro a member
  obtain ⟨aS, notV⟩ := Finset.mem_sdiff.mp member
  by_cases aT : a ∈ T
  · exact second (Finset.mem_sdiff.mpr ⟨aT, notV⟩)
  · exact first (Finset.mem_sdiff.mpr ⟨aS, aT⟩)

/-- The actual focus trace retains deletion history at every recorded
state, with its highest choice and prescribed cut. Only focus atoms and
original lower partners can have been removed. -/
theorem proposition132UpperFocusTrace.cut_history
    {source : M.proposition1217UD} {F S T : Finset M.Atom}
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition132UpperFocusTrace source F S steps T) :
    T ⊆ S ∧ S \ T ⊆ F ∪ source.lower ∧
      ∀ sa ∈ steps, sa.1 ⊆ S ∧ S \ sa.1 ⊆ F ∪ source.lower ∧
        ∃ m, M.IsHighestIn (F ∩ sa.1) m ∧ M.proposition132UpperCut source sa.1 m sa.2 := by
  classical
  induction trace with
  | nil _ => exact ⟨Finset.Subset.refl _, by simp, by simp⟩
  | @cons S T B m steps highest cut tail ih =>
      have cutCover : B ⊆ F ∪ source.lower := by
        have mFocus := (Finset.mem_inter.mp highest.1).1
        cases cut with
        | single _ => exact Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ mFocus)
        | @pair k _ member _ _ =>
            exact Finset.insert_subset_iff.mpr ⟨Finset.mem_union_left _ mFocus,
              Finset.singleton_subset_iff.mpr (Finset.mem_union_right _
                (p132_connections_subset_lower source (Finset.mem_inter.mp member).1))⟩
      have first : S \ (S \ B) ⊆ F ∪ source.lower := by
        intro a member
        obtain ⟨alive, gone⟩ := Finset.mem_sdiff.mp member
        apply cutCover
        by_contra notCut
        exact gone (Finset.mem_sdiff.mpr ⟨alive, notCut⟩)
      refine ⟨ih.1.trans Finset.sdiff_subset, removed_trans first ih.2.1, ?_⟩
      intro sa member
      rcases List.mem_cons.mp member with equal | rest
      · subst sa
        exact ⟨Finset.Subset.refl _, by simp, m, highest, cut⟩
      · obtain ⟨subset, history, selected⟩ := ih.2.2 sa rest
        exact ⟨subset.trans Finset.sdiff_subset, removed_trans first history, selected⟩

/-- Restrict the literal trace history to the original phase upper layer.
Original lower partners cannot remove any upper atom outside the focus. -/
theorem p132_focus_trace_removed_upper
    {source base : M.proposition1217UD} {n : M.Atom} {T : Finset M.Atom}
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (upper : base.upper ⊆ source.upper)
    (trace : M.proposition132UpperFocusTrace source (M.proposition132UpperFocus base n) base.state steps T) :
    base.upper \ T ⊆ M.proposition132UpperFocus base n ∧
      ∀ sa ∈ steps, base.upper \ sa.1 ⊆ M.proposition132UpperFocus base n := by
  have history := trace.cut_history
  have restrict {V : Finset M.Atom}
      (removed : base.state \ V ⊆ M.proposition132UpperFocus base n ∪ source.lower) :
      base.upper \ V ⊆ M.proposition132UpperFocus base n := by
    intro a member
    obtain ⟨aUpper, gone⟩ := Finset.mem_sdiff.mp member
    exact (Finset.mem_union.mp (removed (Finset.mem_sdiff.mpr
      ⟨proposition1217_upper_subset_state base aUpper, gone⟩))).resolve_right
        (fun lower => Finset.disjoint_left.mp source.disjoint_parts (upper aUpper) lower)
  exact ⟨restrict history.2.1, fun sa member => restrict (history.2.2 sa member).2.1⟩

/-- An ordinary O-atom on an intact segment containing another atom has
degree at least three. Serial partners exclude degree two directly. -/
theorem p132_O_crossing_degree_ge_three
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {S : Finset M.Atom} {p x : M.Atom} (kind : M.atomKind p = .O) (different : x ≠ p)
    {e : M.Edge} (intact : M.SegmentIntact S e)
    (pSegment : p ∈ M.segmentAtoms e) (xSegment : x ∈ M.segmentAtoms e) :
    3 ≤ M.degreeIn S p := by
  classical
  have alive := intact pSegment
  have noBottom : M.NoCBottomFixedEndIn S {p} := by
    intro r member isC
    have pC : M.atomKind p = .C := (Finset.mem_singleton.mp member) ▸ isC
    rw [kind] at pC
    cases pC
  have lower := M.opt1_two_le_degreeIn path acyclic regular top bottom alive
    (Finset.mem_singleton_self p) noBottom
  have notTwo : M.degreeIn S p ≠ 2 := by
    intro degree
    obtain ⟨r, owner, same⟩ := (M.mem_segmentAtoms e p).mp pSegment
    have nonfixed := M.portForm_ne_fixed_on_segment path regular intact xSegment pSegment different same
    obtain ⟨q, serial, fixed⟩ := M.serialPartner_fixed_of_degreeIn_two
      path acyclic regular top bottom alive kind degree owner nonfixed
    have qSame := same.trans (M.sameMaximalOvSegment_of_serialPortsAt (owner ▸ kind) serial)
    exact M.portForm_ne_fixed_on_segment path regular intact xSegment pSegment different qSame fixed
  omega

/-- Both original C/O cases give the crossing degree lower bound from
actual phase deletion geometry and the original upper forest. -/
theorem p132_focus_crossing_degree_ge_three
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (hbond : M.BondOrientationWellFormed)
    {U : M.proposition1217UD} (forest : M.IsForestIn hbond U.upper)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noTop : M.NoCTopFixedEndIn U.state U.upper)
    {T : Finset M.Atom} (subset : T ⊆ U.state) {n : M.Atom}
    (anchor : n ∈ U.upper) (removed : U.upper \ T ⊆ M.proposition132UpperFocus U n)
    {p x : M.Atom} (upper : p ∈ U.upper) (different : x ≠ p)
    (noBottom : M.NoCBottomFixedEndIn T {p}) {e : M.Edge}
    (intact : M.SegmentIntact T e) (pSegment : p ∈ M.segmentAtoms e) (xSegment : x ∈ M.segmentAtoms e) :
    3 ≤ M.degreeIn T p := by
  cases kind : M.atomKind p with
  | C =>
      exact p132_focus_C_degree_ge_three path acyclic noTwo top bottom hbond forest noReverse
        noTop subset anchor removed upper (intact pSegment) kind noBottom
  | O =>
      exact p132_O_crossing_degree_ge_three path acyclic regular top bottom kind different
        intact pSegment xSegment

/-- A later highest crossing cut has exactly degree three, using its
actual frozen-focus history for the lower bound and its missing live
parent for the upper bound. -/
theorem p132_highest_focus_crossing_degree_three
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (hbond : M.BondOrientationWellFormed)
    {U : M.proposition1217UD} (forest : M.IsForestIn hbond U.upper)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noTop : M.NoCTopFixedEndIn U.state U.upper)
    {T : Finset M.Atom} (subset : T ⊆ U.state) {n p x : M.Atom}
    (anchor : n ∈ U.upper) (removed : U.upper \ T ⊆ M.proposition132UpperFocus U n)
    (notAnchor : p ≠ n) (highest : M.IsHighestIn (M.proposition132UpperFocus U n ∩ T) p)
    (different : x ≠ p) (noBottom : M.NoCBottomFixedEndIn T {p}) {e : M.Edge}
    (intact : M.SegmentIntact T e) (pSegment : p ∈ M.segmentAtoms e) (xSegment : x ∈ M.segmentAtoms e) :
    M.degreeIn T p = 3 := by
  have upper := (Finset.mem_inter.mp (Finset.mem_inter.mp highest.1).1).1
  have lower := p132_focus_crossing_degree_ge_three path acyclic regular noTwo top bottom hbond
    forest noReverse noTop subset anchor removed upper different noBottom intact pSegment xSegment
  have bounded := p132_highest_nonanchor_degree_le_three path top bottom noReverse notAnchor highest
  omega

end Boltzmann.Molecule.RawIncidence
