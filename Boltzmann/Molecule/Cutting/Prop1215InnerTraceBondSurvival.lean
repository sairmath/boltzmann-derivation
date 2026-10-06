module

public import Boltzmann.Molecule.Cutting.Prop1215InnerTraceStrongCleanup
public import Boltzmann.Molecule.Cutting.Prop1215ThreeC
public import Boltzmann.Molecule.Cutting.UpSigma

/-!
# Original upper bonds survive the same actual inner traces

A bond from thin-U or Y to thin-D has no segment atom in either bulk
selection. While its segment is intact, every segment atom has degree
other than two, using the two-zone MONO law and the original C/O degree
lemmas. Induction over the exact two recorded sweeps therefore retains the
whole original segment. The same cleanup's upper retention and port-form
identity transport that same bond to its remainder.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical

variable {M : RawIncidence}

private theorem segment_no_two
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {C : M.Opt1Setup} (geometry : M.Opt1Geometry C) {S : Finset M.Atom}
    (mono : M.Opt1MonoInvariant C ⟨S, .sweep⟩) {e : M.BondEdge}
    (parent : C.hbond.parentAtom e ∈ C.upTarget)
    (child : C.hbond.childAtom e ∈ C.refinement.atomsAtThin C.zetaD)
    (intact : M.SegmentIntact S e.1) {a : M.Atom} (member : a ∈ M.segmentAtoms e.1) :
    M.degreeIn S a ≠ 2 := by
  rcases Finset.mem_union.mp parent with upper | y
  · exact usv_degreeIn_ne_two M top bottom path geometry mono upper child intact member
  · cases kind : M.atomKind a with
    | C =>
        by_cases inY : a ∈ C.Ycomp
        · have four := srv_degreeIn_eq_four_of_cAtom_Ycomp M top bottom mono (intact member) inY kind
          change M.degreeIn S a = 4 at four
          omega
        · have zone : a ∈ S ∩ C.downZone :=
            Finset.mem_inter.mpr ⟨intact member, srv_segmentAtoms_subset_downZone geometry y member⟩
          have three := ord_three_le_degreeIn_cAtom path top bottom geometry y child
            mono.noBottom intact member zone kind inY
          change 3 ≤ M.degreeIn S a at three
          omega
    | O =>
        have three := ord_three_le_degreeIn_oAtom path acyclic regular top bottom geometry y child intact member kind
        omega

private theorem segment_avoids
    (path : M.LinePathWellFormed) {C : M.Opt1Setup} (geometry : M.Opt1Geometry C)
    {e : M.BondEdge} (parent : C.hbond.parentAtom e ∈ C.upTarget)
    (child : C.hbond.childAtom e ∈ C.refinement.atomsAtThin C.zetaD)
    {a : M.Atom} (member : a ∈ M.segmentAtoms e.1) : a ∉ C.outside ∧ a ∉ C.isolated := by
  rcases Finset.mem_union.mp parent with upper | y
  · exact (usv_segmentAtoms_not_mem_cuts path geometry upper child member).2.2
  · exact (opt1_downZone_not_mem_cuts C geometry
      (srv_segmentAtoms_subset_downZone geometry y member)).2.2

private theorem trace_preserves
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {C : M.Opt1Setup} (geometry : M.Opt1Geometry C)
    {A S T : Finset M.Atom} {cuts : List M.Atom}
    (trace : M.Section15MaintrDegreeTwoRun A S cuts T) {e : M.BondEdge}
    (parent : C.hbond.parentAtom e ∈ C.upTarget)
    (child : C.hbond.childAtom e ∈ C.refinement.atomsAtThin C.zetaD) :
    M.Opt1MonoInvariant C ⟨S, .sweep⟩ → M.SegmentIntact S e.1 →
      M.Opt1MonoInvariant C ⟨T, .sweep⟩ ∧ M.SegmentIntact T e.1 := by
  induction trace with
  | nil S => exact fun mono intact => ⟨mono, intact⟩
  | @cons S T n rest member degree tail ih =>
      intro mono intact
      have step : M.Opt1Step C ⟨S, .sweep⟩ {n} ⟨S.erase n, .sweep⟩ :=
        .sweepCut rfl (Finset.mem_inter.mp member).2 degree
      have nextMono := step.opt1MonoInvariant M path acyclic regular top bottom geometry mono
      rw [Finset.erase_eq] at nextMono
      apply ih nextMono
      intro a inSegment
      refine Finset.mem_sdiff.mpr ⟨intact inSegment, ?_⟩
      intro removed
      have equal := Finset.mem_singleton.mp removed
      subst a
      exact segment_no_two path acyclic regular top bottom geometry mono parent child intact inSegment degree

private theorem bulk_mono
    (path : M.LinePathWellFormed) {C : M.Opt1Setup} (geometry : M.Opt1Geometry C)
    (S E : Finset M.Atom)
    (upOutside : ∀ a ∈ C.upZone, a ∉ E) (downOutside : ∀ a ∈ C.downZone, a ∉ E)
    (mono : M.Opt1MonoInvariant C ⟨S, .sweep⟩) :
    M.Opt1MonoInvariant C ⟨S \ E, .sweep⟩ := by
  exact ⟨M.opt1NoCTop_off_zone path Finset.sdiff_subset geometry.topSegment
    (fun a zone alive => Finset.mem_sdiff.mpr ⟨alive, upOutside a zone⟩) mono.noTop,
    M.opt1NoCBottom_off_zone path Finset.sdiff_subset geometry.bottomSegment
    (fun a zone alive => Finset.mem_sdiff.mpr ⟨alive, downOutside a zone⟩) mono.noBottom⟩

/-- Every specified original bond from thin-U or Y to thin-D survives
both exact inner sweeps and the intervening actual bulk selections. -/
theorem q1215_inner_traces_upper_bond_survives
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (full : M.IsFull) {C : M.Opt1Setup} (geometry : M.Opt1Geometry C)
    {S T : Finset M.Atom} {cuts closingCuts : List M.Atom}
    (first : M.Section15MaintrDegreeTwoRun (Finset.univ \ C.outside) (Finset.univ \ C.outside) cuts S)
    (last : M.Section15MaintrDegreeTwoRun (S \ C.isolated) (S \ C.isolated) closingCuts T)
    (e : M.BondEdge) (parent : C.hbond.parentAtom e ∈ C.upTarget)
    (child : C.hbond.childAtom e ∈ C.refinement.atomsAtThin C.zetaD) :
    M.SegmentIntact T e.1 := by
  have oldFree (p : M.Port) : M.portForm Finset.univ p ≠ .nonemptyEnd .fixed := by
    rw [M.portForm_univ]
    exact M.isFull_iff_no_fixedEnd.mp full _
  have initial : M.Opt1MonoInvariant C ⟨Finset.univ, .sweep⟩ :=
    ⟨fun p _ _ _ => oldFree p, fun p _ _ _ => oldFree p⟩
  have outsideMono := bulk_mono path geometry Finset.univ C.outside
    (fun a member => (opt1_upZone_not_mem_cuts C geometry member).2.2.1)
    (fun a member => (opt1_downZone_not_mem_cuts C geometry member).2.2.1) initial
  have outsideIntact : M.SegmentIntact (Finset.univ \ C.outside) e.1 := by
    intro a member
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (segment_avoids path geometry parent child member).1⟩
  obtain ⟨firstMono, firstIntact⟩ := trace_preserves path acyclic regular top bottom geometry first
    parent child outsideMono outsideIntact
  have isolatedMono := bulk_mono path geometry S C.isolated
    (fun a member => (opt1_upZone_not_mem_cuts C geometry member).2.2.2)
    (fun a member => (opt1_downZone_not_mem_cuts C geometry member).2.2.2) firstMono
  have isolatedIntact : M.SegmentIntact (S \ C.isolated) e.1 := by
    intro a member
    exact Finset.mem_sdiff.mpr ⟨firstIntact member, (segment_avoids path geometry parent child member).2⟩
  exact (trace_preserves path acyclic regular top bottom geometry last parent child isolatedMono isolatedIntact).2

/-- The same specified original upper bond remains intact after the
same cleanup, using its generated upper retention and exact port forms. -/
theorem q1215_inner_traces_upper_bond_cleanup_survives
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (full : M.IsFull) {C : M.Opt1Setup} (geometry : M.Opt1Geometry C)
    {S T : Finset M.Atom} {cuts closingCuts : List M.Atom}
    (first : M.Section15MaintrDegreeTwoRun (Finset.univ \ C.outside) (Finset.univ \ C.outside) cuts S)
    (last : M.Section15MaintrDegreeTwoRun (S \ C.isolated) (S \ C.isolated) closingCuts T)
    (R : M.proposition1217Run) (keep : C.upSet T ⊆ R.remaining)
    (forms : ∀ p : M.Port, M.portAtom p ∈ R.remaining → M.portForm R.remaining p = M.portForm T p)
    (e : M.BondEdge) (parent : C.hbond.parentAtom e ∈ C.upTarget)
    (child : C.hbond.childAtom e ∈ C.refinement.atomsAtThin C.zetaD) :
    M.SegmentIntact R.remaining e.1 ∧ C.hbond.parentAtom e ∈ C.upSet T := by
  have intact := q1215_inner_traces_upper_bond_survives path acyclic regular top bottom full geometry
    first last e parent child
  have oldParent : C.hbond.parentAtom e ∈ C.upSet T := by
    rw [opt1_upSet_eq]
    exact Finset.mem_union_left _ (Finset.mem_inter.mpr
      ⟨intact (tc15_parentAtom_mem_segmentAtoms C.hbond e), parent⟩)
  have oldPortIntact : M.SegmentIntact T (M.portEdge (C.hbond.portOnSide e .bottom)) := by
    simpa only [C.hbond.portEdge_portOnSide] using intact
  have oldForm : M.portForm T (C.hbond.portOnSide e .bottom) = .bond := by
    rw [M.portForm_of_intact oldPortIntact, C.hbond.portEdge_portOnSide]
    exact e.2
  have currentForm : M.portForm R.remaining (C.hbond.portOnSide e .bottom) = .bond :=
    (forms _ (keep oldParent)).trans oldForm
  refine ⟨?_, oldParent⟩
  have bond := (M.portForm_eq_bond_iff R.remaining (C.hbond.portOnSide e .bottom)).mp currentForm
  simpa only [C.hbond.portEdge_portOnSide] using bond.1

end Boltzmann.Molecule.RawIncidence
