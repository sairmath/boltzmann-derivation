module

public import Boltzmann.Molecule.Cutting.Prop1218StageFiveRegionClosure
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoRemoteCharge

/-!
# Real chronological contacts from the same upper region execution

Every original remote marked component is assigned its first actual cut of
its attachment segment. The same original upper trace gives the exact good
closure endpoint, confinement and source actions. At first contact the cut
is a real 33A pair or an old-four/current-two singleton in the region.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Original upper geometry and the actual region trace construct the real
first-contact record; no endpoint, confinement or contact oracle is assumed. -/
theorem p1218_stageFive_region_remote_contact_exists
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {S A : Finset M.Atom}
    (forest : M.IsForestIn hbond S) (hA : A ⊆ S) (nonempty : A.Nonempty)
    (originalConnected : ∀ x y : M.AtomIn A, M.PostCutSameComponentWithin S A x y)
    (noTop : M.NoCTopFixedEndIn S S) (ready : ∀ a ∈ S, M.degreeIn S a ≠ 2)
    (R : M.proposition1217Run) (start : R.start = S)
    (trace : M.proposition1218StageFiveRegionTrace S A S R.steps R.remaining)
    (exhausted : A ∩ R.remaining = ∅)
    (c : ↥(M.proposition1218StageTwoRemoteComponents S S A)) :
    Nonempty (M.proposition1218StageTwoRemoteContact S S A R c) := by
  classical
  let U : M.proposition1217UD := ⟨S, ∅, S, Finset.empty_union S, Finset.disjoint_empty_left S⟩
  have hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b := by
    intro _ _ b empty
    exact False.elim (Finset.notMem_empty b empty)
  obtain ⟨finish, confined, _, _⟩ := p1218_stageFive_regionRun_closure hpath hacyclic
    hreg htop hbottom hnoTwo hbond forest hA nonempty originalConnected noTop ready
    R start trace exhausted
  have actions := (p1218_stageFive_regionTrace_actions hpath hacyclic hreg htop hbottom
    hnoTwo trace noTop).1
  let data := M.proposition1218StageTwoRemoteChoice S S A c
  have connected : ∀ x y : M.AtomIn A,
      M.proposition1218SameOvComponentWithin S A x y :=
    fun x y => p1218_postCutSameComponent_ovConnected hpath (originalConnected x y)
  have markLower := p1218_stageTwoDegreeThree_subset S S data.mark.2
  have markBoundary : data.mark.1 ∈
      M.proposition1218StageTwoOvBoundary S S A :=
    (p1218_mem_stageTwoOvBoundary S S A data.mark.1).mpr
      ⟨Finset.mem_sdiff.mpr ⟨markLower, data.mark_outside⟩,
        data.regionAtom, data.region_mem, data.adjacent⟩
  have meets : ∃ a ∈ A, a ∈ M.segmentAtoms data.edge :=
    ⟨data.regionAtom, data.region_mem, data.region_mem_segment⟩
  have hit : (M.segmentAtoms data.edge ∩ (R.start \ R.remaining)).Nonempty := by
    refine ⟨data.regionAtom, Finset.mem_inter.mpr ⟨data.region_mem_segment, ?_⟩⟩
    rw [start, finish]
    exact Finset.mem_sdiff.mpr
      ⟨hA data.region_mem, fun remains =>
        (Finset.mem_sdiff.mp remains).2
          (p1218_subset_goodClosure S S A data.region_mem)⟩
  have originalIntact : M.SegmentIntact R.start data.edge := start.symm ▸ data.intact
  obtain ⟨before, sa, after, pieces, touch, earlier, state, intact⟩ :=
    p1218_run_segment_firstTouch R originalIntact hit
  have recorded : sa ∈ R.steps := by
    rw [pieces]
    exact List.mem_append_right _ List.mem_cons_self
  have degreeAt (q : M.Atom)
      (boundary : q ∈ M.proposition1218StageTwoOvBoundary S S A)
      (segment : q ∈ M.segmentAtoms data.edge) :
      M.degreeIn sa.1 q = M.degreeIn S q := by
    exact p1218_remoteComponent_degree_at_firstTouch hpath hreg hnoTwo hbond (U := U) forest hno
      hA nonempty connected ready boundary data.intact segment meets R start actions
      pieces earlier state intact (p1218_boundaryComponent_self
        (p1218_stageTwoOvBoundary_subset S S A boundary))
  have markDegree : M.degreeIn sa.1 data.mark.1 = 3 :=
    (degreeAt data.mark.1 markBoundary data.mark_mem_segment).trans
      (Finset.mem_filter.mp data.mark.2).2
  have oldFour {a : M.Atom} (member : a ∈ A)
      (segment : a ∈ M.segmentAtoms data.edge) : M.degreeIn S a = 4 := by
    have degrees := p1218_stageFive_terminal_degrees hpath hacyclic hreg htop hbottom
      noTop ready (hA member)
    have notThree : M.degreeIn S a ≠ 3 := by
      intro three
      exact p1218_remoteAttachment_no_region_mark hpath c.2 data
        (Finset.mem_inter.mpr ⟨member,
          (p1218_mem_stageTwoDegreeThree S S a).mpr ⟨hA member, three⟩⟩) segment
    omega
  have classification : M.PieceIsThirtyThreeA sa.1 sa.2 ∨
      M.proposition1218StageTwoRemoteException S A sa.1 sa.2 := by
    have source := actions sa recorded
    generalize cutEq : sa.2 = cutSet at source
    rw [cutEq] at touch
    cases source with
    | @single m selected member degree noPair _ =>
        have mSegment : m ∈ M.segmentAtoms data.edge := by
          obtain ⟨a, ha⟩ := touch
          obtain ⟨cut, segment⟩ := Finset.mem_inter.mp ha
          exact Finset.mem_singleton.mp cut ▸ segment
        have two : M.degreeIn sa.1 m = 2 := by
          rcases degree with two | three
          · exact two
          · have ne : data.mark.1 ≠ m := fun equal => data.mark_outside (equal ▸ selected)
            have adjacent := M.ovParentIn_or_of_common_segment hpath intact
              data.mark_mem_segment mSegment ne
            exact False.elim (noPair ⟨three, data.mark.1,
              Finset.mem_inter.mpr ⟨markLower, intact data.mark_mem_segment⟩,
              ne, markDegree, adjacent⟩)
        exact Or.inr ⟨m, selected, rfl, oldFour selected mSegment, two⟩
    | pair _ _ _ _ _ _ _ shape => exact Or.inl shape
    | @cleanup m member degree _ =>
        have mSegment : m ∈ M.segmentAtoms data.edge := by
          obtain ⟨a, ha⟩ := touch
          obtain ⟨cut, segment⟩ := Finset.mem_inter.mp ha
          exact Finset.mem_singleton.mp cut ▸ segment
        by_cases selected : m ∈ A
        · exact Or.inr ⟨m, selected, rfl, oldFour selected mSegment, degree⟩
        · have inClosure : m ∈ M.proposition1218StageTwoGoodClosure S S A :=
            confined sa recorded (by simp [cutEq])
          have oldMark := p1218_goodHull_subset S S A
            ((Finset.mem_union.mp inClosure).resolve_left selected)
          have ne : m ≠ data.regionAtom := fun equal => selected (equal ▸ data.region_mem)
          have adjacent := M.ovParentIn_or_of_common_segment hpath data.intact
            mSegment data.region_mem_segment ne
          have boundary := (p1218_mem_stageTwoOvBoundary S S A m).mpr
            ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp member).1, selected⟩,
              data.regionAtom, data.region_mem, adjacent⟩
          have same := degreeAt m boundary mSegment
          have three := (Finset.mem_filter.mp oldMark).2
          omega
  exact ⟨⟨before, sa, after, pieces, touch, earlier, state, intact, classification⟩⟩

/-- The derived real contacts partition the original remote components by
their actual pair or exceptional singleton record on this very Run. -/
theorem p1218_stageFive_region_remote_weights
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {S A : Finset M.Atom}
    (forest : M.IsForestIn hbond S) (inside : A ⊆ S)
    (connected : ∀ x y : M.AtomIn A, M.PostCutSameComponentWithin S A x y)
    (marks : (A ∩ M.proposition1218StageTwoDegreeThree S S).card = 2)
    (noTop : M.NoCTopFixedEndIn S S) (terminal : ∀ a ∈ S, M.degreeIn S a ≠ 2)
    (R : M.proposition1217Run) (start : R.start = S)
    (trace : M.proposition1218StageFiveRegionTrace S A S R.steps R.remaining)
    (exhausted : A ∩ R.remaining = ∅) :
    ∃ contacts : ∀ c : ↥(M.proposition1218StageTwoRemoteComponents S S A),
        M.proposition1218StageTwoRemoteContact S S A R c,
      (M.proposition1218StageTwoRemoteComponents S S A).card =
        M.proposition1218StageTwoPairContactWeight R (fun c => (contacts c).cut) +
        M.proposition1218StageTwoExceptionContactWeight S A R (fun c => (contacts c).cut) ∧
      (M.proposition1218StageTwoGoodComponents S S A).card ≤
        2 + M.proposition1218StageTwoPairContactWeight R (fun c => (contacts c).cut) +
          M.proposition1218StageTwoExceptionContactWeight S A R (fun c => (contacts c).cut) := by
  classical
  have markedNonempty : (A ∩ M.proposition1218StageTwoDegreeThree S S).Nonempty := by
    apply Finset.card_pos.mp
    rw [marks]
    decide
  obtain ⟨a, member⟩ := markedNonempty
  have nonempty : A.Nonempty := ⟨a, (Finset.mem_inter.mp member).1⟩
  let contacts (c : ↥(M.proposition1218StageTwoRemoteComponents S S A)) :=
    Classical.choice (p1218_stageFive_region_remote_contact_exists path acyclic regular top
      bottom noTwo hbond forest inside nonempty connected noTop terminal R start trace exhausted c)
  have balance : (M.proposition1218StageTwoRemoteComponents S S A).card =
      M.proposition1218StageTwoPairContactWeight R (fun c => (contacts c).cut) +
      M.proposition1218StageTwoExceptionContactWeight S A R (fun c => (contacts c).cut) := by
    simpa only [Fintype.card_coe] using p1218_remote_contact_weights_balance S A R
      (fun c => (contacts c).cut) (fun c => p1218_remoteContact_mem (contacts c))
      (fun c => (contacts c).classified)
  refine ⟨contacts, balance, ?_⟩
  have bound := p1218_goodComponents_card_le_remote_add_two marks
  rw [balance] at bound
  omega

end Boltzmann.Molecule.RawIncidence
