module

public import Boltzmann.Estimates.Prop1217ActualBrokenClosePartnerGood
public import Boltzmann.Estimates.Prop1217ActualOriginalForestUpShapes

/-!
# Uniform actual forest UP gives physical goodness for close partners

The source forest constructs the tail and its first-cut shapes. A close
original partner either survives into that tail or supplies its true prior
cut in the SAME full tally. Regular contact transports positions to live
ports, with the original D and initialLink unchanged in both branches.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

private theorem remaining_subset {M : RawIncidence} (steps : List (Finset M.Atom × Finset M.Atom))
    (S : Finset M.Atom) : M.proposition1217Remaining S steps ⊆ S := by
  induction steps generalizing S with
  | nil => exact Finset.Subset.refl _
  | cons sa rest ih => exact (ih (S \ sa.2)).trans Finset.sdiff_subset

private theorem piece_disjoint_remaining {M : RawIncidence}
    (steps : List (Finset M.Atom × Finset M.Atom)) (S : Finset M.Atom)
    {sa : Finset M.Atom × Finset M.Atom} (member : sa ∈ steps) :
    Disjoint sa.2 (M.proposition1217Remaining S steps) := by
  induction steps generalizing S with
  | nil => simp at member
  | cons sb rest ih =>
      rcases List.mem_cons.mp member with equal | later
      · subst sb
        apply Finset.disjoint_left.mpr
        intro a cut alive
        exact (Finset.mem_sdiff.mp (remaining_subset rest (S \ sa.2) alive)).2 cut
      · exact ih (S \ sb.2) later

private theorem bottom_segment_nonempty
    {M : RawIncidence} (e : M.BottomEnd) (nonempty : M.edgeForm e.val ≠ .emptyEnd) :
    (M.segmentAtoms e.val).Nonempty := by
  obtain ⟨_, empty | ⟨p, member, _⟩⟩ := (M.isBottomEnd_iff e.val).mp e.property
  · exact False.elim (nonempty empty)
  · have edge : M.portEdge p = e.val := (M.mem_portsOfEdge e.val p).mp member
    exact ⟨M.portAtom p, edge ▸ M.portAtom_mem_segmentAtoms p⟩

/-- One actual forest tail appended to the same original prefix supplies
good steps for every original spatially close partner, including already-cut partners.
Its Four budget is the original full-component budget of the retained set.
The tail and its complete history are chosen BEFORE all physical data and
dimensions, so the SAME cutting works for every original physical state. -/
theorem q1217_exists_actual_uniform_prefixed_forest_close_tally
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (full : data.incidence.IsFull) (hbond : data.incidence.BondOrientationWellFormed)
    (runBefore : data.incidence.proposition1217Run) (initial : runBefore.start = Finset.univ)
    (forest : data.incidence.IsForestIn hbond runBefore.remaining)
    (noTop : data.incidence.NoCTopFixedEndIn runBefore.remaining runBefore.remaining) :
    ∃ (tail : data.incidence.proposition1217Tally) (middle : tail.start = runBefore.remaining),
      tail.thirtyThreeBCount = 0 ∧ tail.fortyFourCount = 0 ∧
      tail.fourCount ≤ (Finset.univ.filter (fun c : data.incidence.BondComponent Finset.univ =>
        (∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ c,
          data.incidence.degreeIn Finset.univ a = 4) ∧
          data.incidence.toyBondComponentAtoms Finset.univ c ⊆ runBefore.remaining)).card ∧
      let T := runBefore.appendTally tail middle
      T.start = Finset.univ ∧ T.steps = runBefore.steps ++ tail.steps ∧
      T.fourCount = runBefore.fourCount + tail.fourCount ∧
      ∀ (d : ℕ) (D : data.incidence.SplittingData d)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (_contact : ∀ atom, ((fun e => (D.x e, D.v e)), D.t) ∈
      (presentations atom).definition73RegularContactStateSet D.eps)
    (_reductionOne : ∀ H B : Finset data.incidence.Atom, B ⊆ H →
      data.incidence.PieceIsThirtyThreeA H B → data.incidence.IsGoodPiece H B D),
      ∀ first second : data.incidence.BottomEnd, first ≠ second →
        data.incidence.edgeForm first.val ≠ .emptyEnd →
        data.incidence.edgeForm second.val ≠ .emptyEnd →
        data.incidence.SegmentIntact runBefore.remaining first.val →
        dist (D.x first.val) (D.x second.val) ≤ D.epsOneMinusUpsilon →
        ∃ sa ∈ T.steps,
          data.incidence.IsGoodPiece sa.1 sa.2
            (q1217_actual_tally_splittingData D T) ∧
          (sa.2 ∩ (data.incidence.segmentAtoms first.val ∪
            data.incidence.segmentAtoms second.val)).Nonempty := by
  let M := data.incidence
  obtain ⟨tail, middle, noB, no44, budget, _shapes, firstShapes⟩ :=
    q1217_exists_original_forest_up_segment_tally data wf regular noTwo full hbond runBefore.remaining forest noTop
  let T := runBefore.appendTally tail middle
  have start : T.start = Finset.univ := initial
  have wholeFirst (e : M.BottomEnd) (nonempty : M.edgeForm e.val ≠ .emptyEnd)
      (retained : M.SegmentIntact runBefore.remaining e.val)
      (sa : Finset M.Atom × Finset M.Atom) (member : sa ∈ T.steps)
      (intact : M.SegmentIntact sa.1 e.val) (hit : (sa.2 ∩ M.segmentAtoms e.val).Nonempty) :
      M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2 := by
    change sa ∈ runBefore.steps ++ tail.steps at member
    rcases List.mem_append.mp member with old | later
    · obtain ⟨a, member⟩ := hit
      obtain ⟨inPiece, onSegment⟩ := Finset.mem_inter.mp member
      exact False.elim (Finset.disjoint_left.mp
        (piece_disjoint_remaining runBefore.steps runBefore.start old) inPiece (retained onSegment))
    · exact firstShapes sa later e nonempty intact hit
  refine ⟨tail, middle, noB, no44, budget, start, rfl,
    proposition1217_appendTally_fourCount runBefore tail middle, ?_⟩
  intro d D presentations contact reductionOne
  have reduce (H : Finset M.Atom) (_inside : H ⊆ T.start) (B : Finset M.Atom)
      (subset : B ⊆ H) (pair : M.PieceIsThirtyThreeA H B) : M.IsGoodPiece H B D :=
    reductionOne H B subset pair
  intro first second different firstNonempty secondNonempty firstIntact close
  have initialFirst : M.SegmentIntact T.start first.val := by rw [start]; exact Finset.subset_univ _
  have initialSecond : M.SegmentIntact T.start second.val := by rw [start]; exact Finset.subset_univ _
  by_cases secondIntact : M.SegmentIntact runBefore.remaining second.val
  · have separate : ¬ M.SameMaximalOvSegment first.val second.val := by
      intro same
      apply different
      apply wf.linePathWellFormed.lineEnds.lineEquivBottomEnd.symm.injective
      exact M.lineOfEdge_eq_of_sameMaximalOvSegment same
    apply q1217_actual_close_segments_good_step wf.linePathWellFormed wf.parentAcyclic
      wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts full D T presentations contact first.val second.val
      (bottom_segment_nonempty first firstNonempty) (bottom_segment_nonempty second secondNonempty)
      initialFirst initialSecond separate close ?_ reduce
    intro sa member e selected intact hit
    rcases Finset.mem_insert.mp selected with equal | equal
    · subst e
      exact wholeFirst first firstNonempty firstIntact sa member intact hit
    · have same := Finset.mem_singleton.mp equal
      subst e
      exact wholeFirst second secondNonempty secondIntact sa member intact hit
  · obtain ⟨_pre, sa, _post, n, _p, _recorded, inTail, inPiece, onFirst, _owner, _same, intact,
      _earlier, _live, _history⟩ := q1217_actual_first_segment_cut wf.linePathWellFormed full D tail
        first.val (bottom_segment_nonempty first firstNonempty) (by rwa [middle])
    have member : sa ∈ T.steps := List.mem_append_right _ inTail
    have hit : (sa.2 ∩ M.segmentAtoms first.val).Nonempty := ⟨n, Finset.mem_inter.mpr ⟨inPiece, onFirst⟩⟩
    have subset : sa.1 ⊆ runBefore.remaining := middle ▸
      proposition1217_state_subset_of_mem tail.chain tail.piece_subset tail.head inTail
    have broken : ¬ M.SegmentIntact sa.1 second.val := fun live => secondIntact (live.mono subset)
    refine ⟨sa, member, ?_, n, Finset.mem_inter.mpr ⟨inPiece, Finset.mem_union_left _ onFirst⟩⟩
    exact q1217_actual_broken_close_partner_good_step wf.linePathWellFormed wf.parentAcyclic
      wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts full D T presentations contact sa member
      first.val second.val intact hit (bottom_segment_nonempty second secondNonempty)
      initialSecond broken close (firstShapes sa inTail first firstNonempty intact hit) reduce

end Boltzmann.HardSphere
