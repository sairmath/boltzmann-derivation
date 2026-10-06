module

public import Boltzmann.Estimates.Prop1217ActualNearChargedTally
public import Boltzmann.Estimates.Prop1217ActualBrokenPartnerGood
public import Boltzmann.Estimates.Prop1217ActualForestUpBottomOwnerReplay

/-!
# One actual half prefix and forest tail charges both near and original links

The same half outside/sweep run and one forest tail retain actual first-cut
shapes. Physical data come after the choice. Near and LINK witnesses use
the true inherited native links and the same recorded tally history;
a raw 33A alternative is retained without Reduction1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem singleton_or_pair
    {M : RawIncidence}
    (sa : Finset M.Atom × Finset M.Atom) (n : M.Atom) (inPiece : n ∈ sa.2)
    (shape : M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) :
    M.PieceIsThirtyThreeA sa.1 sa.2 ∨
      sa.2 = {n} ∧ (M.pieceDegree sa.1 sa.2 n = 3 ∨ M.pieceDegree sa.1 sa.2 n = 4) := by
  rcases shape with ⟨m, single, degree⟩ | ⟨m, single, degree⟩ | pair
  · have same : n = m := Finset.mem_singleton.mp (single ▸ inPiece)
    subst m
    exact Or.inr ⟨single, Or.inl degree⟩
  · have same : n = m := Finset.mem_singleton.mp (single ▸ inPiece)
    subst m
    exact Or.inr ⟨single, Or.inr degree⟩
  · exact Or.inl pair


/-- Construct the real first cuts and their order; retain a 33A alternative
without asserting it is good. Singleton branches give genuine goodness. -/
private theorem close_segments_good_or_pair
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts) (full : M.IsFull)
    {d : ℕ} (D : M.SplittingData d) (T : M.proposition1217Tally)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (regular : ∀ atom, ((fun e => (D.x e, D.v e)), D.t) ∈
      (presentations atom).definition73RegularContactStateSet D.eps)
    (first second : M.Edge)
    (firstNonempty : (M.segmentAtoms first).Nonempty) (secondNonempty : (M.segmentAtoms second).Nonempty)
    (firstIntact : M.SegmentIntact T.start first) (secondIntact : M.SegmentIntact T.start second)
    (different : ¬ M.SameMaximalOvSegment first second)
    (close : dist (D.x first) (D.x second) ≤ D.epsOneMinusUpsilon)
    (shapes : ∀ sa ∈ T.steps, ∀ e ∈ ({first, second} : Finset M.Edge),
      M.SegmentIntact sa.1 e → (sa.2 ∩ M.segmentAtoms e).Nonempty →
        M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) :
    ∃ sa ∈ T.steps, (M.IsGoodPiece sa.1 sa.2 (q1217_actual_tally_splittingData D T) ∨
      M.PieceIsThirtyThreeA sa.1 sa.2) ∧
      (sa.2 ∩ (M.segmentAtoms first ∪ M.segmentAtoms second)).Nonempty := by
  obtain ⟨_preA, sa, _postA, n, p, _recordedA, memberA, inA, onFirst, ownerP, sameP, intactA,
    _earlierA, liveP, _historyP⟩ := q1217_actual_first_segment_cut path full D T first firstNonempty firstIntact
  obtain ⟨_preB, sb, _postB, m, q, _recordedB, memberB, inB, onSecond, ownerQ, sameQ, intactB,
    _earlierB, liveQ, _historyQ⟩ := q1217_actual_first_segment_cut path full D T second secondNonempty secondIntact
  have hitA : (sa.2 ∩ (M.segmentAtoms first ∪ M.segmentAtoms second)).Nonempty :=
    ⟨n, Finset.mem_inter.mpr ⟨inA, Finset.mem_union_left _ onFirst⟩⟩
  have hitB : (sb.2 ∩ (M.segmentAtoms first ∪ M.segmentAtoms second)).Nonempty :=
    ⟨m, Finset.mem_inter.mpr ⟨inB, Finset.mem_union_right _ onSecond⟩⟩
  rcases singleton_or_pair sa n inA
      (shapes sa memberA first (by simp) intactA ⟨n, Finset.mem_inter.mpr ⟨inA, onFirst⟩⟩)
      with pair | ⟨singleA, degreeA⟩
  · exact ⟨sa, memberA, Or.inr pair, hitA⟩
  rcases singleton_or_pair sb m inB
      (shapes sb memberB second (by simp) intactB ⟨m, Finset.mem_inter.mpr ⟨inB, onSecond⟩⟩)
      with pair | ⟨singleB, degreeB⟩
  · exact ⟨sb, memberB, Or.inr pair, hitB⟩
  have positionP := q1217_regular_segment_position path D presentations regular sameP
  have positionQ := q1217_regular_segment_position path D presentations regular sameQ
  have portsClose : dist (D.x (M.portEdge p)) (D.x (M.portEdge q)) ≤ D.epsOneMinusUpsilon := by
    rw [← positionP, ← positionQ]
    exact close
  have pIntact := (M.segmentIntact_congr sa.1 sameP).mp intactA
  have qIntact := (M.segmentIntact_congr sb.1 sameQ).mp intactB
  by_cases equal : sa = sb
  · subst sb
    have sameAtom : n = m := Finset.singleton_inj.mp (singleA.symm.trans singleB)
    have ownerQHere : M.portAtom q = n := ownerQ.trans sameAtom.symm
    refine ⟨sa, memberA, Or.inl ?_, hitA⟩
    rw [singleA] at degreeA ⊢
    exact q1217_actual_same_piece_close_singleton_good path acyclic top bottom full D T sa.1 n p q
      ownerP ownerQHere pIntact qIntact (fun same => different
        (sameP.trans (same.trans (M.sameMaximalOvSegment_symm sameQ)))) degreeA portsClose
  · rcases q1217_tally_steps_compare T memberA memberB equal with ⟨earlier, _⟩ | ⟨earlier, _⟩
    · refine ⟨sb, memberB, Or.inl ?_, hitB⟩
      exact q1217_actual_earlier_close_singleton_good path acyclic top bottom full D T sb sa
        memberB memberA earlier m singleB q p ownerQ qIntact (ownerP ▸ inA) liveP degreeB
        (by simpa only [dist_comm] using portsClose)
    · refine ⟨sa, memberA, Or.inl ?_, hitA⟩
      exact q1217_actual_earlier_close_singleton_good path acyclic top bottom full D T sa sb
        memberA memberB earlier n singleA p q ownerP pIntact (ownerQ ▸ inB) liveQ degreeA portsClose

private theorem broken_close_good_or_pair
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts) (full : M.IsFull)
    {d : ℕ} (D : M.SplittingData d) (T : M.proposition1217Tally)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (regular : ∀ atom, ((fun e => (D.x e, D.v e)), D.t) ∈
      (presentations atom).definition73RegularContactStateSet D.eps)
    (sa : Finset M.Atom × Finset M.Atom) (current : sa ∈ T.steps)
    (first second : M.Edge) (intact : M.SegmentIntact sa.1 first)
    (hit : (sa.2 ∩ M.segmentAtoms first).Nonempty)
    (secondNonempty : (M.segmentAtoms second).Nonempty)
    (secondInitial : M.SegmentIntact T.start second) (broken : ¬ M.SegmentIntact sa.1 second)
    (close : dist (D.x first) (D.x second) ≤ D.epsOneMinusUpsilon)
    (shape : M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) :
    M.IsGoodPiece sa.1 sa.2
      (q1217_actual_tally_splittingData D T) ∨ M.PieceIsThirtyThreeA sa.1 sa.2 := by
  obtain ⟨n, hit⟩ := hit
  obtain ⟨inPiece, onSegment⟩ := Finset.mem_inter.mp hit
  obtain ⟨p, owner, same⟩ := (M.mem_segmentAtoms first n).mp onSegment
  rcases singleton_or_pair sa n inPiece shape with pair | ⟨single, degree⟩
  · exact Or.inr pair
  apply Or.inl
  obtain ⟨sb, prior, q, earlier, priorOwner, sameQ, live⟩ :=
    q1217_actual_broken_segment_prior path full D T sa current second secondNonempty secondInitial broken
  have positionP := q1217_regular_segment_position path D presentations regular same
  have positionQ := q1217_regular_segment_position path D presentations regular sameQ
  have portsClose : dist (D.x (M.portEdge p)) (D.x (M.portEdge q)) ≤ D.epsOneMinusUpsilon := by
    rw [← positionP, ← positionQ]
    exact close
  exact q1217_actual_earlier_close_singleton_good path acyclic top bottom full D T sa sb
    current prior earlier n single p q owner ((M.segmentIntact_congr sa.1 same).mp intact)
    priorOwner live degree portsClose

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

private theorem linked_segments_good_or_pair
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts) (full : M.IsFull)
    {d : ℕ} (D : M.SplittingData d) (links : InitialLinkData M) (T : M.proposition1217Tally)
    (first second : M.Edge)
    (firstNonempty : (M.segmentAtoms first).Nonempty) (secondNonempty : (M.segmentAtoms second).Nonempty)
    (firstIntact : M.SegmentIntact T.start first) (secondIntact : M.SegmentIntact T.start second)
    (different : ¬ M.SameMaximalOvSegment first second)
    (linked : LinksEdges links first second)
    (shapes : ∀ sa ∈ T.steps, ∀ e ∈ ({first, second} : Finset M.Edge),
      M.SegmentIntact sa.1 e → (sa.2 ∩ M.segmentAtoms e).Nonempty →
        M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) :
    ∃ sa ∈ T.steps,
      (M.IsGoodPiece sa.1 sa.2
        (q1217_actual_tally_splittingData (q1217_inherited_link_splittingData D links) T) ∨
        M.PieceIsThirtyThreeA sa.1 sa.2) ∧
      (sa.2 ∩ (M.segmentAtoms first ∪ M.segmentAtoms second)).Nonempty := by
  obtain ⟨_preA, sa, _postA, n, p, _recordedA, memberA, inA, onFirst, ownerP, sameP, intactA,
    _earlierA, liveP, _historyP⟩ := q1217_actual_first_segment_cut path full
      (q1217_inherited_link_splittingData D links) T first firstNonempty firstIntact
  obtain ⟨_preB, sb, _postB, m, q, _recordedB, memberB, inB, onSecond, ownerQ, sameQ, intactB,
    _earlierB, liveQ, _historyQ⟩ := q1217_actual_first_segment_cut path full
      (q1217_inherited_link_splittingData D links) T second secondNonempty secondIntact
  have hitA : (sa.2 ∩ (M.segmentAtoms first ∪ M.segmentAtoms second)).Nonempty :=
    ⟨n, Finset.mem_inter.mpr ⟨inA, Finset.mem_union_left _ onFirst⟩⟩
  have hitB : (sb.2 ∩ (M.segmentAtoms first ∪ M.segmentAtoms second)).Nonempty :=
    ⟨m, Finset.mem_inter.mpr ⟨inB, Finset.mem_union_right _ onSecond⟩⟩
  rcases singleton_or_pair sa n inA
      (shapes sa memberA first (by simp) intactA ⟨n, Finset.mem_inter.mpr ⟨inA, onFirst⟩⟩)
      with pair | ⟨singleA, degreeA⟩
  · exact ⟨sa, memberA, Or.inr pair, hitA⟩
  rcases singleton_or_pair sb m inB
      (shapes sb memberB second (by simp) intactB ⟨m, Finset.mem_inter.mpr ⟨inB, onSecond⟩⟩)
      with pair | ⟨singleB, degreeB⟩
  · exact ⟨sb, memberB, Or.inr pair, hitB⟩
  have portsLinked : (q1217_inherited_link_splittingData D links).initialLink
      (M.portEdge p) (M.portEdge q) := (linked.congr_left sameP).congr_right sameQ
  have pIntact := (M.segmentIntact_congr sa.1 sameP).mp intactA
  have qIntact := (M.segmentIntact_congr sb.1 sameQ).mp intactB
  by_cases equal : sa = sb
  · subst sb
    have sameAtom : n = m := Finset.singleton_inj.mp (singleA.symm.trans singleB)
    have ownerQHere : M.portAtom q = n := ownerQ.trans sameAtom.symm
    refine ⟨sa, memberA, Or.inl ?_, hitA⟩
    rw [singleA] at degreeA ⊢
    exact q1217_actual_same_piece_link_singleton_good path acyclic top bottom full
      (q1217_inherited_link_splittingData D links) T sa.1 n p q
      ownerP ownerQHere pIntact qIntact (fun same => different
        (sameP.trans (same.trans (M.sameMaximalOvSegment_symm sameQ)))) degreeA portsLinked
  · rcases q1217_tally_steps_compare T memberA memberB equal with ⟨earlier, _⟩ | ⟨earlier, _⟩
    · refine ⟨sb, memberB, Or.inl ?_, hitB⟩
      exact q1217_actual_earlier_link_singleton_good path acyclic top bottom full
        (q1217_inherited_link_splittingData D links) T sb sa
        memberB memberA earlier m singleB q p ownerQ qIntact (ownerP ▸ inA) liveP degreeB
        portsLinked.symm
    · refine ⟨sa, memberA, Or.inl ?_, hitA⟩
      exact q1217_actual_earlier_link_singleton_good path acyclic top bottom full
        (q1217_inherited_link_splittingData D links) T sa sb
        memberA memberB earlier n singleA p q ownerP pIntact (ownerQ ▸ inB) liveQ degreeA portsLinked

private theorem broken_linked_good_or_pair
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts) (full : M.IsFull)
    {d : ℕ} (D : M.SplittingData d) (links : InitialLinkData M) (T : M.proposition1217Tally)
    (sa : Finset M.Atom × Finset M.Atom) (current : sa ∈ T.steps)
    (first second : M.Edge) (intact : M.SegmentIntact sa.1 first)
    (hit : (sa.2 ∩ M.segmentAtoms first).Nonempty)
    (secondNonempty : (M.segmentAtoms second).Nonempty)
    (secondInitial : M.SegmentIntact T.start second) (broken : ¬ M.SegmentIntact sa.1 second)
    (linked : LinksEdges links first second)
    (shape : M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) :
    M.IsGoodPiece sa.1 sa.2
      (q1217_actual_tally_splittingData (q1217_inherited_link_splittingData D links) T) ∨
      M.PieceIsThirtyThreeA sa.1 sa.2 := by
  obtain ⟨n, hit⟩ := hit
  obtain ⟨inPiece, onSegment⟩ := Finset.mem_inter.mp hit
  obtain ⟨p, owner, same⟩ := (M.mem_segmentAtoms first n).mp onSegment
  rcases singleton_or_pair sa n inPiece shape with pair | ⟨single, degree⟩
  · exact Or.inr pair
  apply Or.inl
  obtain ⟨sb, prior, q, earlier, priorOwner, sameQ, live⟩ :=
    q1217_actual_broken_segment_prior path full D T sa current second secondNonempty secondInitial broken
  exact q1217_actual_earlier_link_singleton_good path acyclic top bottom full
    (q1217_inherited_link_splittingData D links) T sa sb current prior earlier n single p q owner
    ((M.segmentIntact_congr sa.1 same).mp intact) priorOwner live degree
    ((linked.congr_left same).congr_right sameQ)

/-- The already-selected forest tail supplies near assignments; it is not
chosen again when physical data are supplied. -/
private theorem prefixed_near_good_or_pair
    (data : MoleculeData) (wf : data.WellFormed) (full : data.incidence.IsFull)
    (P : data.incidence.proposition1217Run) (initial : P.start = Finset.univ)
    (tail : data.incidence.proposition1217Tally) (middle : tail.start = P.remaining)
    (firstShapes : ∀ sa ∈ tail.steps, ∀ e : data.incidence.BottomEnd,
      data.incidence.edgeForm e.val ≠ .emptyEnd → data.incidence.SegmentIntact sa.1 e.val →
      (sa.2 ∩ data.incidence.segmentAtoms e.val).Nonempty →
      data.incidence.PieceIsThree sa.1 sa.2 ∨ data.incidence.PieceIsFour sa.1 sa.2 ∨
        data.incidence.PieceIsThirtyThreeA sa.1 sa.2)
    (d : ℕ) (D : data.incidence.SplittingData d)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (contact : ∀ atom, ((fun e => (D.x e, D.v e)), D.t) ∈
      (presentations atom).definition73RegularContactStateSet D.eps)
    (first second : data.incidence.BottomEnd) (different : first ≠ second)
    (firstNonempty : data.incidence.edgeForm first.val ≠ .emptyEnd)
    (secondNonempty : data.incidence.edgeForm second.val ≠ .emptyEnd)
    (firstIntact : data.incidence.SegmentIntact P.remaining first.val)
    (close : dist (D.x first.val) (D.x second.val) ≤ D.epsOneMinusUpsilon) :
    let T := P.appendTally tail middle
    ∃ sa ∈ T.steps,
      (data.incidence.IsGoodPiece sa.1 sa.2 (q1217_actual_tally_splittingData D T) ∨
        data.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      (sa.2 ∩ (data.incidence.segmentAtoms first.val ∪
        data.incidence.segmentAtoms second.val)).Nonempty := by
  let M := data.incidence
  let T := P.appendTally tail middle
  have start : T.start = Finset.univ := initial
  have wholeFirst (e : M.BottomEnd) (nonempty : M.edgeForm e.val ≠ .emptyEnd)
      (retained : M.SegmentIntact P.remaining e.val)
      (sa : Finset M.Atom × Finset M.Atom) (member : sa ∈ T.steps)
      (intact : M.SegmentIntact sa.1 e.val) (hit : (sa.2 ∩ M.segmentAtoms e.val).Nonempty) :
      M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2 := by
    change sa ∈ P.steps ++ tail.steps at member
    rcases List.mem_append.mp member with old | later
    · obtain ⟨a, member⟩ := hit
      obtain ⟨inPiece, onSegment⟩ := Finset.mem_inter.mp member
      exact False.elim (Finset.disjoint_left.mp
        (piece_disjoint_remaining P.steps P.start old) inPiece (retained onSegment))
    · exact firstShapes sa later e nonempty intact hit
  have initialFirst : M.SegmentIntact T.start first.val := by rw [start]; exact Finset.subset_univ _
  have initialSecond : M.SegmentIntact T.start second.val := by rw [start]; exact Finset.subset_univ _
  by_cases secondIntact : M.SegmentIntact P.remaining second.val
  · have separate : ¬ M.SameMaximalOvSegment first.val second.val := by
      intro same
      apply different
      apply wf.linePathWellFormed.lineEnds.lineEquivBottomEnd.symm.injective
      exact M.lineOfEdge_eq_of_sameMaximalOvSegment same
    apply close_segments_good_or_pair wf.linePathWellFormed wf.parentAcyclic
      wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts full D T presentations contact first.val second.val
      (bottom_segment_nonempty first firstNonempty) (bottom_segment_nonempty second secondNonempty)
      initialFirst initialSecond separate close ?_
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
    have subset : sa.1 ⊆ P.remaining := middle ▸
      proposition1217_state_subset_of_mem tail.chain tail.piece_subset tail.head inTail
    have broken : ¬ M.SegmentIntact sa.1 second.val := fun live => secondIntact (live.mono subset)
    refine ⟨sa, member, ?_, n, Finset.mem_inter.mpr ⟨inPiece, Finset.mem_union_left _ onFirst⟩⟩
    exact broken_close_good_or_pair wf.linePathWellFormed wf.parentAcyclic
      wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts full D T presentations contact sa member
      first.val second.val intact hit (bottom_segment_nonempty second secondNonempty)
      initialSecond broken close (firstShapes sa inTail first firstNonempty intact hit)

/-- Link assignment on the same P/tail, including a partner already cut
in P. A 33A remains a literal alternative. -/
private theorem prefixed_linked_good_or_pair
    (data : MoleculeData) (wf : data.WellFormed) (full : data.incidence.IsFull)
    (P : data.incidence.proposition1217Run) (initial : P.start = Finset.univ)
    (tail : data.incidence.proposition1217Tally) (middle : tail.start = P.remaining)
    (firstShapes : ∀ sa ∈ tail.steps, ∀ e : data.incidence.BottomEnd,
      data.incidence.edgeForm e.val ≠ .emptyEnd → data.incidence.SegmentIntact sa.1 e.val →
      (sa.2 ∩ data.incidence.segmentAtoms e.val).Nonempty →
      data.incidence.PieceIsThree sa.1 sa.2 ∨ data.incidence.PieceIsFour sa.1 sa.2 ∨
        data.incidence.PieceIsThirtyThreeA sa.1 sa.2)
    {d : ℕ} (D : data.incidence.SplittingData d) (links : InitialLinkData data.incidence)
    (first second : data.incidence.BottomEnd) (different : first ≠ second)
    (firstNonempty : data.incidence.edgeForm first.val ≠ .emptyEnd)
    (secondNonempty : data.incidence.edgeForm second.val ≠ .emptyEnd)
    (firstIntact : data.incidence.SegmentIntact P.remaining first.val)
    (linked : LinksEdges links first.val second.val) :
    let T := P.appendTally tail middle
    ∃ sa ∈ T.steps,
      (data.incidence.IsGoodPiece sa.1 sa.2
        (q1217_actual_tally_splittingData (q1217_inherited_link_splittingData D links) T) ∨
        data.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      (sa.2 ∩ (data.incidence.segmentAtoms first.val ∪
        data.incidence.segmentAtoms second.val)).Nonempty := by
  let M := data.incidence
  let T := P.appendTally tail middle
  have start : T.start = Finset.univ := initial
  have wholeFirst (e : M.BottomEnd) (nonempty : M.edgeForm e.val ≠ .emptyEnd)
      (retained : M.SegmentIntact P.remaining e.val)
      (sa : Finset M.Atom × Finset M.Atom) (member : sa ∈ T.steps)
      (intact : M.SegmentIntact sa.1 e.val) (hit : (sa.2 ∩ M.segmentAtoms e.val).Nonempty) :
      M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2 := by
    change sa ∈ P.steps ++ tail.steps at member
    rcases List.mem_append.mp member with old | later
    · obtain ⟨a, member⟩ := hit
      obtain ⟨inPiece, onSegment⟩ := Finset.mem_inter.mp member
      exact False.elim (Finset.disjoint_left.mp
        (piece_disjoint_remaining P.steps P.start old) inPiece (retained onSegment))
    · exact firstShapes sa later e nonempty intact hit
  have initialFirst : M.SegmentIntact T.start first.val := by rw [start]; exact Finset.subset_univ _
  have initialSecond : M.SegmentIntact T.start second.val := by rw [start]; exact Finset.subset_univ _
  by_cases secondIntact : M.SegmentIntact P.remaining second.val
  · have separate : ¬ M.SameMaximalOvSegment first.val second.val := by
      intro same
      apply different
      apply wf.linePathWellFormed.lineEnds.lineEquivBottomEnd.symm.injective
      exact M.lineOfEdge_eq_of_sameMaximalOvSegment same
    apply linked_segments_good_or_pair wf.linePathWellFormed wf.parentAcyclic
      wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts full D links T first.val second.val
      (bottom_segment_nonempty first firstNonempty) (bottom_segment_nonempty second secondNonempty)
      initialFirst initialSecond separate linked ?_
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
    have subset : sa.1 ⊆ P.remaining := middle ▸
      proposition1217_state_subset_of_mem tail.chain tail.piece_subset tail.head inTail
    have broken : ¬ M.SegmentIntact sa.1 second.val := fun live => secondIntact (live.mono subset)
    refine ⟨sa, member, ?_, n, Finset.mem_inter.mpr ⟨inPiece, Finset.mem_union_left _ onFirst⟩⟩
    exact broken_linked_good_or_pair wf.linePathWellFormed wf.parentAcyclic
      wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts full D links T sa member
      first.val second.val intact hit (bottom_segment_nonempty second secondNonempty)
      initialSecond broken linked (firstShapes sa inTail first firstNonempty intact hit)

private theorem effective_charged_count (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1) (A : AtomSubmolecule M.data)
    (closed : ∀ {ancestor descendant : M.data.incidence.Atom}, ancestor ∈ A →
      M.data.incidence.IsDescendant descendant ancestor → descendant ∈ A)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    {d : ℕ} (D : (generalCutOutputData M.data M.wellFormed A true).incidence.SplittingData d)
    (T : (generalCutOutputData M.data M.wellFormed A true).incidence.proposition1217Tally)
    (selected : Finset (q1217ActualFreeEffectiveEdge M lowest A candidate))
    (witnesses : ∀ edge : {edge // edge ∈ selected}, ∃ sa ∈ T.steps,
      ((generalCutOutputData M.data M.wellFormed A true).incidence.IsGoodPiece sa.1 sa.2
        (q1217_actual_tally_splittingData D T) ∨
        (generalCutOutputData M.data M.wellFormed A true).incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      ∃ ending ∈ q1217ActualFreeEffectiveEndpoints M lowest A closed candidate edge.val,
        (sa.2 ∩ (generalCutOutputData M.data M.wellFormed A true).incidence.segmentAtoms ending.val).Nonempty) :
    selected.card ≤ 8 * T.steps.countP (fun sa => decide
      ((generalCutOutputData M.data M.wellFormed A true).incidence.IsGoodPiece sa.1 sa.2
        (q1217_actual_tally_splittingData D T) ∨
        (generalCutOutputData M.data M.wellFormed A true).incidence.PieceIsThirtyThreeA sa.1 sa.2)) := by
  let native := (generalCutOutputData M.data M.wellFormed A true).incidence
  let endpoints := fun edge : {edge // edge ∈ selected} =>
    q1217ActualFreeEffectiveEndpoints M lowest A closed candidate edge.val
  have injective : Function.Injective endpoints :=
    (q1217_actual_free_effective_endpoints_injective M lowest A closed candidate).comp Subtype.val_injective
  choose step member good hit using witnesses
  have fibers (sa : Finset native.Atom × Finset native.Atom) :
      (Finset.univ.filter fun edge : {edge // edge ∈ selected} => step edge = sa).card ≤ 8 := by
    by_cases present : sa ∈ T.steps
    · have subset : (Finset.univ.filter fun edge : {edge // edge ∈ selected} => step edge = sa).image endpoints ⊆
          q1217PieceEffectivePairs native (q1217ActualFreeEffectivePairs M lowest A closed candidate) sa.2 := by
        intro pair included
        obtain ⟨edge, inFiber, rfl⟩ := Finset.mem_image.mp included
        have same := (Finset.mem_filter.mp inFiber).2
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_image.mpr ⟨edge.val, Finset.mem_univ _, rfl⟩, ?_⟩
        simpa only [same] using hit edge
      have bound := (Finset.card_le_card subset).trans
        (q1217_actual_free_effective_piece_capacity M lowest A closed candidate sa.1 sa.2 (T.elementary sa present))
      rwa [Finset.card_image_of_injective _ injective] at bound
    · have empty : (Finset.univ.filter fun edge : {edge // edge ∈ selected} => step edge = sa) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro edge included
        exact present ((Finset.mem_filter.mp included).2 ▸ member edge)
      rw [empty, Finset.card_empty]
      exact Nat.zero_le _
  let actual := q1217_actual_tally_splittingData D T
  have count : (Finset.univ : Finset {edge // edge ∈ selected}).card ≤
      8 * T.steps.countP (fun sa => decide (native.IsGoodPiece sa.1 sa.2 actual ∨
        native.PieceIsThirtyThreeA sa.1 sa.2)) := by
    apply q1217_card_le_mul_countP T.steps_nodup (f := step)
    · exact fun edge _ => member edge
    · exact fun edge _ => decide_eq_true (good edge)
    · exact fibers
  simpa only [Finset.card_univ, Fintype.card_coe] using count

private theorem owner_integration_shape_degree {M : RawIncidence} {S A : Finset M.Atom}
    (shape : M.PieceIsThree S A ∨ M.PieceIsFour S A ∨ M.PieceIsThirtyThreeA S A)
    {a : M.Atom} (member : a ∈ A) : 3 ≤ M.pieceDegree S A a := by
  rcases shape with ⟨n, single, degree⟩ | ⟨n, single, degree⟩ | pair
  · have same : a = n := Finset.mem_singleton.mp (single ▸ member)
    rw [same, degree]
  · have same : a = n := Finset.mem_singleton.mp (single ▸ member)
    rw [same, degree]
    omega
  · obtain ⟨m, n, _different, carrier, _bond, first, second⟩ := pair.1
    have alternatives : a = m ∨ a = n := by simpa only [carrier, Finset.mem_insert, Finset.mem_singleton] using member
    rcases alternatives with rfl | rfl <;> omega

/-- Read first-segment shapes from this supplied actual native replay.
This is the existing literal transport proof; it makes no UP selection. -/
private theorem owner_integration_original_first_shapes
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (full : data.incidence.IsFull)
    (S : Finset data.incidence.Atom) :
    let F := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let decode := fun a : F.incidence.Atom => (atoms a).val
    ∀ (nativeT : F.incidence.proposition1217Tally) (T : data.incidence.proposition1217Tally),
      T.start = S →
      T.steps = nativeT.steps.map (fun sa => (sa.1.image decode, sa.2.image decode)) →
      (∀ sa ∈ T.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
        data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2) →
      (∀ sa ∈ nativeT.steps, ∀ e : F.incidence.BottomEnd, F.incidence.edgeForm e.val ≠ .emptyEnd →
        (∀ p : F.incidence.Port, F.incidence.SameMaximalOvSegment e.val (F.incidence.portEdge p) →
          F.incidence.edgeForm (F.incidence.portEdge p) ≠ .nonemptyEnd .fixed) →
        F.incidence.SegmentIntact sa.1 e.val → (sa.2 ∩ F.incidence.segmentAtoms e.val).Nonempty →
        F.incidence.PieceIsThree sa.1 sa.2 ∨ F.incidence.PieceIsFour sa.1 sa.2 ∨
          F.incidence.PieceIsThirtyThreeA sa.1 sa.2) →
      ∀ sa ∈ T.steps, ∀ e : data.incidence.BottomEnd,
        data.incidence.edgeForm e.val ≠ .emptyEnd → data.incidence.SegmentIntact sa.1 e.val →
        (sa.2 ∩ data.incidence.segmentAtoms e.val).Nonempty →
        data.incidence.PieceIsThree sa.1 sa.2 ∨ data.incidence.PieceIsFour sa.1 sa.2 ∨
          data.incidence.PieceIsThirtyThreeA sa.1 sa.2 := by
  intro F atoms decode nativeT T start recorded shapes nativeFirst
  let M := data.incidence
  let wfF := generalCutOutputData_wellFormed data wf Sᶜ false
  have regF := generalCutOutputData_isRegular data wf Sᶜ regular false
  have injective : Function.Injective decode := fun _ _ equal => atoms.injective (Subtype.ext equal)
  have selected (a : F.incidence.Atom) : decode a ∈ S := by simpa using (atoms a).property
  have imageMember (V : Finset F.incidence.Atom) (a : F.incidence.Atom) : decode a ∈ V.image decode ↔ a ∈ V := by
    constructor
    · rintro member
      obtain ⟨b, inV, same⟩ := Finset.mem_image.mp member
      exact injective same ▸ inV
    · exact fun member => Finset.mem_image.mpr ⟨a, member, rfl⟩
  intro sa member e nonempty intact hit
  have currentSubset : sa.1 ⊆ S := by
    have subset := proposition1217_state_subset_of_mem T.chain T.piece_subset T.head member
    rwa [start] at subset
  obtain ⟨nativeEnd, free, carrier, nonfixed⟩ := q1217_actual_fixed_retained_bottom_segment
    data wf regular full S e nonempty (fun a onSegment => currentSubset (intact onSegment))
  have originalShape := shapes sa member
  rw [recorded] at member
  obtain ⟨old, oldMember, equal⟩ := List.mem_map.mp member
  subst sa
  have nativeIntact : F.incidence.SegmentIntact old.1 nativeEnd.val := by
    intro a onSegment
    exact (imageMember old.1 a).mp (intact ((carrier a).mp onSegment))
  obtain ⟨a, inCut, onSegment⟩ : ∃ a : F.incidence.Atom,
      a ∈ old.2 ∧ a ∈ F.incidence.segmentAtoms nativeEnd.val := by
    obtain ⟨b, bMember⟩ := hit
    obtain ⟨bInCut, bOnSegment⟩ := Finset.mem_inter.mp bMember
    obtain ⟨a, aInCut, decoded⟩ := Finset.mem_image.mp bInCut
    refine ⟨a, aInCut, (carrier a).mpr ?_⟩
    change decode a ∈ data.incidence.segmentAtoms e.val
    rw [decoded]
    exact bOnSegment
  have firstShape := nativeFirst old oldMember nativeEnd (by rw [free]; intro h; cases h)
    nonfixed nativeIntact ⟨a, Finset.mem_inter.mpr ⟨inCut, onSegment⟩⟩
  have nativeDegree := owner_integration_shape_degree firstShape inCut
  rw [F.incidence.pieceDegree_eq_degreeIn wfF.linePathWellFormed regF inCut] at nativeDegree
  have survives : decode a ∉ S \ old.1.image decode := by
    intro missing
    exact (Finset.mem_sdiff.mp missing).2
      ((imageMember old.1 a).mpr (nativeT.piece_subset old oldMember inCut))
  have nativeState : (Finset.univ.filter (fun b : F.incidence.Atom => decode b ∉ S \ old.1.image decode)) = old.1 := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      selected b, true_and, imageMember, not_not]
  have originalState : S \ (S \ old.1.image decode) = old.1.image decode := by
    apply Finset.sdiff_sdiff_eq_self
    intro b bMember
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp bMember
    exact selected c
  have degree := p1218_actual_fixed_degree_sdiff data wf regular S (S \ old.1.image decode) a survives
  rw [nativeState, originalState] at degree
  rw [degree] at nativeDegree
  change 3 ≤ M.degreeIn (old.1.image decode) (decode a) at nativeDegree
  rcases originalShape with ⟨n, single, two⟩ | goodShape
  · change old.2.image decode = {n} at single
    have same : decode a = n := Finset.mem_singleton.mp (single ▸ Finset.mem_image.mpr ⟨a, inCut, rfl⟩)
    have nMember : n ∈ old.2.image decode := single.symm ▸ Finset.mem_singleton_self n
    have twoDegree := two.1
    rw [M.pieceDegree_eq_degreeIn wf.linePathWellFormed regular nMember] at twoDegree
    change M.degreeIn (old.1.image decode) n = 2 at twoDegree
    rw [same] at nativeDegree
    omega
  · exact goodShape


/-- The actual half outside/sweep prefix and one forest tail are selected
before all physical data. Their same recorded tally supplies near and
inherited-LINK charges, with the raw 33A alternative left explicit. -/
theorem q1217_actual_half_none_uniform_linked_bottom_owner_tally
    (source : LabeledMolecule) (lowest : source.data.layers.bounds.ellLo = 1)
    (regular : source.data.incidence.IsRegular) (noTwo : source.data.incidence.NoTwoOvSegments)
    (full : source.data.IsFull) (R : source.data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, source.data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {gamma : ℕ} {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper source R gamma K)
    (forestUpper : source.data.incidence.IsForestIn source.wellFormed.linePathWellFormed.bondOrientation
      (R.atomsAtThin sel.zetaU)) :
    let Y := proposition1213Y R source.wellFormed.linePathWellFormed.bondOrientation
      (q1213BoundaryLines source sel.boundary) sel.lineSet none sel.zetaU
    let A := R.atomsThinIcc (layerSelectionLowestThin source.data.layers.bounds) sel.zetaU
    let closed : ∀ {ancestor descendant : source.data.incidence.Atom}, ancestor ∈ A →
      source.data.incidence.IsDescendant descendant ancestor → descendant ∈ A :=
        q1217_actual_half_band_descendant_closed source.data R empty ordered sel.zetaU
    let free := generalCutOutputData source.data source.wellFormed A true
    let atoms := generalCutOutputAtomEquiv source.data source.wellFormed A true
    let nativeY := Finset.univ.filter (fun a : free.incidence.Atom => (atoms a).val ∈ Y)
    let view := q1215_actual_output_thin_refinement source.data source.wellFormed A true R
    let entry := Finset.univ \ (view.atomsThinIio sel.zetaU \ nativeY)
    ∃ (P : free.incidence.proposition1217Run) (tail : free.incidence.proposition1217Tally)
        (middle : tail.start = P.remaining),
      P.start = Finset.univ ∧ nativeY ⊆ P.remaining ∧
      (∀ a ∈ nativeY, free.incidence.degreeIn P.remaining a = 4) ∧
      (∀ a ∈ P.remaining, free.incidence.degreeIn P.remaining a ≠ 2) ∧
      P.fourCount ≤ source.data.incidence.bondComponentNumber (R.atomsThinIio sel.zetaU \ Y) ∧
      tail.thirtyThreeBCount = 0 ∧ tail.fortyFourCount = 0 ∧
      tail.fourCount ≤ source.data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU) ∧
      (∀ e : free.incidence.BottomEnd, free.incidence.edgeForm e.val ≠ .emptyEnd →
        free.incidence.SegmentIntact entry e.val → free.incidence.SegmentIntact P.remaining e.val) ∧
      (∀ sa ∈ tail.steps, ∀ e : free.incidence.BottomEnd,
        free.incidence.edgeForm e.val ≠ .emptyEnd → free.incidence.SegmentIntact sa.1 e.val →
        (sa.2 ∩ free.incidence.segmentAtoms e.val).Nonempty →
        free.incidence.PieceIsThree sa.1 sa.2 ∨ free.incidence.PieceIsFour sa.1 sa.2 ∨
          free.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      let T := P.appendTally tail middle
      T.start = Finset.univ ∧ T.steps = P.steps ++ tail.steps ∧
      T.fourCount = P.fourCount + tail.fourCount ∧
      T.fourCount ≤ source.data.incidence.bondComponentNumber (R.atomsThinIio sel.zetaU \ Y) +
        source.data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU) ∧
      (∀ sa ∈ T.steps, free.incidence.PieceIsTwo sa.1 sa.2 ∨
        free.incidence.PieceIsThree sa.1 sa.2 ∨ free.incidence.PieceIsFour sa.1 sa.2 ∨
          free.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      (∀ sa ∈ T.steps, ∀ e : free.incidence.BottomEnd,
        free.incidence.edgeForm e.val ≠ .emptyEnd → free.incidence.SegmentIntact entry e.val →
        free.incidence.SegmentIntact sa.1 e.val →
        (sa.2 ∩ free.incidence.segmentAtoms e.val).Nonempty →
        free.incidence.PieceIsThree sa.1 sa.2 ∨ free.incidence.PieceIsFour sa.1 sa.2 ∨
          free.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      (∀ sa ∈ T.steps, ∀ e : free.incidence.BottomEnd,
        free.incidence.edgeForm e.val ≠ .emptyEnd → free.incidence.SegmentIntact entry e.val →
        ∀ p : free.incidence.Port, free.incidence.portEdge p = e.val → free.incidence.portAtom p ∈ sa.2 →
          3 ≤ free.incidence.degreeIn sa.1 (free.incidence.portAtom p) ∧
            (free.incidence.PieceIsThree sa.1 sa.2 ∨ free.incidence.PieceIsFour sa.1 sa.2 ∨
              free.incidence.PieceIsThirtyThreeA sa.1 sa.2)) ∧
      (∀ (d : ℕ) (D : source.data.incidence.SplittingData d),
        let nativeD := p1218_actual_output_splittingData source.data source.wellFormed A true D
        let inherited := q1217_inherited_link_splittingData nativeD free.links
        let actual := q1217_actual_tally_splittingData inherited T
        ((∀ (presentations : source.data.incidence.Definition73AtomBranchPresentationFamily)
            (_contact : ∀ atom, ((fun e => (D.x e, D.v e)), D.t) ∈
              (presentations atom).definition73RegularContactStateSet D.eps),
          (∀ first second : free.incidence.BottomEnd, first ≠ second →
            free.incidence.edgeForm first.val ≠ .emptyEnd →
            free.incidence.edgeForm second.val ≠ .emptyEnd →
            free.incidence.SegmentIntact entry first.val →
            dist (nativeD.x first.val) (nativeD.x second.val) ≤ nativeD.epsOneMinusUpsilon →
            ∃ sa ∈ T.steps,
              (free.incidence.IsGoodPiece sa.1 sa.2 actual ∨
                free.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
              (sa.2 ∩ (free.incidence.segmentAtoms first.val ∪
                free.incidence.segmentAtoms second.val)).Nonempty) ∧
          ∀ candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet source)),
            (q1217ActualSupportedNearEdges source lowest A closed candidate entry D).card ≤
              8 * T.steps.countP (fun sa => decide
                (free.incidence.IsGoodPiece sa.1 sa.2 actual ∨
                  free.incidence.PieceIsThirtyThreeA sa.1 sa.2))) ∧
        ∀ first second : free.incidence.BottomEnd, first ≠ second →
          free.incidence.edgeForm first.val ≠ .emptyEnd →
          free.incidence.edgeForm second.val ≠ .emptyEnd →
          free.incidence.SegmentIntact entry first.val →
          Sym2.mk first second ∈ free.links.linkPairFinset →
          ∃ sa ∈ T.steps,
            (free.incidence.IsGoodPiece sa.1 sa.2 actual ∨
              free.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
            (sa.2 ∩ (free.incidence.segmentAtoms first.val ∪
              free.incidence.segmentAtoms second.val)).Nonempty)) ∧
      ∀ candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet source)),
        ∀ (d : ℕ) (D : source.data.incidence.SplittingData d)
          (presentations : source.data.incidence.Definition73AtomBranchPresentationFamily)
          (_contact : ∀ atom, ((fun e => (D.x e, D.v e)), D.t) ∈
            (presentations atom).definition73RegularContactStateSet D.eps),
          let nativeD := p1218_actual_output_splittingData source.data source.wellFormed A true D
          (q1217ActualSupportedNearEdges source lowest A closed candidate entry D).card ≤
            8 * T.steps.countP (fun sa => decide
              (free.incidence.IsGoodPiece sa.1 sa.2 (q1217_actual_tally_splittingData nativeD T) ∨
                free.incidence.PieceIsThirtyThreeA sa.1 sa.2)) := by
  intro Y A closed free atoms nativeY view entry
  let wfFree := generalCutOutputData_wellFormed source.data source.wellFormed A true
  have regularFree := generalCutOutputData_isRegular source.data source.wellFormed A regular true
  have noTwoFree := p1218_actual_output_noTwoOvSegments source.data source.wellFormed noTwo A true
  obtain ⟨nativeFull, _empty, _order, _whole⟩ :=
    q1215_actual_free_band_thin_source source.data source.wellFormed full R ordered
      (layerSelectionLowestThin source.data.layers.bounds) sel.zetaU
  obtain ⟨_cuts, state, _outside, _sweep, P, _trace, _outsideStart, _outsideEnd, _sweepStart,
    _sweepEnd, _sweepSteps, _two, start, remaining, _steps, _cost, prefixBudget, prefixShapes,
    region, forest, noTop, keep, _freeY, four, terminal, segments⟩ :=
    q1217_actual_half_none_inner_prefix source lowest regular noTwo full R empty ordered sel forestUpper
  have forestRemaining : free.incidence.IsForestIn wfFree.linePathWellFormed.bondOrientation P.remaining :=
    remaining.symm ▸ forest
  have topRemaining : free.incidence.NoCTopFixedEndIn P.remaining P.remaining := remaining.symm ▸ noTop
  obtain ⟨rawSteps, rawFin, nativeTail, tail, _rawTrace, _rawTerminal, _nativeStart,
    _nativeRecorded, _nativeNoB, _nativeNo44, middle, mapped, _nativeFour, noB, no44,
    tailBudget, tailShapes, nativeFirst, tailOwner⟩ :=
    q1217_actual_fixed_forest_bottom_owner_replay free wfFree regularFree nativeFull noTwoFree
      wfFree.linePathWellFormed.bondOrientation P.remaining forestRemaining topRemaining
  have firstShapes := owner_integration_original_first_shapes free wfFree regularFree nativeFull
    P.remaining nativeTail tail middle mapped tailShapes nativeFirst
  have componentBound : (Finset.univ.filter (fun c : free.incidence.BondComponent Finset.univ =>
      (∀ a ∈ free.incidence.toyBondComponentAtoms Finset.univ c,
        free.incidence.degreeIn Finset.univ a = 4) ∧
        free.incidence.toyBondComponentAtoms Finset.univ c ⊆ P.remaining)).card ≤
      source.data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU) :=
    q1217_actual_half_none_full_component_budget source R empty ordered sel P.remaining
      (remaining.symm ▸ region)
  let T := P.appendTally tail middle
  have survival (e : free.incidence.BottomEnd) (nonempty : free.incidence.edgeForm e.val ≠ .emptyEnd)
      (intact : free.incidence.SegmentIntact entry e.val) :
      free.incidence.SegmentIntact P.remaining e.val := by
    rw [remaining]
    exact segments e nonempty intact
  have wholeFirst (sa : Finset free.incidence.Atom × Finset free.incidence.Atom)
      (member : sa ∈ T.steps) (e : free.incidence.BottomEnd)
      (nonempty : free.incidence.edgeForm e.val ≠ .emptyEnd)
      (retained : free.incidence.SegmentIntact entry e.val)
      (intact : free.incidence.SegmentIntact sa.1 e.val)
      (hit : (sa.2 ∩ free.incidence.segmentAtoms e.val).Nonempty) :
      free.incidence.PieceIsThree sa.1 sa.2 ∨ free.incidence.PieceIsFour sa.1 sa.2 ∨
        free.incidence.PieceIsThirtyThreeA sa.1 sa.2 := by
    change sa ∈ P.steps ++ tail.steps at member
    rcases List.mem_append.mp member with before | later
    · obtain ⟨a, member⟩ := hit
      obtain ⟨inPiece, onSegment⟩ := Finset.mem_inter.mp member
      exact False.elim (Finset.disjoint_left.mp
        (piece_disjoint_remaining P.steps P.start before) inPiece
        (survival e nonempty retained onSegment))
    · exact firstShapes sa later e nonempty intact hit
  have wholeOwner (sa : Finset free.incidence.Atom × Finset free.incidence.Atom)
      (member : sa ∈ T.steps) (e : free.incidence.BottomEnd)
      (nonempty : free.incidence.edgeForm e.val ≠ .emptyEnd)
      (retained : free.incidence.SegmentIntact entry e.val)
      (p : free.incidence.Port) (edge : free.incidence.portEdge p = e.val)
      (owned : free.incidence.portAtom p ∈ sa.2) :
      3 ≤ free.incidence.degreeIn sa.1 (free.incidence.portAtom p) ∧
        (free.incidence.PieceIsThree sa.1 sa.2 ∨ free.incidence.PieceIsFour sa.1 sa.2 ∨
          free.incidence.PieceIsThirtyThreeA sa.1 sa.2) := by
    change sa ∈ P.steps ++ tail.steps at member
    rcases List.mem_append.mp member with before | later
    · have onSegment : free.incidence.portAtom p ∈ free.incidence.segmentAtoms e.val :=
        edge ▸ free.incidence.portAtom_mem_segmentAtoms p
      exact False.elim (Finset.disjoint_left.mp
        (piece_disjoint_remaining P.steps P.start before) owned
        (survival e nonempty retained onSegment))
    · exact tailOwner sa later e nonempty (survival e nonempty retained) p edge owned
  have rawNear : ∀ candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet source)),
      ∀ (d : ℕ) (D : source.data.incidence.SplittingData d)
        (presentations : source.data.incidence.Definition73AtomBranchPresentationFamily)
        (_contact : ∀ atom, ((fun e => (D.x e, D.v e)), D.t) ∈
          (presentations atom).definition73RegularContactStateSet D.eps),
        let nativeD := p1218_actual_output_splittingData source.data source.wellFormed A true D
        (q1217ActualSupportedNearEdges source lowest A closed candidate entry D).card ≤
          8 * T.steps.countP (fun sa => decide
            (free.incidence.IsGoodPiece sa.1 sa.2 (q1217_actual_tally_splittingData nativeD T) ∨
              free.incidence.PieceIsThirtyThreeA sa.1 sa.2)) := by
    intro candidate d D presentations contact nativeD
    let nativePresentations := wfFree.definition73AtomBranchPresentationFamily
    have nativeContact := q1217_actual_output_regularContact source.data source.wellFormed A true
      D presentations contact nativePresentations
    have near : ∀ first second : free.incidence.BottomEnd, first ≠ second →
        free.incidence.edgeForm first.val ≠ .emptyEnd →
        free.incidence.edgeForm second.val ≠ .emptyEnd →
        free.incidence.SegmentIntact entry first.val →
        dist (nativeD.x first.val) (nativeD.x second.val) ≤ nativeD.epsOneMinusUpsilon →
        ∃ sa ∈ T.steps,
          (free.incidence.IsGoodPiece sa.1 sa.2 (q1217_actual_tally_splittingData nativeD T) ∨
            free.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
          (sa.2 ∩ (free.incidence.segmentAtoms first.val ∪
            free.incidence.segmentAtoms second.val)).Nonempty := by
      intro first second distinct firstNonempty secondNonempty intact close
      exact prefixed_near_good_or_pair free wfFree nativeFull P start tail middle firstShapes
        d nativeD nativePresentations nativeContact first second distinct firstNonempty secondNonempty
        (survival first firstNonempty intact) close
    apply effective_charged_count source lowest A closed candidate nativeD T
    intro edge
    obtain ⟨first, second, distinct, firstNonempty, secondNonempty, intact, pair, close⟩ :=
      (Finset.mem_filter.mp edge.property).2
    obtain ⟨sa, member, good, n, hit⟩ :=
      near first second distinct firstNonempty secondNonempty intact close
    obtain ⟨inPiece, onSegments⟩ := Finset.mem_inter.mp hit
    refine ⟨sa, member, good, ?_⟩
    rw [pair]
    rcases Finset.mem_union.mp onSegments with onFirst | onSecond
    · exact ⟨first, Sym2.mem_mk_left _ _, n, Finset.mem_inter.mpr ⟨inPiece, onFirst⟩⟩
    · exact ⟨second, Sym2.mem_mk_right _ _, n, Finset.mem_inter.mpr ⟨inPiece, onSecond⟩⟩
  refine ⟨P, tail, middle, start, remaining.symm ▸ keep, ?_, ?_, prefixBudget,
    noB, no44, tailBudget.trans componentBound, survival, firstShapes,
    start, rfl, proposition1217_appendTally_fourCount P tail middle, ?_, ?_, wholeFirst, wholeOwner, ?_, rawNear⟩
  · intro a selected
    rw [remaining]
    exact four a selected
  · intro a alive
    rw [remaining] at alive ⊢
    exact terminal a alive
  · rw [proposition1217_appendTally_fourCount]
    exact Nat.add_le_add prefixBudget (tailBudget.trans componentBound)
  · intro sa member
    change sa ∈ P.steps ++ tail.steps at member
    rcases List.mem_append.mp member with before | later
    · exact prefixShapes sa before
    · exact tailShapes sa later
  · intro d D nativeD inherited actual
    constructor
    · intro presentations contact
      let nativePresentations := wfFree.definition73AtomBranchPresentationFamily
      have nativeContact := q1217_actual_output_regularContact source.data source.wellFormed A true
        D presentations contact nativePresentations
      have inheritedContact : ∀ atom, ((fun e => (inherited.x e, inherited.v e)), inherited.t) ∈
          (nativePresentations atom).definition73RegularContactStateSet inherited.eps := nativeContact
      have near : ∀ first second : free.incidence.BottomEnd, first ≠ second →
          free.incidence.edgeForm first.val ≠ .emptyEnd →
          free.incidence.edgeForm second.val ≠ .emptyEnd →
          free.incidence.SegmentIntact entry first.val →
          dist (nativeD.x first.val) (nativeD.x second.val) ≤ nativeD.epsOneMinusUpsilon →
          ∃ sa ∈ T.steps,
            (free.incidence.IsGoodPiece sa.1 sa.2 actual ∨
              free.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
            (sa.2 ∩ (free.incidence.segmentAtoms first.val ∪
              free.incidence.segmentAtoms second.val)).Nonempty := by
        intro first second distinct firstNonempty secondNonempty intact close
        exact prefixed_near_good_or_pair free wfFree nativeFull P start tail middle firstShapes
          d inherited nativePresentations inheritedContact first second distinct firstNonempty secondNonempty
          (survival first firstNonempty intact) close
      refine ⟨near, ?_⟩
      intro candidate
      apply effective_charged_count source lowest A closed candidate inherited T
      intro edge
      obtain ⟨first, second, distinct, firstNonempty, secondNonempty, intact, pair, close⟩ :=
        (Finset.mem_filter.mp edge.property).2
      obtain ⟨sa, member, good, n, hit⟩ :=
        near first second distinct firstNonempty secondNonempty intact close
      obtain ⟨inPiece, onSegments⟩ := Finset.mem_inter.mp hit
      refine ⟨sa, member, good, ?_⟩
      rw [pair]
      rcases Finset.mem_union.mp onSegments with onFirst | onSecond
      · exact ⟨first, Sym2.mem_mk_left _ _, n, Finset.mem_inter.mpr ⟨inPiece, onFirst⟩⟩
      · exact ⟨second, Sym2.mem_mk_right _ _, n, Finset.mem_inter.mpr ⟨inPiece, onSecond⟩⟩
    · intro first second distinct firstNonempty secondNonempty intact linked
      exact prefixed_linked_good_or_pair free wfFree nativeFull P start tail middle firstShapes
        nativeD free.links first second distinct firstNonempty secondNonempty
        (survival first firstNonempty intact)
        ((q1217_linksEdges_bottom_iff wfFree.linePathWellFormed free.links first second).mpr linked)


/-- The actual half outside/sweep prefix and one forest tail are selected
before all physical data. Their same recorded tally supplies near and
inherited-LINK charges, with the raw 33A alternative left explicit. -/
theorem q1217_actual_half_none_uniform_linked_charged_tally
    (source : LabeledMolecule) (lowest : source.data.layers.bounds.ellLo = 1)
    (regular : source.data.incidence.IsRegular) (noTwo : source.data.incidence.NoTwoOvSegments)
    (full : source.data.IsFull) (R : source.data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, source.data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {gamma : ℕ} {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper source R gamma K)
    (forestUpper : source.data.incidence.IsForestIn source.wellFormed.linePathWellFormed.bondOrientation
      (R.atomsAtThin sel.zetaU)) :
    let Y := proposition1213Y R source.wellFormed.linePathWellFormed.bondOrientation
      (q1213BoundaryLines source sel.boundary) sel.lineSet none sel.zetaU
    let A := R.atomsThinIcc (layerSelectionLowestThin source.data.layers.bounds) sel.zetaU
    let closed : ∀ {ancestor descendant : source.data.incidence.Atom}, ancestor ∈ A →
      source.data.incidence.IsDescendant descendant ancestor → descendant ∈ A :=
        q1217_actual_half_band_descendant_closed source.data R empty ordered sel.zetaU
    let free := generalCutOutputData source.data source.wellFormed A true
    let atoms := generalCutOutputAtomEquiv source.data source.wellFormed A true
    let nativeY := Finset.univ.filter (fun a : free.incidence.Atom => (atoms a).val ∈ Y)
    let view := q1215_actual_output_thin_refinement source.data source.wellFormed A true R
    let entry := Finset.univ \ (view.atomsThinIio sel.zetaU \ nativeY)
    ∃ (P : free.incidence.proposition1217Run) (tail : free.incidence.proposition1217Tally)
        (middle : tail.start = P.remaining),
      P.start = Finset.univ ∧ nativeY ⊆ P.remaining ∧
      (∀ a ∈ nativeY, free.incidence.degreeIn P.remaining a = 4) ∧
      (∀ a ∈ P.remaining, free.incidence.degreeIn P.remaining a ≠ 2) ∧
      P.fourCount ≤ source.data.incidence.bondComponentNumber (R.atomsThinIio sel.zetaU \ Y) ∧
      tail.thirtyThreeBCount = 0 ∧ tail.fortyFourCount = 0 ∧
      tail.fourCount ≤ source.data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU) ∧
      (∀ e : free.incidence.BottomEnd, free.incidence.edgeForm e.val ≠ .emptyEnd →
        free.incidence.SegmentIntact entry e.val → free.incidence.SegmentIntact P.remaining e.val) ∧
      (∀ sa ∈ tail.steps, ∀ e : free.incidence.BottomEnd,
        free.incidence.edgeForm e.val ≠ .emptyEnd → free.incidence.SegmentIntact sa.1 e.val →
        (sa.2 ∩ free.incidence.segmentAtoms e.val).Nonempty →
        free.incidence.PieceIsThree sa.1 sa.2 ∨ free.incidence.PieceIsFour sa.1 sa.2 ∨
          free.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      let T := P.appendTally tail middle
      T.start = Finset.univ ∧ T.steps = P.steps ++ tail.steps ∧
      T.fourCount = P.fourCount + tail.fourCount ∧
      T.fourCount ≤ source.data.incidence.bondComponentNumber (R.atomsThinIio sel.zetaU \ Y) +
        source.data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU) ∧
      (∀ sa ∈ T.steps, free.incidence.PieceIsTwo sa.1 sa.2 ∨
        free.incidence.PieceIsThree sa.1 sa.2 ∨ free.incidence.PieceIsFour sa.1 sa.2 ∨
          free.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      (∀ sa ∈ T.steps, ∀ e : free.incidence.BottomEnd,
        free.incidence.edgeForm e.val ≠ .emptyEnd → free.incidence.SegmentIntact entry e.val →
        free.incidence.SegmentIntact sa.1 e.val →
        (sa.2 ∩ free.incidence.segmentAtoms e.val).Nonempty →
        free.incidence.PieceIsThree sa.1 sa.2 ∨ free.incidence.PieceIsFour sa.1 sa.2 ∨
          free.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      ∀ (d : ℕ) (D : source.data.incidence.SplittingData d),
        let nativeD := p1218_actual_output_splittingData source.data source.wellFormed A true D
        let inherited := q1217_inherited_link_splittingData nativeD free.links
        let actual := q1217_actual_tally_splittingData inherited T
        ((∀ (presentations : source.data.incidence.Definition73AtomBranchPresentationFamily)
            (_contact : ∀ atom, ((fun e => (D.x e, D.v e)), D.t) ∈
              (presentations atom).definition73RegularContactStateSet D.eps),
          (∀ first second : free.incidence.BottomEnd, first ≠ second →
            free.incidence.edgeForm first.val ≠ .emptyEnd →
            free.incidence.edgeForm second.val ≠ .emptyEnd →
            free.incidence.SegmentIntact entry first.val →
            dist (nativeD.x first.val) (nativeD.x second.val) ≤ nativeD.epsOneMinusUpsilon →
            ∃ sa ∈ T.steps,
              (free.incidence.IsGoodPiece sa.1 sa.2 actual ∨
                free.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
              (sa.2 ∩ (free.incidence.segmentAtoms first.val ∪
                free.incidence.segmentAtoms second.val)).Nonempty) ∧
          ∀ candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet source)),
            (q1217ActualSupportedNearEdges source lowest A closed candidate entry D).card ≤
              8 * T.steps.countP (fun sa => decide
                (free.incidence.IsGoodPiece sa.1 sa.2 actual ∨
                  free.incidence.PieceIsThirtyThreeA sa.1 sa.2))) ∧
        ∀ first second : free.incidence.BottomEnd, first ≠ second →
          free.incidence.edgeForm first.val ≠ .emptyEnd →
          free.incidence.edgeForm second.val ≠ .emptyEnd →
          free.incidence.SegmentIntact entry first.val →
          Sym2.mk first second ∈ free.links.linkPairFinset →
          ∃ sa ∈ T.steps,
            (free.incidence.IsGoodPiece sa.1 sa.2 actual ∨
              free.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
            (sa.2 ∩ (free.incidence.segmentAtoms first.val ∪
              free.incidence.segmentAtoms second.val)).Nonempty) := by
  intro Y A closed free atoms nativeY view entry
  obtain ⟨P, tail, middle, start, keep, four, noTwoRemaining, prefixBudget,
    noB, no44, tailBudget, survival, firstShapes, wholeStart, recorded, wholeFour,
    wholeBudget, shapes, wholeFirst, _owner, physical, _rawNear⟩ :=
    q1217_actual_half_none_uniform_linked_bottom_owner_tally source lowest regular noTwo full
      R empty ordered sel forestUpper
  exact ⟨P, tail, middle, start, keep, four, noTwoRemaining, prefixBudget,
    noB, no44, tailBudget, survival, firstShapes, wholeStart, recorded, wholeFour,
    wholeBudget, shapes, wholeFirst, physical⟩

end
end Boltzmann.HardSphere
