module

public import Boltzmann.Estimates.Prop1217ActualNearBadThirtyThreeCount

/-!
# The same actual near tally retains its normal shapes and union charge

The actual outside prefix, degree-two sweep and forest tail construct one
complete tally. Every supported close effective edge meets a genuine good
step or a literal ThirtyThreeA step of that same tally. The original
capacity counts at most eight edge identities per charged step.

The normal shapes are retained from that actual construction. No
Reduction1, raw-good transport count, near-count target or final-bad
identification is supplied as an input.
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

/-- One actual forest tail appended to the same original prefix supplies
good-or-33A steps for close partners, including already-cut partners.
Its Four budget is the original full-component budget of the retained set.
The tail and its complete history are chosen BEFORE all physical data and
dimensions, so the SAME cutting works for every original physical state. -/
private theorem uniform_prefixed_close_good_or_pair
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
      (presentations atom).definition73RegularContactStateSet D.eps),
      ∀ first second : data.incidence.BottomEnd, first ≠ second →
        data.incidence.edgeForm first.val ≠ .emptyEnd →
        data.incidence.edgeForm second.val ≠ .emptyEnd →
        data.incidence.SegmentIntact runBefore.remaining first.val →
        dist (D.x first.val) (D.x second.val) ≤ D.epsOneMinusUpsilon →
        ∃ sa ∈ T.steps,
          (data.incidence.IsGoodPiece sa.1 sa.2
            (q1217_actual_tally_splittingData D T) ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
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
  intro d D presentations contact first second different firstNonempty secondNonempty firstIntact close
  have initialFirst : M.SegmentIntact T.start first.val := by rw [start]; exact Finset.subset_univ _
  have initialSecond : M.SegmentIntact T.start second.val := by rw [start]; exact Finset.subset_univ _
  by_cases secondIntact : M.SegmentIntact runBefore.remaining second.val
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
    have subset : sa.1 ⊆ runBefore.remaining := middle ▸
      proposition1217_state_subset_of_mem tail.chain tail.piece_subset tail.head inTail
    have broken : ¬ M.SegmentIntact sa.1 second.val := fun live => secondIntact (live.mono subset)
    refine ⟨sa, member, ?_, n, Finset.mem_inter.mpr ⟨inPiece, Finset.mem_union_left _ onFirst⟩⟩
    exact broken_close_good_or_pair wf.linePathWellFormed wf.parentAcyclic
      wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts full D T presentations contact sa member
      first.val second.val intact hit (bottom_segment_nonempty second secondNonempty)
      initialSecond broken close (firstShapes sa inTail first firstNonempty intact hit)

private theorem half_none_shape_close_good_or_pair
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
      let T := P.appendTally tail middle
      T.start = Finset.univ ∧ T.steps = P.steps ++ tail.steps ∧
      T.fourCount = P.fourCount + tail.fourCount ∧
      T.fourCount ≤ source.data.incidence.bondComponentNumber (R.atomsThinIio sel.zetaU \ Y) +
        source.data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU) ∧
      (∀ sa ∈ T.steps, free.incidence.PieceIsTwo sa.1 sa.2 ∨
        free.incidence.PieceIsThree sa.1 sa.2 ∨ free.incidence.PieceIsFour sa.1 sa.2 ∨
        free.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      ∀ (d : ℕ) (D : source.data.incidence.SplittingData d)
    (presentations : source.data.incidence.Definition73AtomBranchPresentationFamily)
    (_contact : ∀ atom, ((fun e => (D.x e, D.v e)), D.t) ∈
      (presentations atom).definition73RegularContactStateSet D.eps),
      let nativeD := p1218_actual_output_splittingData source.data source.wellFormed A true D
      ∀ first second : free.incidence.BottomEnd, first ≠ second →
        free.incidence.edgeForm first.val ≠ .emptyEnd →
        free.incidence.edgeForm second.val ≠ .emptyEnd →
        free.incidence.SegmentIntact entry first.val →
        dist (nativeD.x first.val) (nativeD.x second.val) ≤ nativeD.epsOneMinusUpsilon →
        ∃ sa ∈ T.steps,
          (free.incidence.IsGoodPiece sa.1 sa.2
            (q1217_actual_tally_splittingData nativeD T) ∨ free.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
          (sa.2 ∩ (free.incidence.segmentAtoms first.val ∪
            free.incidence.segmentAtoms second.val)).Nonempty := by
  intro Y A free atoms nativeY view entry
  let wfFree := generalCutOutputData_wellFormed source.data source.wellFormed A true
  have regularFree := generalCutOutputData_isRegular source.data source.wellFormed A regular true
  have noTwoFree := p1218_actual_output_noTwoOvSegments source.data source.wellFormed noTwo A true
  obtain ⟨nativeFull, _empty, _order, _whole⟩ := q1215_actual_free_band_thin_source source.data source.wellFormed full R ordered
    (layerSelectionLowestThin source.data.layers.bounds) sel.zetaU
  obtain ⟨_cuts, state, _outside, _sweep, P, _trace, _outsideStart, _outsideEnd, _sweepStart,
    _sweepEnd, _sweepSteps, _two, start, remaining, _steps, _cost, prefixBudget, prefixShapes,
    region, forest, noTop, keep, _freeY, four, terminal, segments⟩ :=
    q1217_actual_half_none_inner_prefix source lowest regular noTwo full R empty ordered sel forestUpper
  have forestRemaining : free.incidence.IsForestIn wfFree.linePathWellFormed.bondOrientation P.remaining :=
    remaining.symm ▸ forest
  have topRemaining : free.incidence.NoCTopFixedEndIn P.remaining P.remaining := remaining.symm ▸ noTop
  obtain ⟨tail, middle, noB, no44, tailBudget, fullStart, fullSteps, exactCost, good⟩ :=
    uniform_prefixed_close_good_or_pair free wfFree regularFree noTwoFree nativeFull
      wfFree.linePathWellFormed.bondOrientation P start forestRemaining topRemaining
  have count : (Finset.univ.filter (fun c : free.incidence.BondComponent Finset.univ =>
      (∀ a ∈ free.incidence.toyBondComponentAtoms Finset.univ c,
        free.incidence.degreeIn Finset.univ a = 4) ∧
        free.incidence.toyBondComponentAtoms Finset.univ c ⊆ P.remaining)).card ≤
      source.data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU) :=
    q1217_actual_half_none_full_component_budget source R empty ordered sel P.remaining (remaining.symm ▸ region)
  have paid := tailBudget.trans count
  refine ⟨P, tail, middle, start, remaining.symm ▸ keep, ?_, ?_, prefixBudget,
    noB, no44, paid, fullStart, fullSteps, exactCost, ?_, ?_, ?_⟩
  · intro a selected
    rw [remaining]
    exact four a selected
  · intro a alive
    rw [remaining] at alive ⊢
    exact terminal a alive
  · rw [exactCost]
    exact Nat.add_le_add prefixBudget paid

  · intro sa member
    change sa ∈ P.steps ++ tail.steps at member
    rcases List.mem_append.mp member with before | later
    · exact prefixShapes sa before
    · rcases tail.elementary sa later with two | three | four | pair | pair44
      · exact Or.inl two
      · exact Or.inr (Or.inl three)
      · exact Or.inr (Or.inr (Or.inl four))
      · refine Or.inr (Or.inr (Or.inr ?_))
        by_contra absent
        exact (List.countP_eq_zero.mp noB sa later) (decide_eq_true ⟨pair, absent⟩)
      · exact False.elim ((List.countP_eq_zero.mp no44 sa later) (decide_eq_true pair44))

  · intro d D presentations contact nativeD
    let nativePresentations := wfFree.definition73AtomBranchPresentationFamily
    have nativeContact := q1217_actual_output_regularContact source.data source.wellFormed A true
      D presentations contact nativePresentations
    intro first second distinct firstNonempty secondNonempty intact close
    apply good d nativeD nativePresentations nativeContact first second distinct firstNonempty secondNonempty _ close
    rw [remaining]
    exact segments first firstNonempty intact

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


/-- One actual source cutting supplies its precise start, original Four
budget, normal raw shapes and good-or-33A near charge on the same physical
state and supported effective-edge entry set. -/
theorem q1217_actual_half_none_near_charged_shape_tally
    (source : LabeledMolecule) (lowest : source.data.layers.bounds.ellLo = 1)
    (regular : source.data.incidence.IsRegular) (noTwo : source.data.incidence.NoTwoOvSegments)
    (full : source.data.IsFull) (R : source.data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, source.data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {gamma : ℕ} {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper source R gamma K)
    (forestUpper : source.data.incidence.IsForestIn source.wellFormed.linePathWellFormed.bondOrientation
      (R.atomsAtThin sel.zetaU))
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet source)))
    {d : ℕ} (D : source.data.incidence.SplittingData d)
    (presentations : source.data.incidence.Definition73AtomBranchPresentationFamily)
    (contact : ∀ atom, ((fun e => (D.x e, D.v e)), D.t) ∈
      (presentations atom).definition73RegularContactStateSet D.eps) :
    let Y := proposition1213Y R source.wellFormed.bondOrientation (q1213BoundaryLines source sel.boundary)
      sel.lineSet none sel.zetaU
    let A := R.atomsThinIcc (layerSelectionLowestThin source.data.layers.bounds) sel.zetaU
    let closed : ∀ {ancestor descendant : source.data.incidence.Atom}, ancestor ∈ A →
      source.data.incidence.IsDescendant descendant ancestor → descendant ∈ A :=
        q1217_actual_half_band_descendant_closed source.data R empty ordered sel.zetaU
    let free := generalCutOutputData source.data source.wellFormed A true
    let atoms := generalCutOutputAtomEquiv source.data source.wellFormed A true
    let nativeY := Finset.univ.filter (fun a : free.incidence.Atom => (atoms a).val ∈ Y)
    let view := q1215_actual_output_thin_refinement source.data source.wellFormed A true R
    let entry := Finset.univ \ (view.atomsThinIio sel.zetaU \ nativeY)
    let nativeD := p1218_actual_output_splittingData source.data source.wellFormed A true D
    ∃ T : free.incidence.proposition1217Tally, T.start = Finset.univ ∧
      T.fourCount ≤ source.data.incidence.bondComponentNumber (R.atomsThinIio sel.zetaU \ Y) +
        source.data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU) ∧
      (∀ sa ∈ T.steps, free.incidence.PieceIsTwo sa.1 sa.2 ∨
        free.incidence.PieceIsThree sa.1 sa.2 ∨ free.incidence.PieceIsFour sa.1 sa.2 ∨
        free.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      (q1217ActualSupportedNearEdges source lowest A closed candidate entry D).card ≤
        8 * T.steps.countP (fun sa => decide
          (free.incidence.IsGoodPiece sa.1 sa.2 (q1217_actual_tally_splittingData nativeD T) ∨
            free.incidence.PieceIsThirtyThreeA sa.1 sa.2)) := by
  intro Y A closed free atoms nativeY view entry nativeD
  obtain ⟨P, tail, middle, _start, _keep, _four, _terminal, _prefixBudget, _noB, _no44,
    _tailBudget, fullStart, _fullSteps, _exactCost, fullBudget, shapes, good⟩ :=
    half_none_shape_close_good_or_pair source lowest regular noTwo full R empty ordered
      sel forestUpper
  specialize good d D presentations contact
  let T := P.appendTally tail middle
  refine ⟨T, fullStart, fullBudget, shapes, ?_⟩
  apply effective_charged_count source lowest A closed candidate nativeD T
  intro edge
  obtain ⟨first, second, distinct, firstNonempty, secondNonempty, intact, pair, close⟩ :=
    (Finset.mem_filter.mp edge.property).2
  obtain ⟨sa, member, actualGood, n, hit⟩ :=
    good first second distinct firstNonempty secondNonempty intact close
  obtain ⟨inPiece, onSegments⟩ := Finset.mem_inter.mp hit
  refine ⟨sa, member, actualGood, ?_⟩
  rw [pair]
  rcases Finset.mem_union.mp onSegments with onFirst | onSecond
  · exact ⟨first, Sym2.mem_mk_left _ _, n, Finset.mem_inter.mpr ⟨inPiece, onFirst⟩⟩
  · exact ⟨second, Sym2.mem_mk_right _ _, n, Finset.mem_inter.mpr ⟨inPiece, onSecond⟩⟩


/-- Choose the complete actual prefix and forest tail before all physical
states and OWN candidates. The SAME tally retains its original Four budget
and charges every supported near edge to a genuine good-or-33A step. -/
theorem q1217_actual_half_none_uniform_near_charged_shape_tally
    (source : LabeledMolecule) (lowest : source.data.layers.bounds.ellLo = 1)
    (regular : source.data.incidence.IsRegular) (noTwo : source.data.incidence.NoTwoOvSegments)
    (full : source.data.IsFull) (R : source.data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, source.data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {gamma : ℕ} {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper source R gamma K)
    (forestUpper : source.data.incidence.IsForestIn source.wellFormed.linePathWellFormed.bondOrientation
      (R.atomsAtThin sel.zetaU)) :
    let Y := proposition1213Y R source.wellFormed.bondOrientation (q1213BoundaryLines source sel.boundary)
      sel.lineSet none sel.zetaU
    let A := R.atomsThinIcc (layerSelectionLowestThin source.data.layers.bounds) sel.zetaU
    let closed : ∀ {ancestor descendant : source.data.incidence.Atom}, ancestor ∈ A →
      source.data.incidence.IsDescendant descendant ancestor → descendant ∈ A :=
        q1217_actual_half_band_descendant_closed source.data R empty ordered sel.zetaU
    let free := generalCutOutputData source.data source.wellFormed A true
    let atoms := generalCutOutputAtomEquiv source.data source.wellFormed A true
    let nativeY := Finset.univ.filter (fun a : free.incidence.Atom => (atoms a).val ∈ Y)
    let view := q1215_actual_output_thin_refinement source.data source.wellFormed A true R
    let entry := Finset.univ \ (view.atomsThinIio sel.zetaU \ nativeY)
    ∃ T : free.incidence.proposition1217Tally, T.start = Finset.univ ∧
      T.fourCount ≤ source.data.incidence.bondComponentNumber (R.atomsThinIio sel.zetaU \ Y) +
        source.data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU) ∧
      (∀ sa ∈ T.steps, free.incidence.PieceIsTwo sa.1 sa.2 ∨
        free.incidence.PieceIsThree sa.1 sa.2 ∨ free.incidence.PieceIsFour sa.1 sa.2 ∨
        free.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      ∀ (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet source)))
        (d : ℕ) (D : source.data.incidence.SplittingData d)
        (presentations : source.data.incidence.Definition73AtomBranchPresentationFamily)
        (_contact : ∀ atom, ((fun e => (D.x e, D.v e)), D.t) ∈
          (presentations atom).definition73RegularContactStateSet D.eps),
      let nativeD := p1218_actual_output_splittingData source.data source.wellFormed A true D
      (q1217ActualSupportedNearEdges source lowest A closed candidate entry D).card ≤
        8 * T.steps.countP (fun sa => decide
          (free.incidence.IsGoodPiece sa.1 sa.2 (q1217_actual_tally_splittingData nativeD T) ∨
            free.incidence.PieceIsThirtyThreeA sa.1 sa.2)) := by
  intro Y A closed free atoms nativeY view entry
  obtain ⟨P, tail, middle, _start, _keep, _four, _terminal, _prefixBudget, _noB, _no44,
    _tailBudget, fullStart, _fullSteps, _exactCost, fullBudget, shapes, good⟩ :=
    half_none_shape_close_good_or_pair source lowest regular noTwo full R empty ordered
      sel forestUpper
  let T := P.appendTally tail middle
  refine ⟨T, fullStart, fullBudget, shapes, ?_⟩
  intro candidate d D presentations contact nativeD
  apply effective_charged_count source lowest A closed candidate nativeD T
  intro edge
  obtain ⟨first, second, distinct, firstNonempty, secondNonempty, intact, pair, close⟩ :=
    (Finset.mem_filter.mp edge.property).2
  obtain ⟨sa, member, actualGood, n, hit⟩ :=
    good d D presentations contact first second distinct firstNonempty secondNonempty intact close
  obtain ⟨inPiece, onSegments⟩ := Finset.mem_inter.mp hit
  refine ⟨sa, member, actualGood, ?_⟩
  rw [pair]
  rcases Finset.mem_union.mp onSegments with onFirst | onSecond
  · exact ⟨first, Sym2.mem_mk_left _ _, n, Finset.mem_inter.mpr ⟨inPiece, onFirst⟩⟩
  · exact ⟨second, Sym2.mem_mk_right _ _, n, Finset.mem_inter.mpr ⟨inPiece, onSecond⟩⟩

end
end Boltzmann.HardSphere
