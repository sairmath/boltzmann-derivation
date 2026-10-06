module

public import Boltzmann.Estimates.Prop1217ActualInitialLinkPositionGain
public import Boltzmann.Estimates.Prop1217StartingPhysicalHistory

/-!
# Two actual first segment cuts produce a good step

Construct both first cuts from the same complete tally. The actual tree
compares them; equal cuts use the two-port position alternative and distinct
cuts use the earlier port's generated history. Original regular contact
states transport the original segment-end distance exactly. Only the local
UP first-cut shape and standing physical Reduction 1 remain inputs here;
no first atom, step map, chronology or goodness witness is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

private theorem singleton_or_good
    {M : RawIncidence} {d : ℕ} (D : M.SplittingData d) (T : M.proposition1217Tally)
    (sa : Finset M.Atom × Finset M.Atom) (member : sa ∈ T.steps) (n : M.Atom) (inPiece : n ∈ sa.2)
    (shape : M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2)
    (reductionOne : ∀ H : Finset M.Atom, H ⊆ T.start → ∀ B : Finset M.Atom, B ⊆ H →
      M.PieceIsThirtyThreeA H B → M.IsGoodPiece H B D) :
    M.IsGoodPiece sa.1 sa.2 (q1217_actual_tally_splittingData D T) ∨
      sa.2 = {n} ∧ (M.pieceDegree sa.1 sa.2 n = 3 ∨ M.pieceDegree sa.1 sa.2 n = 4) := by
  rcases shape with ⟨m, single, degree⟩ | ⟨m, single, degree⟩ | pair
  · have same : n = m := Finset.mem_singleton.mp (single ▸ inPiece)
    subst m
    exact Or.inr ⟨single, Or.inl degree⟩
  · have same : n = m := Finset.mem_singleton.mp (single ▸ inPiece)
    subst m
    exact Or.inr ⟨single, Or.inr degree⟩
  · apply Or.inl
    apply q1217_starting_good_actual_tally D T
    apply q1217_starting_goodA_of_original_good D sa.1 sa.2 pair
    exact reductionOne sa.1
      (proposition1217_state_subset_of_mem T.chain T.piece_subset T.head member)
      sa.2 (T.piece_subset sa member) pair

/-- A close pair of distinct original segments gives a genuine good step
meeting one of them. Both first cuts and their actual order are constructed.
The first-cut shape is a local execution obligation, not a final gain oracle. -/
theorem q1217_actual_close_segments_good_step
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
        M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2)
    (reductionOne : ∀ H : Finset M.Atom, H ⊆ T.start → ∀ B : Finset M.Atom, B ⊆ H →
      M.PieceIsThirtyThreeA H B → M.IsGoodPiece H B D) :
    ∃ sa ∈ T.steps, M.IsGoodPiece sa.1 sa.2 (q1217_actual_tally_splittingData D T) ∧
      (sa.2 ∩ (M.segmentAtoms first ∪ M.segmentAtoms second)).Nonempty := by
  obtain ⟨_preA, sa, _postA, n, p, _recordedA, memberA, inA, onFirst, ownerP, sameP, intactA,
    _earlierA, liveP, _historyP⟩ := q1217_actual_first_segment_cut path full D T first firstNonempty firstIntact
  obtain ⟨_preB, sb, _postB, m, q, _recordedB, memberB, inB, onSecond, ownerQ, sameQ, intactB,
    _earlierB, liveQ, _historyQ⟩ := q1217_actual_first_segment_cut path full D T second secondNonempty secondIntact
  have hitA : (sa.2 ∩ (M.segmentAtoms first ∪ M.segmentAtoms second)).Nonempty :=
    ⟨n, Finset.mem_inter.mpr ⟨inA, Finset.mem_union_left _ onFirst⟩⟩
  have hitB : (sb.2 ∩ (M.segmentAtoms first ∪ M.segmentAtoms second)).Nonempty :=
    ⟨m, Finset.mem_inter.mpr ⟨inB, Finset.mem_union_right _ onSecond⟩⟩
  rcases singleton_or_good D T sa memberA n inA
      (shapes sa memberA first (by simp) intactA ⟨n, Finset.mem_inter.mpr ⟨inA, onFirst⟩⟩)
      reductionOne with good | ⟨singleA, degreeA⟩
  · exact ⟨sa, memberA, good, hitA⟩
  rcases singleton_or_good D T sb memberB m inB
      (shapes sb memberB second (by simp) intactB ⟨m, Finset.mem_inter.mpr ⟨inB, onSecond⟩⟩)
      reductionOne with good | ⟨singleB, degreeB⟩
  · exact ⟨sb, memberB, good, hitB⟩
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
    refine ⟨sa, memberA, ?_, hitA⟩
    rw [singleA] at degreeA ⊢
    exact q1217_actual_same_piece_close_singleton_good path acyclic top bottom full D T sa.1 n p q
      ownerP ownerQHere pIntact qIntact (fun same => different
        (sameP.trans (same.trans (M.sameMaximalOvSegment_symm sameQ)))) degreeA portsClose
  · rcases q1217_tally_steps_compare T memberA memberB equal with ⟨earlier, _⟩ | ⟨earlier, _⟩
    · refine ⟨sb, memberB, ?_, hitB⟩
      exact q1217_actual_earlier_close_singleton_good path acyclic top bottom full D T sb sa
        memberB memberA earlier m singleB q p ownerQ qIntact (ownerP ▸ inA) liveP degreeB
        (by simpa only [dist_comm] using portsClose)
    · refine ⟨sa, memberA, ?_, hitA⟩
      exact q1217_actual_earlier_close_singleton_good path acyclic top bottom full D T sa sb
        memberA memberB earlier n singleA p q ownerP pIntact (ownerQ ▸ inB) liveQ degreeA portsClose

end Boltzmann.HardSphere
