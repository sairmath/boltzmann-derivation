module

public import Boltzmann.Estimates.Prop1217ActualLinkSingletonGood
public import Boltzmann.Estimates.Prop1217StartingPhysicalHistory

/-!
# An original inherited link gives a good actual first-segment cut

Compare the two first cuts of the SAME complete tally. Definition 9.4's
existing inherited-variable relation carries the original link to those
ports. Equal cuts use the own-piece link clause; different cuts use the
later piece and the earlier port's actual recorded history. A 33A is paid
by the original physical Reduction 1. No distance restriction is imposed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

private theorem singleton_or_good
    {M : RawIncidence} {d : ℕ} (D : M.SplittingData d) (links : InitialLinkData M) (T : M.proposition1217Tally)
    (sa : Finset M.Atom × Finset M.Atom) (member : sa ∈ T.steps) (n : M.Atom) (inPiece : n ∈ sa.2)
    (shape : M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2)
    (reductionOne : ∀ H : Finset M.Atom, H ⊆ T.start → ∀ B : Finset M.Atom, B ⊆ H →
      M.PieceIsThirtyThreeA H B → M.IsGoodPiece H B D) :
    M.IsGoodPiece sa.1 sa.2 (q1217_actual_tally_splittingData (q1217_inherited_link_splittingData D links) T) ∨
      sa.2 = {n} ∧ (M.pieceDegree sa.1 sa.2 n = 3 ∨ M.pieceDegree sa.1 sa.2 n = 4) := by
  rcases shape with ⟨m, single, degree⟩ | ⟨m, single, degree⟩ | pair
  · have same : n = m := Finset.mem_singleton.mp (single ▸ inPiece)
    subst m
    exact Or.inr ⟨single, Or.inl degree⟩
  · have same : n = m := Finset.mem_singleton.mp (single ▸ inPiece)
    subst m
    exact Or.inr ⟨single, Or.inr degree⟩
  · apply Or.inl
    have good := reductionOne sa.1
      (proposition1217_state_subset_of_mem T.chain T.piece_subset T.head member)
      sa.2 (T.piece_subset sa member) pair
    have goodA : M.GoodThirtyThreeA sa.1 sa.2 D := by
      by_contra absent
      exact M.not_isNormalPiece_of_isGoodPiece good (Or.inr (Or.inr ⟨pair, absent⟩))
    exact Or.inr (Or.inl goodA)

/-- An original link between two intact distinct segments yields a
real good step on one of them. First cuts and their order are constructed;
the only local shape premise is discharged by the retained forest producer. -/
theorem q1217_actual_linked_segments_good_step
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
        M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2)
    (reductionOne : ∀ H : Finset M.Atom, H ⊆ T.start → ∀ B : Finset M.Atom, B ⊆ H →
      M.PieceIsThirtyThreeA H B → M.IsGoodPiece H B D) :
    ∃ sa ∈ T.steps, M.IsGoodPiece sa.1 sa.2 (q1217_actual_tally_splittingData (q1217_inherited_link_splittingData D links) T) ∧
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
  rcases singleton_or_good D links T sa memberA n inA
      (shapes sa memberA first (by simp) intactA ⟨n, Finset.mem_inter.mpr ⟨inA, onFirst⟩⟩)
      reductionOne with good | ⟨singleA, degreeA⟩
  · exact ⟨sa, memberA, good, hitA⟩
  rcases singleton_or_good D links T sb memberB m inB
      (shapes sb memberB second (by simp) intactB ⟨m, Finset.mem_inter.mpr ⟨inB, onSecond⟩⟩)
      reductionOne with good | ⟨singleB, degreeB⟩
  · exact ⟨sb, memberB, good, hitB⟩
  have portsLinked : (q1217_inherited_link_splittingData D links).initialLink
      (M.portEdge p) (M.portEdge q) := (linked.congr_left sameP).congr_right sameQ
  have pIntact := (M.segmentIntact_congr sa.1 sameP).mp intactA
  have qIntact := (M.segmentIntact_congr sb.1 sameQ).mp intactB
  by_cases equal : sa = sb
  · subst sb
    have sameAtom : n = m := Finset.singleton_inj.mp (singleA.symm.trans singleB)
    have ownerQHere : M.portAtom q = n := ownerQ.trans sameAtom.symm
    refine ⟨sa, memberA, ?_, hitA⟩
    rw [singleA] at degreeA ⊢
    exact q1217_actual_same_piece_link_singleton_good path acyclic top bottom full
      (q1217_inherited_link_splittingData D links) T sa.1 n p q
      ownerP ownerQHere pIntact qIntact (fun same => different
        (sameP.trans (same.trans (M.sameMaximalOvSegment_symm sameQ)))) degreeA portsLinked
  · rcases q1217_tally_steps_compare T memberA memberB equal with ⟨earlier, _⟩ | ⟨earlier, _⟩
    · refine ⟨sb, memberB, ?_, hitB⟩
      exact q1217_actual_earlier_link_singleton_good path acyclic top bottom full
        (q1217_inherited_link_splittingData D links) T sb sa
        memberB memberA earlier m singleB q p ownerQ qIntact (ownerP ▸ inA) liveP degreeB
        portsLinked.symm
    · refine ⟨sa, memberA, ?_, hitA⟩
      exact q1217_actual_earlier_link_singleton_good path acyclic top bottom full
        (q1217_inherited_link_splittingData D links) T sa sb
        memberA memberB earlier n singleA p q ownerP pIntact (ownerQ ▸ inB) liveQ degreeA portsLinked

end Boltzmann.HardSphere
