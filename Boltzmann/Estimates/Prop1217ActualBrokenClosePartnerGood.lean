module

public import Boltzmann.Estimates.Prop1217ActualBrokenPartnerGood
public import Boltzmann.Estimates.Prop1217ActualCloseSegmentsGoodStep

/-!
# An already-cut close partner gives actual physical goodness

Use the actual earlier first cut and regular segment positions. Keep D's
physical fields and initialLink unchanged; only the SAME tally supplies
its chronological history. Earlier pieces need no first-cut shape premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- A retained segment spatially close to an already-cut original partner
makes its current step good. The SAME tally constructs the earlier live
port; no shape condition is imposed on that earlier piece. -/
theorem q1217_actual_broken_close_partner_good_step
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
    (shape : M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2)
    (reductionOne : ∀ H : Finset M.Atom, H ⊆ T.start → ∀ B : Finset M.Atom, B ⊆ H →
      M.PieceIsThirtyThreeA H B → M.IsGoodPiece H B D) :
    M.IsGoodPiece sa.1 sa.2
      (q1217_actual_tally_splittingData D T) := by
  obtain ⟨n, hit⟩ := hit
  obtain ⟨inPiece, onSegment⟩ := Finset.mem_inter.mp hit
  obtain ⟨p, owner, same⟩ := (M.mem_segmentAtoms first n).mp onSegment
  have singleton : M.IsGoodPiece sa.1 sa.2
      (q1217_actual_tally_splittingData D T) ∨
      sa.2 = {n} ∧ (M.pieceDegree sa.1 sa.2 n = 3 ∨ M.pieceDegree sa.1 sa.2 n = 4) := by
    rcases shape with ⟨m, single, degree⟩ | ⟨m, single, degree⟩ | pair
    · have equal : n = m := Finset.mem_singleton.mp (single ▸ inPiece)
      subst m
      exact Or.inr ⟨single, Or.inl degree⟩
    · have equal : n = m := Finset.mem_singleton.mp (single ▸ inPiece)
      subst m
      exact Or.inr ⟨single, Or.inr degree⟩
    · apply Or.inl
      have good := reductionOne sa.1
        (proposition1217_state_subset_of_mem T.chain T.piece_subset T.head current)
        sa.2 (T.piece_subset sa current) pair
      apply q1217_starting_good_actual_tally D T
      exact q1217_starting_goodA_of_original_good D sa.1 sa.2 pair good
  rcases singleton with good | ⟨single, degree⟩
  · exact good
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

end Boltzmann.HardSphere
