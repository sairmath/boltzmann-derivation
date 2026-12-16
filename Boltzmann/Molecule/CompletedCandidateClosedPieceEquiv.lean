module

public import Boltzmann.Molecule.ClosedHistoryMaximalPieceEquiv
public import Boltzmann.Molecule.CompletedCandidateTerminalPieces

/-!
# All genuine candidate segments correspond to original observed pieces

Every global piece of a freely completed candidate actually meets its
closed history. If a member lies after the query, the candidate's top piece
on the same full physical line contains that member and the query; genuine
maximal-piece uniqueness identifies the pieces. This includes empty lines.

The full original candidate segment carrier is therefore in bijection with
the original trajectory's global maximal pieces ACTUALLY meeting the closed
history. Particle labels, exact closed-history carriers and virtual phases
are preserved. Original terminal outgoing pieces touching only in closure
are not inserted into an incoming-history candidate. No original molecular
atom/edge identity, source-piece restriction or geometric gate is inferred.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.CompletedPrescribedCandidateLineRealization
open Classical Set Boltzmann.HardSphere
open scoped NNReal
noncomputable section

variable {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau query : ℝ≥0}
variable {labels : NormalizedLineLabeling ambient.incidence}
variable {gamma : RawTrajectory d ambient.incidence.lineCount}
variable (admissible : AdmissibleTrajectory epsilon gamma)
variable {candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon
  (historyFreeContinuation (restrictTrajectory gamma query)) tau query}
variable (lines : CompletedPrescribedCandidateLineRealization labels candidate)

include admissible lines in
/-- Every genuine candidate segment represents a global piece with an
actual point in the closed history. Mere closure relevance is strengthened
using the derived full terminal tail on the SAME physical line. -/
theorem segmentPiece_meets_closedHistory (segment : candidate.data.incidence.MaximalOvSegment) :
    ((candidate.reduction.segmentPieceEquiv segment).1.times ∩ Icc 0 query).Nonempty := by
  obtain ⟨time, member⟩ := (candidate.reduction.segmentPieceEquiv segment).1.nonempty
  by_cases before : time ≤ query
  · exact ⟨time, member, zero_le, before⟩
  obtain ⟨edge, edgeMember⟩ := segment.nonempty
  have segmentOf : candidate.data.incidence.maximalOvSegmentOf edge = segment :=
    (candidate.data.incidence.existsUnique_maximalOvSegment edge).unique
      (candidate.data.incidence.mem_maximalOvSegmentOf edge) edgeMember
  let line := candidate.data.incidence.lineOfEdge edge
  let top := (candidate.reduction.moleculeWellFormed.lineEndWellFormed.topEndOf line).1
  have topMember : time ∈ (candidate.reduction.segmentPieceEquiv
      (candidate.data.incidence.maximalOvSegmentOf top)).1.times :=
    lines.ici_terminal_subset_topPiece admissible line (le_of_not_ge before)
  have particle : (candidate.reduction.segmentPieceEquiv segment).1.particle =
      (candidate.reduction.segmentPieceEquiv (candidate.data.incidence.maximalOvSegmentOf top)).1.particle := by
    rw [← segmentOf, lines.segmentPiece_particle edge, lines.segmentPiece_particle top]
    rw [candidate.reduction.moleculeWellFormed.lineEndWellFormed.lineOfEdge_topEndOf]
  have same := maximalTrajectoryLinearPiece_eq_of_mem (candidate.reduction.segmentPieceEquiv segment)
    (candidate.reduction.segmentPieceEquiv (candidate.data.incidence.maximalOvSegmentOf top)) particle member topMember
  refine ⟨query, ?_, zero_le, le_rfl⟩
  rw [same]
  exact lines.terminal_mem_topPiece admissible line

include admissible lines in
private def observedSegmentEquiv : candidate.data.incidence.MaximalOvSegment ≃
    {piece : MaximalTrajectoryLinearPiece (historyFreeContinuation (restrictTrajectory gamma query)) query //
      (piece.1.times ∩ Icc 0 query).Nonempty} where
  toFun segment := ⟨candidate.reduction.segmentPieceEquiv segment, lines.segmentPiece_meets_closedHistory admissible segment⟩
  invFun piece := candidate.reduction.segmentPieceEquiv.symm piece.1
  left_inv segment := candidate.reduction.segmentPieceEquiv.symm_apply_apply segment
  right_inv piece := Subtype.ext (candidate.reduction.segmentPieceEquiv.apply_symm_apply piece.1)

include admissible lines in
/-- The ENTIRE original candidate segment carrier is in bijection with
the original trajectory's maximal pieces actually meeting this closed
history. Both global piece carriers are retained as existing objects. -/
def actualClosedHistoryPieceEquiv (horizon : ℝ≥0) (bounded : query ≤ horizon) :
    candidate.data.incidence.MaximalOvSegment ≃
      {piece : MaximalTrajectoryLinearPiece gamma horizon // (piece.1.times ∩ Icc 0 query).Nonempty} :=
  (observedSegmentEquiv admissible lines).trans
    (closedHistoryMaximalPieceEquiv
      (fun time before => by
        funext particle
        simp only [historyFreeContinuation, dite_eq_left before, restrictTrajectory])
      le_rfl bounded)

include admissible lines in
/-- The complete segment-to-original-piece equivalence retains the
physical particle, the full closed-history carrier and the virtual phase;
these are derived readers of the constructed equivalence. -/
theorem actualClosedHistoryPieceEquiv_readers (horizon : ℝ≥0) (bounded : query ≤ horizon)
    (segment : candidate.data.incidence.MaximalOvSegment) :
    (lines.actualClosedHistoryPieceEquiv admissible horizon bounded segment).1.1.particle =
        (candidate.reduction.segmentPieceEquiv segment).1.particle ∧
      (lines.actualClosedHistoryPieceEquiv admissible horizon bounded segment).1.1.times ∩ Icc 0 query =
        (candidate.reduction.segmentPieceEquiv segment).1.times ∩ Icc 0 query ∧
      (lines.actualClosedHistoryPieceEquiv admissible horizon bounded segment).1.1.virtualPhase =
        (candidate.reduction.segmentPieceEquiv segment).1.virtualPhase := by
  exact closedHistoryMaximalPieceEquiv_readers
    (fun time before => by
      funext particle
      simp only [historyFreeContinuation, dite_eq_left before, restrictTrajectory])
    le_rfl bounded (observedSegmentEquiv admissible lines segment)

end
end Boltzmann.Molecule.CompletedPrescribedCandidateLineRealization
