module

public import Boltzmann.Molecule.CompletedCandidateTerminalPieces
public import Boltzmann.HardSphere.AlexanderMaximalPieceHorizon

/-!
# Unchanged global pieces under a candidate's own free-tail extension

Increasing the observation horizon of the literal history free continuation
adds no global maximal piece. Every later piece either already has an old
history member, or meets the candidate's complete top tail on the SAME
physical line. Genuine maximal-piece uniqueness then brings it back to the
old endpoint. The bijection changes only horizon-relevance proofs and keeps
the original particle, entire global carrier and virtual phase literally.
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

private theorem later_relevant
    (later : ℝ≥0) (after : query ≤ later)
    (piece : MaximalTrajectoryLinearPiece (historyFreeContinuation (restrictTrajectory gamma query)) query) :
    (closure piece.1.times ∩ Icc 0 later).Nonempty := by
  obtain ⟨time, near, bounded⟩ := piece.1.closureMeetsHorizon
  exact ⟨time, near, bounded.1, bounded.2.trans after⟩

include admissible lines in
private theorem earlier_relevant
    (later : ℝ≥0) (after : query ≤ later)
    (piece : MaximalTrajectoryLinearPiece (historyFreeContinuation (restrictTrajectory gamma query)) later) :
    (closure piece.1.times ∩ Icc 0 query).Nonempty := by
  obtain ⟨time, member⟩ := piece.1.nonempty
  by_cases before : time ≤ query
  · exact ⟨time, subset_closure member, zero_le, before⟩
  let line := lines.lineEquiv.symm (labels.symm piece.1.particle)
  let oldTop := candidate.reduction.segmentPieceEquiv (candidate.data.incidence.maximalOvSegmentOf
    (candidate.reduction.moleculeWellFormed.lineEndWellFormed.topEndOf line).1)
  let newTop := alexander_rehorizonMaximalPiece oldTop later (later_relevant later after oldTop)
  have sameParticle : newTop.1.particle = piece.1.particle := by
    change oldTop.1.particle = _
    rw [lines.segmentPiece_particle,
      candidate.reduction.moleculeWellFormed.lineEndWellFormed.lineOfEdge_topEndOf]
    simp only [line, Equiv.apply_symm_apply]
  have onTop : time ∈ newTop.1.times :=
    lines.ici_terminal_subset_topPiece admissible line (le_of_not_ge before)
  have equal := maximalTrajectoryLinearPiece_eq_of_mem newTop piece sameParticle onTop member
  have queryMember : query ∈ piece.1.times := by
    rw [← equal]
    exact lines.terminal_mem_topPiece admissible line
  exact ⟨query, subset_closure queryMember, zero_le, le_rfl⟩

include admissible lines in
/-- Increasing the horizon on the candidate's OWN literal free continuation
preserves the complete global maximal-piece carrier. This does not extend
the original trajectory beyond the old query or assume that it is free. -/
def largerHorizonPieceEquiv (later : ℝ≥0) (after : query ≤ later) :
    MaximalTrajectoryLinearPiece (historyFreeContinuation (restrictTrajectory gamma query)) query ≃
      MaximalTrajectoryLinearPiece (historyFreeContinuation (restrictTrajectory gamma query)) later where
  toFun piece := alexander_rehorizonMaximalPiece piece later (later_relevant later after piece)
  invFun piece := alexander_rehorizonMaximalPiece piece query (earlier_relevant admissible lines later after piece)
  left_inv piece := by
    apply Subtype.ext
    exact TrajectoryLinearPiece.alexander_ext _ _ rfl rfl
  right_inv piece := by
    apply Subtype.ext
    exact TrajectoryLinearPiece.alexander_ext _ _ rfl rfl

include admissible lines in
/-- The horizon equivalence keeps the literal particle, ENTIRE global
time carrier and virtual phase, not just their closed-history restrictions. -/
theorem largerHorizonPieceEquiv_readers (later : ℝ≥0) (after : query ≤ later)
    (piece : MaximalTrajectoryLinearPiece (historyFreeContinuation (restrictTrajectory gamma query)) query) :
    (lines.largerHorizonPieceEquiv admissible later after piece).1.particle = piece.1.particle ∧
      (lines.largerHorizonPieceEquiv admissible later after piece).1.times = piece.1.times ∧
      (lines.largerHorizonPieceEquiv admissible later after piece).1.virtualPhase = piece.1.virtualPhase :=
  ⟨rfl, rfl, rfl⟩

end
end Boltzmann.Molecule.CompletedPrescribedCandidateLineRealization
