module

public import Boltzmann.Molecule.CompletedCandidateTerminalPieces
public import Boltzmann.Molecule.TrajectoryPieceClosedHistoryCarrier

/-!
# Actual original boundary carriers of every genuine geometric candidate

The candidate and original actual bottom pieces have the SAME carriers
inside the whole closed history, through their shared initial value. At
the terminal query each candidate top piece is matched to an original
actual edge by the actual maximal-piece inverse. That edge has the same
physical line, contains the query, and agrees in closed-history carrier
and virtual phase with the candidate top piece.

The terminal edge is derived from the actual piece. It is not asserted to
be the original edge selected by the arbitrary submolecule embedding.
Global carriers outside the history, atom identities, clipped layers and
geometric whole/piece witness transfer are not identified by this result.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Definition317CandidateBoundaryCarriers
open Classical Set Boltzmann.HardSphere
open scoped NNReal
noncomputable section

variable {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau query : ℝ≥0}
variable {labels : NormalizedLineLabeling ambient.incidence}
variable {gamma : RawTrajectory d ambient.incidence.lineCount}
variable {candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon
  (historyFreeContinuation (restrictTrajectory gamma query)) tau query}
variable (lines : CompletedPrescribedCandidateLineRealization labels candidate)
variable (whole : AssociatedTopologicalReduction ambient epsilon gamma tau)
variable (named : whole.lineParticleEquiv = labels)

include named in
private theorem actual_particle (edge : ambient.incidence.Edge) :
    (whole.segmentPieceEquiv (ambient.incidence.maximalOvSegmentOf edge)).1.particle =
      labels (ambient.incidence.lineOfEdge edge) := by
  rw [whole.segmentPiece_particle_eq_lineParticle]
  change whole.lineParticleEquiv _ = _
  rw [named]

include named in
/-- The genuine candidate bottom and the actual original bottom have
exactly the SAME carrier throughout the closed query history, including
both endpoints and every untouched line. No admissibility or D premise
is added to the two existing actual geometric reductions. -/
theorem bottomPiece_closedHistory_carrier_eq (line : candidate.data.incidence.Line) :
    (candidate.reduction.segmentPieceEquiv (candidate.data.incidence.maximalOvSegmentOf
      (candidate.reduction.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1)).1.times ∩ Icc 0 query =
    (whole.segmentPieceEquiv (ambient.incidence.maximalOvSegmentOf
      (whole.moleculeWellFormed.lineEndWellFormed.bottomEndOf (lines.lineEquiv line)).1)).1.times ∩ Icc 0 query := by
  apply maximalTrajectoryLinearPiece_closedHistory_carrier_eq
  · intro time bounded
    funext particle
    simp only [historyFreeContinuation, dite_eq_left bounded, restrictTrajectory]
  · rw [lines.segmentPiece_particle, actual_particle whole named,
      candidate.reduction.moleculeWellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf,
      whole.moleculeWellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf]
  · exact (zero_le : (0 : ℝ≥0) ≤ query)
  · exact lines.zero_mem_bottomPiece line
  · exact whole.zero_mem_bottomPiece (lines.lineEquiv line)

include named in
/-- Every candidate top is realized at the query by a concrete original
actual edge on the SAME full physical line. Its complete closed-history
carrier and virtual phase agree. The original edge is obtained from the
actual maximal-piece inverse, not from an assumed embedding alignment. -/
theorem exists_actual_terminal_edge
    (admissible : AdmissibleTrajectory epsilon gamma)
    (bounded : query ≤ associatedTransportTime ambient tau)
    (line : candidate.data.incidence.Line) :
    ∃ edge : ambient.incidence.Edge,
      ambient.incidence.lineOfEdge edge = lines.lineEquiv line ∧
      query ∈ (whole.segmentPieceEquiv (ambient.incidence.maximalOvSegmentOf edge)).1.times ∧
      (candidate.reduction.segmentPieceEquiv (candidate.data.incidence.maximalOvSegmentOf
        (candidate.reduction.moleculeWellFormed.lineEndWellFormed.topEndOf line).1)).1.times ∩ Icc 0 query =
        (whole.segmentPieceEquiv (ambient.incidence.maximalOvSegmentOf edge)).1.times ∩ Icc 0 query ∧
      (candidate.reduction.segmentPieceEquiv (candidate.data.incidence.maximalOvSegmentOf
        (candidate.reduction.moleculeWellFormed.lineEndWellFormed.topEndOf line).1)).1.virtualPhase =
        whole.localClockEdgePhase edge := by
  obtain ⟨piece, properties, _⟩ := existsUnique_maximalTrajectoryLinearPiece_through_time
    gamma (associatedTransportTime ambient tau) (labels (lines.lineEquiv line)) query bounded
  obtain ⟨segment, segmentEq⟩ := whole.segmentPieceEquiv.surjective piece
  obtain ⟨edge, member⟩ := segment.nonempty
  have segmentOf : ambient.incidence.maximalOvSegmentOf edge = segment :=
    (ambient.incidence.existsUnique_maximalOvSegment edge).unique
      (ambient.incidence.mem_maximalOvSegmentOf edge) member
  have edgePiece : whole.segmentPieceEquiv (ambient.incidence.maximalOvSegmentOf edge) = piece := by
    rw [segmentOf, segmentEq]
  have owner : ambient.incidence.lineOfEdge edge = lines.lineEquiv line := by
    apply labels.injective
    rw [← actual_particle whole named edge, edgePiece]
    exact properties.1
  have queryIn : query ∈ (whole.segmentPieceEquiv (ambient.incidence.maximalOvSegmentOf edge)).1.times := by
    rw [edgePiece]
    exact properties.2
  refine ⟨edge, owner, queryIn, ?_, ?_⟩
  · apply maximalTrajectoryLinearPiece_closedHistory_carrier_eq
    · intro time before
      funext particle
      simp only [historyFreeContinuation, dite_eq_left before, restrictTrajectory]
    · rw [lines.segmentPiece_particle, actual_particle whole named, owner,
        candidate.reduction.moleculeWellFormed.lineEndWellFormed.lineOfEdge_topEndOf]
    · exact (le_rfl : query ≤ query)
    · exact lines.terminal_mem_topPiece admissible line
    · exact queryIn
  · have actualPhase :=
      (whole.segmentPieceEquiv (ambient.incidence.maximalOvSegmentOf edge)).1.freeFlight.virtualPhase_eq_freeTransport_neg queryIn
    change whole.localClockEdgePhase edge = _ at actualPhase
    rw [actual_particle whole named, owner] at actualPhase
    exact (lines.topPiece_virtualPhase_eq_inverse_terminal admissible line).trans actualPhase.symm

end
end Boltzmann.Molecule.Definition317CandidateBoundaryCarriers
