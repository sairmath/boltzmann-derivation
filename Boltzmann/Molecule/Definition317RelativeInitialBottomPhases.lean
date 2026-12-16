module

public import Boltzmann.Molecule.CompletedCandidateInitialBottomPhases
public import Boltzmann.Molecule.Definition317GeometricPrescription

/-!
# Original initial bottom phases in every genuine relative candidate

The candidate bottom phase and the original actual bottom phase are both
the SAME named physical initial phase. This holds on every full line,
including lines with no selected atom, using only the actual supplied
reduction and closed-history continuation. No cut-time restriction, strict
domain or global admissibility is needed for this initial reader.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Definition317RelativeInitialBottomPhases
open Classical Boltzmann.HardSphere
open scoped NNReal
noncomputable section

/-- Every candidate bottom reads the SAME actual original bottom's local
phase along its existing full physical line equivalence. This includes
empty and atom-free selected lines without adding an alignment premise. -/
theorem bottom_local_phase
    {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau query : ℝ≥0}
    {labels : NormalizedLineLabeling ambient.incidence}
    {gamma : RawTrajectory d ambient.incidence.lineCount}
    {candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon
      (historyFreeContinuation (restrictTrajectory gamma query)) tau query}
    (lines : CompletedPrescribedCandidateLineRealization labels candidate)
    (whole : AssociatedTopologicalReduction ambient epsilon gamma tau)
    (named : whole.lineParticleEquiv = labels)
    (line : candidate.data.incidence.Line) :
    (candidate.reduction.segmentPieceEquiv (candidate.data.incidence.maximalOvSegmentOf
      (candidate.reduction.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1)).1.virtualPhase =
        whole.localClockEdgePhase
          (whole.moleculeWellFormed.lineEndWellFormed.bottomEndOf (lines.lineEquiv line)).1 := by
  rw [lines.bottomPiece_virtualPhase_eq_initial, whole.localClockEdgePhase_bottomEndOf_eq_initial]
  have originalLabel : whole.lineParticle (lines.lineEquiv line) = labels (lines.lineEquiv line) := by
    change whole.lineParticleEquiv (lines.lineEquiv line) = labels (lines.lineEquiv line)
    rw [named]
  rw [originalLabel]
  simp only [historyFreeContinuation, dite_eq_left (zero_le : (0 : ℝ≥0) ≤ query), restrictTrajectory]

end
end Boltzmann.Molecule.Definition317RelativeInitialBottomPhases
