module

public import Boltzmann.Molecule.CompletedCandidateGridAssociated
public import Boltzmann.Molecule.CompletedCandidateCountNormalization

/-!
# Original physical particles of normalized candidate grid geometry

Read the complete original particle naming through the actual free-tail
extension and the same-horizon grid adapter. The existing derived count
equality then normalizes that actual reduction without rebuilding it.
Every normalized particle is the same original physical label under the
explicit finite-index cast, including empty and untouched lines.

No source-piece history, selected support or candidate atom identity is
assumed. The geometry remains on the original candidate's free continuation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Boltzmann.HardSphere
open scoped NNReal
noncomputable section

/-- The grid adapter retains the physical particle of the same original bottom edge. -/
theorem CompletedPrescribedTopologicalReduction.toAssociatedAtGrid_lineParticle
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau terminal : ℝ≥0}
    (reduction : CompletedPrescribedTopologicalReduction data epsilon gamma tau terminal)
    (grid : terminal = (data.layers.bounds.ellHi : ℝ≥0) * tau)
    (line : data.incidence.Line) :
    (reduction.toAssociatedAtGrid grid).lineParticle line =
      (reduction.segmentPieceEquiv (data.incidence.maximalOvSegmentOf
        (reduction.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1)).1.particle := by
  have horizon : associatedTransportTime data tau = terminal :=
    (associatedTransportTime_eq_reductionHorizon_of_ellLo_eq_one
      reduction.firstLayer_eq_one).trans grid.symm
  cases horizon
  rfl

namespace CompletedPrescribedCandidateLineRealization
variable {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau query : ℝ≥0}
  {labels : NormalizedLineLabeling ambient.incidence}
  {gamma : RawTrajectory d ambient.incidence.lineCount}
  (admissible : AdmissibleTrajectory epsilon gamma)
  {candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon
    (historyFreeContinuation (restrictTrajectory gamma query)) tau query}
  (lines : CompletedPrescribedCandidateLineRealization labels candidate)

/-- The extended associated geometry reads the same complete original particle naming. -/
theorem freeTailAssociatedAtGrid_lineParticle (line : candidate.data.incidence.Line) :
    (lines.freeTailAssociatedAtGrid admissible).lineParticle line = labels (lines.lineEquiv line) := by
  let extended := lines.freeTailCandidate admissible
    ((candidate.data.layers.bounds.ellHi : ℝ≥0) * tau)
    candidate.reduction.terminal_in_band.2.2
    (InPrescribedPositiveLayerBand.of_grid candidate.reduction.terminal_in_band.1
      candidate.reduction.tau_pos)
  refine (extended.reduction.toAssociatedAtGrid_lineParticle rfl line).trans ?_
  have named := (lines.freeTailLineRealization admissible
    ((candidate.data.layers.bounds.ellHi : ℝ≥0) * tau)
    candidate.reduction.terminal_in_band.2.2
    (InPrescribedPositiveLayerBand.of_grid candidate.reduction.terminal_in_band.1
      candidate.reduction.tau_pos)).segmentPiece_particle
        (candidate.reduction.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1
  change (extended.reduction.segmentPieceEquiv
    (candidate.data.incidence.maximalOvSegmentOf
      (candidate.reduction.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1)).1.particle =
      labels (lines.lineEquiv (candidate.data.incidence.lineOfEdge
        (candidate.reduction.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1)) at named
  rw [candidate.reduction.moleculeWellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf] at named
  exact named

/-- Normalize the actual grid reduction by the full-line count equality;
all phases and event clocks remain those of the existing reduction. -/
def normalizedFreeTailAssociatedAtGrid :
    AssociatedTopologicalReduction candidate.data epsilon
      (fun time particle => historyFreeContinuation (restrictTrajectory gamma query)
        time (Fin.cast lines.lineCount_eq particle)) tau :=
  (lines.freeTailAssociatedAtGrid admissible).castParticleCount lines.lineCount_eq.symm

/-- The normalized owner is exactly the original physical particle index
cast along the proved count equality. -/
theorem normalizedFreeTailAssociatedAtGrid_lineParticle
    (line : candidate.data.incidence.Line) :
    (lines.normalizedFreeTailAssociatedAtGrid admissible).lineParticleEquiv line =
      Fin.cast lines.lineCount_eq.symm (labels (lines.lineEquiv line)) := by
  change ((lines.freeTailAssociatedAtGrid admissible).castParticleCount
    lines.lineCount_eq.symm).lineParticle line = _
  rw [AssociatedTopologicalReduction.castParticleCount_lineParticle,
    lines.freeTailAssociatedAtGrid_lineParticle admissible]

end CompletedPrescribedCandidateLineRealization
end
end Boltzmann.Molecule
