module

public import Boltzmann.Molecule.CompletedPrescribedReduction
public import Boltzmann.Molecule.AssociatedReductionClockOrigin
public import Boltzmann.Molecule.AssociatedReductionLineParticleEquiv

/-!
# Exact particle-count normalization of candidate geometry

The actual full candidate/ambient line equivalence proves equality of the
two finite particle counts. A cast along that equality normalizes an
associated reduction without reconstructing its geometry: the same edge
phases and atom clocks are retained, and only the finite particle index is
cast. This permits the existing normalized trajectory-recovery theorems.

The candidate count equality is derived from its full line equivalence;
the generic cast exposes that equality explicitly. No physical history
equality or normalized target reduction is assumed. This does not choose
an arbitrary particle relabeling or replace the source-piece carrier.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Boltzmann.HardSphere
open scoped NNReal
noncomputable section

/-- The full physical line equivalence determines the exact candidate
particle count, including every empty or untouched line. -/
theorem CompletedPrescribedCandidateLineRealization.lineCount_eq
    {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau terminal : ℝ≥0}
    {labels : NormalizedLineLabeling ambient.incidence}
    {gamma : RawTrajectory d ambient.incidence.lineCount}
    {candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon gamma tau terminal}
    (lines : CompletedPrescribedCandidateLineRealization labels candidate) :
    candidate.data.incidence.lineCount = ambient.incidence.lineCount := by
  simpa only [Identity.card] using Fintype.card_congr lines.lineEquiv

namespace AssociatedTopologicalReduction

variable {d N N' : ℕ} {data : MoleculeData} {epsilon : ℝ}
  {gamma : RawTrajectory d N} {tau : ℝ≥0}

/-- A proved finite particle-count equality transports the SAME actual
reduction and trajectory, without choosing new geometric correspondences. -/
def castParticleCount (reduction : AssociatedTopologicalReduction data epsilon gamma tau)
    (count : N = N') :
    AssociatedTopologicalReduction data epsilon
      (fun query particle => gamma query (Fin.cast count.symm particle)) tau := by
  cases count
  exact reduction

/-- The absolute phases of every original edge remain literally unchanged. -/
theorem castParticleCount_absoluteClockEdgePhase
    (reduction : AssociatedTopologicalReduction data epsilon gamma tau) (count : N = N') :
    (reduction.castParticleCount count).absoluteClockEdgePhase = reduction.absoluteClockEdgePhase := by
  cases count
  rfl

/-- Every original absolute atom time survives the exact count cast. -/
theorem castParticleCount_absoluteClockAtomTimes
    (reduction : AssociatedTopologicalReduction data epsilon gamma tau) (count : N = N') :
    (reduction.castParticleCount count).absoluteClockAtomTimes = reduction.absoluteClockAtomTimes := by
  cases count
  rfl

/-- The represented physical particle is exactly the original index cast
along the same count equality, with no independent labeling choice. -/
theorem castParticleCount_lineParticle
    (reduction : AssociatedTopologicalReduction data epsilon gamma tau) (count : N = N')
    (line : data.incidence.Line) :
    (reduction.castParticleCount count).lineParticle line =
      Fin.cast count (reduction.lineParticle line) := by
  cases count
  rfl

end AssociatedTopologicalReduction
end
end Boltzmann.Molecule
