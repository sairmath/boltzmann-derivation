module

public import Boltzmann.Molecule.CompletedPrescribedReduction

/-!
# Exact particle-count transport of complete prescribed geometry

Transport the same actual prescribed reduction along a proved equality
of finite particle counts. The trajectory only casts its particle index;
every event clock and maximal piece retains its original physical owner.
The equality is later derived from the actual source-piece line carrier.
No target geometry, history equality or choice of relabeling is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.CompletedPrescribedTopologicalReduction
open Boltzmann.HardSphere
open scoped NNReal
noncomputable section

variable {d N N' : ℕ} {data : MoleculeData} {epsilon : ℝ}
  {gamma : RawTrajectory d N} {tau terminal : ℝ≥0}

/-- A proved count equality transports the same complete geometry,
including its actual terminal time, with only a finite particle-index cast. -/
def castParticleCount
    (reduction : CompletedPrescribedTopologicalReduction data epsilon gamma tau terminal)
    (count : N = N') :
    CompletedPrescribedTopologicalReduction data epsilon
      (fun time particle => gamma time (Fin.cast count.symm particle)) tau terminal := by
  cases count
  exact reduction

/-- Every actual event clock is unchanged by count transport. -/
theorem castParticleCount_eventTime
    (reduction : CompletedPrescribedTopologicalReduction data epsilon gamma tau terminal)
    (count : N = N') (atom : data.incidence.Atom) :
    (reduction.castParticleCount count).events.eventTime atom =
      reduction.events.eventTime atom := by
  cases count
  rfl

/-- The complete maximal-piece owner is the original physical particle
cast along the same equality, not an independently chosen label. -/
theorem castParticleCount_segmentPiece_particle
    (reduction : CompletedPrescribedTopologicalReduction data epsilon gamma tau terminal)
    (count : N = N') (segment : data.incidence.MaximalOvSegment) :
    ((reduction.castParticleCount count).segmentPieceEquiv segment).1.particle =
      Fin.cast count (reduction.segmentPieceEquiv segment).1.particle := by
  cases count
  rfl

end
end Boltzmann.Molecule.CompletedPrescribedTopologicalReduction
