module

public import Boltzmann.Molecule.AssociatedReductionTrajectoryRecovery
public import Boltzmann.Molecule.Definition73ActualReductionCoordinateUniqueness

/-!
# Actual trajectory uniqueness after the induced particle reindexing

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8,
Definition 3.22, Remark 3.24 and Remark 7.4(1), printed pages 27--28,
32--33 and 64--65. The original normalized particle count gives each
actual associated reduction its own genuine line/particle equivalence.
This equivalence is not identified with an externally chosen labeling.

Two reductions with the SAME layer width and complete original absolute
edge/time state have the same inverse-clock state. Their actual trajectory
recovery theorems and the existing assembled line reader therefore agree
on the ORIGINAL closed local window when each trajectory is indexed by
its own actual owner of the same original line. No equality of their
independent physical particle labels is required.

The second result uses the proved original-coordinate uniqueness outside
one ordinary ALL-bottom null set, before choosing either normalized
trajectory, the common width or either actual reduction. All bottom ends,
including empty ends, remain in this reference volume and in the two
literal bottom equalities.

No reduction existence, measurable choice, equality outside the original
window, prescribed-dynamics or oracle identity is asserted. In particular,
the same physical initial configuration alone is NOT substituted for the
same original line-indexed bottom: distinct induced labelings may read
different original bottom tuples from that configuration.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Boltzmann.HardSphere
open scoped NNReal

noncomputable section

namespace AssociatedTopologicalReduction

/-- Equality of the complete original absolute coordinates recovers the
two actual trajectories after their genuine line/particle reindexing, on
the same ORIGINAL closed local window and with no label agreement premise. -/
theorem eqOn_lineParticle_reindexed_of_absoluteClockState_eq
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    {gamma₁ gamma₂ : RawTrajectory d data.incidence.lineCount}
    (first : AssociatedTopologicalReduction data epsilon gamma₁ tau)
    (second : AssociatedTopologicalReduction data epsilon gamma₂ tau)
    (stateEq : (first.absoluteClockEdgePhase, first.absoluteClockAtomTimes) =
      (second.absoluteClockEdgePhase, second.absoluteClockAtomTimes)) :
    Set.EqOn
      (fun query line ↦ gamma₁ query (first.lineParticleEquiv line))
      (fun query line ↦ gamma₂ query (second.lineParticleEquiv line))
      (associatedReductionTimeWindow data tau) := by
  intro query queryIn
  funext line
  have firstReader := congrFun
    (first.eqOn_definition73AssembledTrajectory_absoluteClock_symm queryIn)
    (first.lineParticleEquiv line)
  have secondReader := congrFun
    (second.eqOn_definition73AssembledTrajectory_absoluteClock_symm queryIn)
    (second.lineParticleEquiv line)
  rw [first.moleculeWellFormed.linePathWellFormed.definition73AssembledTrajectory_line]
    at firstReader
  rw [second.moleculeWellFormed.linePathWellFormed.definition73AssembledTrajectory_line]
    at secondReader
  rw [stateEq] at firstReader
  exact firstReader.trans secondReader.symm

end AssociatedTopologicalReduction

namespace RawIncidence.Definition73AtomLinearization

/-- One ordinary original-bottom exceptional set precedes ALL pairs of
actual normalized reductions at a common width. Matching that bottom
forces their actual trajectories to agree after induced line reindexing. -/
theorem ae_definition73BottomEndPhase_actualReduction_trajectory_unique_reindexed
    {data : MoleculeData} {d : ℕ}
    (schedule : data.incidence.Definition73AtomLinearization)
    (hpath : data.incidence.LinePathWellFormed)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᵐ bottom : Definition73BottomEndPhaseConfiguration d data.incidence ∂volume,
      ∀ (gamma₁ gamma₂ : RawTrajectory d data.incidence.lineCount) (tau : ℝ≥0)
        (first : AssociatedTopologicalReduction data epsilon gamma₁ tau)
        (second : AssociatedTopologicalReduction data epsilon gamma₂ tau),
        definition73BottomEndPhaseRestriction first.absoluteClockEdgePhase = bottom →
        definition73BottomEndPhaseRestriction second.absoluteClockEdgePhase = bottom →
        Set.EqOn
          (fun query line ↦ gamma₁ query (first.lineParticleEquiv line))
          (fun query line ↦ gamma₂ query (second.lineParticleEquiv line))
          (associatedReductionTimeWindow data tau) := by
  filter_upwards
    [schedule.ae_definition73BottomEndPhase_actualReduction_coordinates_unique
      hpath presentations hd he] with bottom unique
  intro gamma₁ gamma₂ tau first second firstBottom secondBottom
  exact first.eqOn_lineParticle_reindexed_of_absoluteClockState_eq second
    (unique data.incidence.lineCount data.incidence.lineCount
      gamma₁ gamma₂ tau tau first second firstBottom secondBottom)

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule
