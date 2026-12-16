module

public import Boltzmann.Molecule.Definition73LineTraversalRegularity
public import Boltzmann.Molecule.Definition73AssembledLineTrajectory

/-!
# Three actual particlewise fields of the assembled trajectory

Locked source: arXiv:2408.07818v3, Definitions 3.1(2), 3.7--3.8 and
Remark 7.4(1), printed pages 26--28 and 64--65. These statements concern
the actual line-assembled RawTrajectory with its original normalized labels,
not a supplied aligned trajectory or a separate single-particle model.

Each nonempty coordinate inherits the proved regularity of its internally
selected complete traversal; every empty-line coordinate is literal free
transport of its original bottom phase. Thus all labels, including empty
lines and the zero-particle carrier, are retained. The first two fields allow
arbitrary real event times. Continuous position additionally uses exactly
the original complete regular C-state and strict parent-time inequalities.

No global velocity-discontinuity discreteness, collision law, admissibility,
maximal-piece certificate, physical indicator or Proposition 7.5 is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LinePathWellFormed

open Classical Set Boltzmann.HardSphere
open scoped NNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- Every actual normalized particle has the existing exact piecewise
free-flight property. Empty lines use an empty breakpoint set. -/
theorem piecewiseAffineParticle_definition73AssembledTrajectory
    (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
    (phases : Definition73AllEdgePhaseConfiguration d M)
    (times : Definition73RealAtomTimes M) (particle : Fin M.lineCount) :
    PiecewiseAffineParticle
      (hpath.definition73AssembledTrajectory labels phases times) particle := by
  obtain ⟨line, rfl⟩ := labels.surjective particle
  by_cases hempty : M.edgeForm (hpath.lineEnds.bottomEndOf line).1 = .emptyEnd
  · refine ⟨∅, Set.finite_empty.isDiscrete, ?_⟩
    intro lower upper _ _
    apply particleFreeFlightOn_iff_exists_freeTransport.mpr
    refine ⟨phases (hpath.lineEnds.bottomEndOf line).1, ?_⟩
    intro query _
    dsimp only
    rw [hpath.definition73AssembledTrajectory_line,
      hpath.definition73LinePhasePath_of_empty line hempty]
  · unfold PiecewiseAffineParticle ParticleFreeFlightOn trajectoryPosition trajectoryVelocity
    simp_rw [hpath.definition73AssembledTrajectory_line]
    simp only [definition73LinePhasePath, dite_eq_right hempty]
    exact (hpath.definition73CertifiedLineTraversal line hempty).2.1.piecewiseAffineParticle_definition73PhasePath_nonnegative
      phases times

/-- Every actual normalized velocity is left continuous at all nonnegative
times, including zero, without contact or parent-order hypotheses. -/
theorem velocityLeftContinuousAt_definition73AssembledTrajectory
    (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
    (phases : Definition73AllEdgePhaseConfiguration d M)
    (times : Definition73RealAtomTimes M) (particle : Fin M.lineCount)
    (query : ℝ≥0) :
    VelocityLeftContinuousAt
      (hpath.definition73AssembledTrajectory labels phases times) particle query := by
  obtain ⟨line, rfl⟩ := labels.surjective particle
  change ContinuousWithinAt (fun time : ℝ≥0 ↦
    (hpath.definition73AssembledTrajectory labels phases times time (labels line)).2)
    (Iic query) query
  simp_rw [hpath.definition73AssembledTrajectory_line]
  by_cases hempty : M.edgeForm (hpath.lineEnds.bottomEndOf line).1 = .emptyEnd
  · simp only [definition73LinePhasePath, dite_eq_left hempty]
    exact continuousWithinAt_const
  · simp only [definition73LinePhasePath, dite_eq_right hempty]
    exact (hpath.definition73CertifiedLineTraversal line hempty).2.1.velocityLeftContinuousAt_definition73PhasePath_nonnegative
      phases times query

/-- Actual complete regular C-data give continuous positions for every
normalized particle. The genuine strict parent ordering is retained. -/
theorem continuous_position_definition73AssembledTrajectory_of_regular
    (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hC : M.IsCMolecule)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (horder : ∀ parent child, M.Parent parent child → state.2 child < state.2 parent)
    (particle : Fin M.lineCount) :
    Continuous (trajectoryPosition
      (hpath.definition73AssembledTrajectory labels state.1 state.2) particle) := by
  obtain ⟨line, rfl⟩ := labels.surjective particle
  change Continuous (fun time : ℝ≥0 ↦
    (hpath.definition73AssembledTrajectory labels state.1 state.2 time (labels line)).1)
  simp_rw [hpath.definition73AssembledTrajectory_line]
  by_cases hempty : M.edgeForm (hpath.lineEnds.bottomEndOf line).1 = .emptyEnd
  · simp only [definition73LinePhasePath, dite_eq_left hempty, Kinetic.freeTransport]
    fun_prop
  · have hcontinuous :=
      (hpath.definition73CertifiedLineTraversal line hempty).2.1.continuous_position_definition73PhasePath_of_regular
        hpath presentations epsilon state hC hregular horder
    simp only [definition73LinePhasePath, dite_eq_right hempty]
    exact hcontinuous.comp NNReal.continuous_coe

end

end Boltzmann.Molecule.RawIncidence.LinePathWellFormed
