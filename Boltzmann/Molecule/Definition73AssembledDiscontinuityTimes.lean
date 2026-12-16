module

public import Boltzmann.Molecule.Definition73AssembledLineTrajectory

/-!
# Actual assembled velocity discontinuities have finite event support

Locked source: arXiv:2408.07818v3, Definitions 3.1(2), 3.7--3.8 and
Remark 7.4(1), printed pages 26--28 and 64--65. The literal finite traversal
syntax is continuous in velocity away from its recorded real atom times.
The actual molecule-wide assembly therefore has velocity discontinuities
only at nonnegative times in the range of its original atom-time tuple.

The breakpoint carrier is the exact coercion preimage of that finite real
range: negative event times are not clamped to zero. Empty lines retain their
original free-transport phases and cannot contribute a discontinuity. No
event-order, contact, event-finiteness or phase-alignment assumption is added.

This proves the genuine global discrete-discontinuity field, separately from
the particlewise free-flight and continuity results. It does not prove that
every recorded event is realized, the collision law, full admissibility,
topological reduction, physical-indicator equality or Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical Filter Set Boltzmann.HardSphere
open scoped NNReal Topology

noncomputable section

variable {M : RawIncidence} {d : ℕ}

private theorem velocity_continuous_splice_of_ne
    (phase : PhasePoint d) (cutoff : ℝ) (after : ℝ → PhasePoint d)
    (query : ℝ) (hquery : query ≠ cutoff)
    (hafter : ContinuousAt (fun time ↦ (after time).2) query) :
    ContinuousAt (fun time ↦
      (if time ≤ cutoff then Kinetic.freeTransport time phase else after time).2) query := by
  rcases lt_or_gt_of_ne hquery with hbefore | hafterTime
  · apply (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ phase.2) query).congr
    filter_upwards [Iio_mem_nhds hbefore] with time htime
    change time < cutoff at htime
    simp only [ite_eq_left htime.le, Kinetic.freeTransport]
  · apply hafter.congr
    filter_upwards [Ioi_mem_nhds hafterTime] with time htime
    change cutoff < time at htime
    simp only [ite_eq_right (not_le_of_gt htime)]

namespace LineTraversal

/-- The actual real velocity path is continuous away from every recorded
atom time, even when those real times are negative, repeated or unordered. -/
theorem continuousAt_velocity_definition73PhasePath_of_notMem
    {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top)
    (phases : Definition73AllEdgePhaseConfiguration d M)
    (times : Definition73RealAtomTimes M) (query : ℝ)
    (hquery : ∀ atom ∈ walk.atoms, query ≠ times atom) :
    ContinuousAt (fun time ↦ (walk.definition73PhasePath phases times time).2) query := by
  induction walk generalizing query with
  | @finish incoming top atom serial =>
      simpa only [definition73PhasePath] using
        velocity_continuous_splice_of_ne (phases incoming) (times atom)
          (fun time ↦ Kinetic.freeTransport time (phases top)) query
          (hquery atom (by simp)) continuousAt_const
  | @step incoming bond top child parent serial parentVia rest ih =>
      have hrest : ∀ atom ∈ rest.atoms, query ≠ times atom := by
        intro atom hatom
        exact hquery atom (by simp only [atoms, List.mem_cons]; exact Or.inr hatom)
      simpa only [definition73PhasePath] using
        velocity_continuous_splice_of_ne (phases incoming) (times child)
          (rest.definition73PhasePath phases times) query
          (hquery child (by simp)) (ih query hrest)

/-- The literal nonnegative-axis restriction preserves away-time velocity
continuity, including the relative topology at zero. -/
theorem velocityContinuousAt_definition73PhasePath_nonnegative_of_notMem
    {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top)
    (phases : Definition73AllEdgePhaseConfiguration d M)
    (times : Definition73RealAtomTimes M) (query : ℝ≥0)
    (hquery : ∀ atom ∈ walk.atoms, (query : ℝ) ≠ times atom) :
    VelocityContinuousAt
      (fun time : ℝ≥0 ↦ fun _ : Fin 1 ↦
        walk.definition73PhasePath phases times (time : ℝ)) 0 query := by
  change ContinuousAt
    (fun time : ℝ≥0 ↦ (walk.definition73PhasePath phases times (time : ℝ)).2) query
  exact (walk.continuousAt_velocity_definition73PhasePath_of_notMem
    phases times (query : ℝ) hquery).comp NNReal.continuous_coe.continuousAt

end LineTraversal

namespace LinePathWellFormed

/-- Every actual assembled velocity discontinuity occurs at one of the
original atom times; this is an inclusion, not an event-realization claim. -/
theorem velocityDiscontinuityTimes_definition73AssembledTrajectory_subset
    (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
    (phases : Definition73AllEdgePhaseConfiguration d M)
    (times : Definition73RealAtomTimes M) :
    velocityDiscontinuityTimes (hpath.definition73AssembledTrajectory labels phases times) ⊆
      (fun query : ℝ≥0 ↦ (query : ℝ)) ⁻¹' Set.range times := by
  rintro query ⟨particle, hdiscontinuous⟩
  by_contra hnot
  have hquery : ∀ atom : M.Atom, (query : ℝ) ≠ times atom := by
    intro atom hequal
    exact hnot ⟨atom, hequal.symm⟩
  apply hdiscontinuous
  obtain ⟨line, rfl⟩ := labels.surjective particle
  change ContinuousAt (fun time : ℝ≥0 ↦
    (hpath.definition73AssembledTrajectory labels phases times time (labels line)).2) query
  simp_rw [hpath.definition73AssembledTrajectory_line]
  by_cases hempty : M.edgeForm (hpath.lineEnds.bottomEndOf line).1 = .emptyEnd
  · simp only [definition73LinePhasePath, dite_eq_left hempty]
    exact continuousAt_const
  · simp only [definition73LinePhasePath, dite_eq_right hempty]
    exact (hpath.definition73CertifiedLineTraversal line hempty).2.1.velocityContinuousAt_definition73PhasePath_nonnegative_of_notMem
      phases times query (fun atom _ ↦ hquery atom)

/-- Actual finite molecular syntax gives a finite global discontinuity set.
No finiteness theorem about arbitrary admissible trajectories is used. -/
theorem velocityDiscontinuityTimes_definition73AssembledTrajectory_finite
    (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
    (phases : Definition73AllEdgePhaseConfiguration d M)
    (times : Definition73RealAtomTimes M) :
    (velocityDiscontinuityTimes
      (hpath.definition73AssembledTrajectory labels phases times)).Finite :=
  ((Set.finite_range times).preimage NNReal.coe_injective.injOn).subset
    (hpath.velocityDiscontinuityTimes_definition73AssembledTrajectory_subset labels phases times)

/-- The exact global discrete-discontinuity field for the assembled path. -/
theorem velocityDiscontinuityTimes_definition73AssembledTrajectory_isDiscrete
    (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
    (phases : Definition73AllEdgePhaseConfiguration d M)
    (times : Definition73RealAtomTimes M) :
    IsDiscrete (velocityDiscontinuityTimes
      (hpath.definition73AssembledTrajectory labels phases times)) :=
  (hpath.velocityDiscontinuityTimes_definition73AssembledTrajectory_finite
    labels phases times).isDiscrete

end LinePathWellFormed

end

end Boltzmann.Molecule.RawIncidence
