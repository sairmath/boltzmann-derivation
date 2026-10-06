module

public import Boltzmann.HardSphere.ExtendedDynamics
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Topology.DiscreteSubset

/-!
# Literal nonnegative-time translation of a bare trajectory

Locked source: arXiv:2408.07818v3, equation (1.3), Definition 3.7,
and the E-flow restart argument in Appendix A, printed pages 27 and 187.

These helpers retain the exact path `gamma (time + start)`, its pointwise
within-derivative equation, and its original particle labels.  Reflection of
velocity discontinuities is proved only at positive translated times.  The
admissibility theorem excludes a collision at the restart endpoint explicitly;
it makes no finite-history, separation, realization, or uniqueness assertion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Filter Set
open scoped NNReal Topology

noncomputable section

/-- The literal tail of a trajectory, with the original labels unchanged. -/
def rawTrajectoryTimeShift {d N : ℕ} (gamma : RawTrajectory d N)
    (start : ℝ≥0) : RawTrajectory d N :=
  fun time => gamma (time + start)

@[simp]
theorem rawTrajectoryTimeShift_apply {d N : ℕ} (gamma : RawTrajectory d N)
    (start time : ℝ≥0) :
    rawTrajectoryTimeShift gamma start time = gamma (time + start) := rfl

@[simp]
theorem rawTrajectoryTimeShift_zero {d N : ℕ} (gamma : RawTrajectory d N)
    (start : ℝ≥0) : rawTrajectoryTimeShift gamma start 0 = gamma start := by
  simp only [rawTrajectoryTimeShift, zero_add]

/-- The actual equation (1.3), including its one-sided meaning at zero,
translates by a nonnegative amount. -/
theorem OriginalFreeFlightAt.timeShift {d N : ℕ} {gamma : RawTrajectory d N}
    {i : Fin N} (start time : ℝ≥0)
    (free : OriginalFreeFlightAt gamma i (time + start)) :
    OriginalFreeFlightAt (rawTrajectoryTimeShift gamma start) i time := by
  have original : HasDerivWithinAt (originalParticleRealTimePath gamma i)
      (Boltzmann.velocity (gamma (time + start) i), 0)
      (Ici 0) ((time : ℝ) + (start : ℝ)) := by
    simpa only [OriginalFreeFlightAt, NNReal.coe_add] using free
  have translation : HasDerivWithinAt (fun x : ℝ => x + (start : ℝ))
      1 (Ici 0) (time : ℝ) :=
    ((hasDerivAt_id (time : ℝ)).add_const (start : ℝ)).hasDerivWithinAt
  have maps : MapsTo (fun x : ℝ => x + (start : ℝ)) (Ici 0) (Ici 0) := by
    intro x hx
    exact add_nonneg hx start.2
  have composed := original.scomp (time : ℝ) translation maps
  have translated : HasDerivWithinAt
      (fun x : ℝ => originalParticleRealTimePath gamma i (x + (start : ℝ)))
      (Boltzmann.velocity (gamma (time + start) i), 0) (Ici 0) (time : ℝ) := by
    simpa only [Function.comp_def, one_smul] using composed
  change HasDerivWithinAt
    (originalParticleRealTimePath (rawTrajectoryTimeShift gamma start) i)
    (Boltzmann.velocity (gamma (time + start) i), 0) (Ici 0) (time : ℝ)
  apply translated.congr_of_mem _ time.2
  intro x hx
  change gamma (x.toNNReal + start) i = gamma (x + (start : ℝ)).toNNReal i
  have timeEq : (x + (start : ℝ)).toNNReal = x.toNNReal + start := by
    have startEq : Real.toNNReal (start : ℝ) = start := Real.toNNReal_coe
    exact (Real.toNNReal_add (show 0 ≤ x from hx) start.2).trans
      (congrArg (fun u : ℝ≥0 => x.toNNReal + u) startEq)
  exact congrArg (fun u : ℝ≥0 => gamma u i) timeEq.symm

/-- The same velocity is retained and the affine position intercept is
translated, on the literal preimage of the original time set. -/
theorem ParticleFreeFlightOn.timeShift {d N : ℕ} {gamma : RawTrajectory d N}
    {i : Fin N} {times : Set ℝ≥0} (free : ParticleFreeFlightOn gamma i times)
    (start : ℝ≥0) :
    ParticleFreeFlightOn (rawTrajectoryTimeShift gamma start) i
      ((fun time : ℝ≥0 => time + start) ⁻¹' times) := by
  obtain ⟨initialPosition, v, positionLaw, velocityLaw⟩ := free
  refine ⟨initialPosition + (start : ℝ) • v, v, ?_, ?_⟩
  · intro time belongs
    change trajectoryPosition gamma i (time + start) = _
    rw [positionLaw belongs]
    change initialPosition + ((time + start : ℝ≥0) : ℝ) • v =
      initialPosition + (start : ℝ) • v + (time : ℝ) • v
    rw [NNReal.coe_add, add_smul]
    abel
  · intro time belongs
    exact velocityLaw belongs

/-- Discrete affine pieces pull back under the injective time translation;
no finiteness of collisions on bounded intervals is assumed. -/
theorem PiecewiseAffineParticle.timeShift {d N : ℕ}
    {gamma : RawTrajectory d N} {i : Fin N}
    (pieces : PiecewiseAffineParticle gamma i) (start : ℝ≥0) :
    PiecewiseAffineParticle (rawTrajectoryTimeShift gamma start) i := by
  obtain ⟨breakTimes, discrete, free⟩ := pieces
  refine ⟨(fun time : ℝ≥0 => time + start) ⁻¹' breakTimes,
    discrete.preimage (f := fun time : ℝ≥0 => time + start)
      (continuous_id.add continuous_const).continuousOn
      (fun _ _ equality => add_right_cancel equality), ?_⟩
  intro lower upper ordered avoids
  have originalAvoids : Disjoint (Ioo (lower + start) (upper + start))
      breakTimes := by
    apply Set.disjoint_left.mpr
    intro time bounds isBreak
    have startLe : start ≤ time :=
      (le_add_of_nonneg_left (show 0 ≤ lower from zero_le)).trans bounds.1.le
    have cancel : time - start + start = time := tsub_add_cancel_of_le startLe
    have lowerBound : lower < time - start := by
      apply (add_lt_add_iff_right start).mp
      simpa only [cancel] using bounds.1
    have upperBound : time - start < upper := by
      apply (add_lt_add_iff_right start).mp
      simpa only [cancel] using bounds.2
    exact Set.disjoint_left.mp avoids ⟨lowerBound, upperBound⟩
      (show time - start + start ∈ breakTimes by rwa [cancel])
  have originalFree := free (lower + start) (upper + start)
    ((add_lt_add_iff_right start).mpr ordered) originalAvoids
  have shiftedFree := originalFree.timeShift start
  obtain ⟨initialPosition, v, positionLaw, velocityLaw⟩ := shiftedFree
  refine ⟨initialPosition, v, ?_, ?_⟩
  · intro time bounds
    exact positionLaw ⟨(add_lt_add_iff_right start).mpr bounds.1,
      (add_lt_add_iff_right start).mpr bounds.2⟩
  · intro time bounds
    exact velocityLaw ⟨(add_lt_add_iff_right start).mpr bounds.1,
      (add_lt_add_iff_right start).mpr bounds.2⟩

private theorem continuousAt_add_iff_of_pos {Y : Type*} [TopologicalSpace Y]
    (f : ℝ≥0 → Y) (start time : ℝ≥0) (positive : 0 < time) :
    ContinuousAt (fun u => f (u + start)) time ↔
      ContinuousAt f (time + start) := by
  constructor
  · intro shifted
    have shiftedAt : ContinuousAt (fun u => f (u + start))
        (time + start - start) := by
      simpa only [add_tsub_cancel_right] using shifted
    have subtract : ContinuousAt (fun u : ℝ≥0 => u - start) (time + start) :=
      (continuous_id.sub continuous_const).continuousAt
    have composed := shiftedAt.comp (f := fun u : ℝ≥0 => u - start) subtract
    apply composed.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds (lt_add_of_pos_left start positive)] with u hu
    change f u = f (u - start + start)
    rw [tsub_add_cancel_of_le (show start ≤ u from le_of_lt hu)]
  · intro original
    exact original.comp (f := fun u : ℝ≥0 => u + start)
      (continuous_id.add continuous_const).continuousAt

/-- A positive-time velocity jump is neither lost nor created by the literal
translation.  No such reflection is asserted across the new endpoint zero. -/
theorem velocityDiscontinuousAt_timeShift_iff_of_pos {d N : ℕ}
    (gamma : RawTrajectory d N) (i : Fin N) (start time : ℝ≥0)
    (positive : 0 < time) :
    VelocityDiscontinuousAt (rawTrajectoryTimeShift gamma start) i time ↔
      VelocityDiscontinuousAt gamma i (time + start) := by
  exact not_congr (continuousAt_add_iff_of_pos (trajectoryVelocity gamma i)
    start time positive)

/-- The same ordered collision, including its actual outgoing right limit,
translates at every positive relative time. -/
theorem CollisionAtPair.timeShift_of_pos {d N : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {i j : Fin N} {omega : Boltzmann.Velocity d}
    (start time : ℝ≥0) (positive : 0 < time)
    (collision : CollisionAtPair epsilon gamma (time + start) i j omega) :
    CollisionAtPair epsilon (rawTrajectoryTimeShift gamma start) time i j omega := by
  refine ⟨collision.precollisional, ?_, ?_⟩
  · refine ⟨collision.discontinuities.distinct, ?_, ?_, ?_⟩
    · exact (velocityDiscontinuousAt_timeShift_iff_of_pos gamma i start time
        positive).mpr collision.discontinuities.first
    · exact (velocityDiscontinuousAt_timeShift_iff_of_pos gamma j start time
        positive).mpr collision.discontinuities.second
    · intro k
      exact (velocityDiscontinuousAt_timeShift_iff_of_pos gamma k start time
        positive).trans (collision.discontinuities.only k)
  · have shiftedTime : Tendsto (fun u : ℝ≥0 => u + start)
        (nhdsWithin time (Ioi time))
        (nhdsWithin (time + start) (Ioi (time + start))) :=
      (continuous_id.add continuous_const).continuousWithinAt.tendsto_nhdsWithin
        (fun _ hu => (add_lt_add_iff_right start).mpr hu)
    have originalOutgoing : Tendsto (fun u => (gamma u i, gamma u j))
        (nhdsWithin (time + start) (Ioi (time + start)))
        (nhds (phaseCollisionMap (gamma (time + start) i)
          (gamma (time + start) j) omega)) := collision.outgoing
    exact originalOutgoing.comp shiftedTime

/-- Admissibility survives a restart at a noncollision time.  The premise is
needed only to keep a genuine collision from being moved to the new boundary,
where two-sided discontinuity reflection is not available. -/
theorem AdmissibleTrajectory.timeShift_of_not_collisionAt {d N : ℕ}
    {epsilon : ℝ} {gamma : RawTrajectory d N}
    (admissible : AdmissibleTrajectory epsilon gamma) (start : ℝ≥0)
    (noCollision : ¬ CollisionAt epsilon gamma start) :
    AdmissibleTrajectory epsilon (rawTrajectoryTimeShift gamma start) := by
  have discontinuitySource (time : ℝ≥0) (i : Fin N)
      (jump : VelocityDiscontinuousAt (rawTrajectoryTimeShift gamma start) i time) :
      VelocityDiscontinuousAt gamma i (time + start) := by
    intro continuous
    change ContinuousAt (trajectoryVelocity gamma i) (time + start) at continuous
    change ¬ ContinuousAt (fun u => trajectoryVelocity gamma i (u + start)) time at jump
    exact jump (continuous.comp (f := fun u : ℝ≥0 => u + start)
      (continuous_id.add continuous_const).continuousAt)
  refine
    { piecewiseAffine := fun i => (admissible.piecewiseAffine i).timeShift start
      positionContinuous := ?_
      velocityLeftContinuous := ?_
      discontinuityTimesDiscrete := ?_
      collisionLaw := ?_ }
  · intro i
    exact (admissible.positionContinuous i).comp (continuous_id.add continuous_const)
  · intro i time
    have originalLeft : ContinuousWithinAt (trajectoryVelocity gamma i)
        (Iic (time + start)) (time + start) :=
      admissible.velocityLeftContinuous i (time + start)
    exact originalLeft.comp (f := fun u : ℝ≥0 => u + start)
      (continuous_id.add continuous_const).continuousWithinAt
      (fun _ hu => (add_le_add_iff_right start).mpr hu)
  · have discrete := admissible.discontinuityTimesDiscrete.preimage
      (f := fun time : ℝ≥0 => time + start)
      (continuous_id.add continuous_const).continuousOn
      (fun _ _ equality => add_right_cancel equality)
    apply discrete.mono
    rintro time ⟨i, jump⟩
    exact ⟨i, discontinuitySource time i jump⟩
  · rintro time ⟨i, jump⟩
    obtain ⟨first, second, omega, collision⟩ :=
      admissible.collisionLaw ⟨i, discontinuitySource time i jump⟩
    have positive : 0 < time := by
      apply pos_iff_ne_zero.mpr
      intro zero
      apply noCollision
      exact ⟨first, second, omega, by simpa only [zero, zero_add] using collision⟩
    exact ⟨first, second, omega, collision.timeShift_of_pos start time positive⟩

end

end Boltzmann.HardSphere
