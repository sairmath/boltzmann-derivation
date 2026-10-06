module

public import Boltzmann.Molecule.Definition73PairCollisionTrajectory
public import Boltzmann.Molecule.Definition73OneCollisionAdmissibility
public import Boltzmann.HardSphere.FreeFlightVirtualPhase

/-!
# Full admissibility of the specified-pair collision trajectory

Locked source: arXiv:2408.07818v3, Definition 3.7 and equations (1.2)--(1.3),
printed pages 4 and 27, and the construction in Proposition 7.5, printed
pages 66--67. All five original admissibility fields are derived on the
actual N-particle trajectory, retaining its exact selected labels and all
bystanders. The two selected coordinate paths are the existing genuine
two-particle splice; bystanders have their own uninterrupted free flight.

Only positive diameter, distinct selected labels and the actual strict
incoming radius contact are needed for the collision. In particular no
nonoverlap, absence of incidental contacts, jump, right-limit, admissibility
or additional finiteness hypothesis is supplied. The actual full velocity
discontinuity set is exactly the singleton event, including an event at
time zero. No governing property, multi-event gluing, topological reduction
or physical-indicator equivalence is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical Set Boltzmann.HardSphere
open scoped NNReal

noncomputable section

variable {d N : ℕ}

/-- Each selected coordinate inherits its literal two-particle free-flight
pieces; every actual bystander has an empty breakpoint set. -/
theorem piecewiseAffineParticle_definition73PairCollisionTrajectory
    (epsilon : ℝ) (initial : Configuration d N) (first second : Fin N)
    (time : ℝ≥0) (particle : Fin N) :
    PiecewiseAffineParticle
      (definition73PairCollisionTrajectory epsilon initial first second time) particle := by
  by_cases hfirst : particle = first
  · subst particle
    unfold PiecewiseAffineParticle ParticleFreeFlightOn trajectoryPosition trajectoryVelocity
    simp_rw [definition73PairCollisionTrajectory_first]
    exact piecewiseAffineParticle_definition73OneCollisionTrajectory
      epsilon (initial first, initial second) time 0
  · by_cases hsecond : particle = second
    · subst particle
      unfold PiecewiseAffineParticle ParticleFreeFlightOn trajectoryPosition trajectoryVelocity
      simp_rw [definition73PairCollisionTrajectory_second epsilon initial first second (Ne.symm hfirst)]
      exact piecewiseAffineParticle_definition73OneCollisionTrajectory
        epsilon (initial first, initial second) time 1
    · refine ⟨∅, Set.finite_empty.isDiscrete, ?_⟩
      intro lower upper _ _
      apply particleFreeFlightOn_iff_exists_freeTransport.mpr
      exact ⟨initial particle, fun query _ ↦
        definition73PairCollisionTrajectory_of_ne
          epsilon initial first second time query particle hfirst hsecond⟩

/-- All actual velocities are left continuous, including the incoming event
value at time zero; bystander velocities are globally constant. -/
theorem velocityLeftContinuousAt_definition73PairCollisionTrajectory
    (epsilon : ℝ) (initial : Configuration d N) (first second : Fin N)
    (time : ℝ≥0) (particle : Fin N) (query : ℝ≥0) :
    VelocityLeftContinuousAt
      (definition73PairCollisionTrajectory epsilon initial first second time) particle query := by
  by_cases hfirst : particle = first
  · subst particle
    change ContinuousWithinAt (fun q : ℝ≥0 ↦
      (definition73PairCollisionTrajectory epsilon initial first second time q first).2)
      (Iic query) query
    simp_rw [definition73PairCollisionTrajectory_first]
    exact velocityLeftContinuousAt_definition73OneCollisionTrajectory
      epsilon (initial first, initial second) time 0 query
  · by_cases hsecond : particle = second
    · subst particle
      change ContinuousWithinAt (fun q : ℝ≥0 ↦
        (definition73PairCollisionTrajectory epsilon initial first second time q second).2)
        (Iic query) query
      simp_rw [definition73PairCollisionTrajectory_second epsilon initial first second (Ne.symm hfirst)]
      exact velocityLeftContinuousAt_definition73OneCollisionTrajectory
        epsilon (initial first, initial second) time 1 query
    · change ContinuousWithinAt (fun q : ℝ≥0 ↦
        (definition73PairCollisionTrajectory epsilon initial first second time q particle).2)
        (Iic query) query
      simp_rw [definition73PairCollisionTrajectory_of_ne
        epsilon initial first second time _ particle hfirst hsecond]
      exact continuousWithinAt_const

/-- Every actual velocity is continuous away from the one specified event,
without any geometric contact assumption. -/
theorem velocityContinuousAt_definition73PairCollisionTrajectory_of_ne
    (epsilon : ℝ) (initial : Configuration d N) (first second : Fin N)
    (time : ℝ≥0) (particle : Fin N) {query : ℝ≥0} (hquery : query ≠ time) :
    VelocityContinuousAt
      (definition73PairCollisionTrajectory epsilon initial first second time) particle query := by
  by_cases hfirst : particle = first
  · subst particle
    change ContinuousAt (fun q : ℝ≥0 ↦
      (definition73PairCollisionTrajectory epsilon initial first second time q first).2) query
    simp_rw [definition73PairCollisionTrajectory_first]
    exact velocityContinuousAt_definition73OneCollisionTrajectory_of_ne
      epsilon (initial first, initial second) time 0 hquery
  · by_cases hsecond : particle = second
    · subst particle
      change ContinuousAt (fun q : ℝ≥0 ↦
        (definition73PairCollisionTrajectory epsilon initial first second time q second).2) query
      simp_rw [definition73PairCollisionTrajectory_second epsilon initial first second (Ne.symm hfirst)]
      exact velocityContinuousAt_definition73OneCollisionTrajectory_of_ne
        epsilon (initial first, initial second) time 1 hquery
    · change ContinuousAt (fun q : ℝ≥0 ↦
        (definition73PairCollisionTrajectory epsilon initial first second time q particle).2) query
      simp_rw [definition73PairCollisionTrajectory_of_ne
        epsilon initial first second time _ particle hfirst hsecond]
      exact continuousAt_const

/-- The complete N-particle velocity-discontinuity set is exactly the
singleton collision time, not merely a selected-pair event count. -/
theorem velocityDiscontinuityTimes_definition73PairCollisionTrajectory
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (initial : Configuration d N)
    (first second : Fin N) (hdistinct : first ≠ second) (time : ℝ≥0)
    (hstrict : (time : ℝ) ∈ definition73IncomingTimes
      ((initial first).1 - (initial second).1) ((initial first).2 - (initial second).2))
    (hradius : ‖(initial first).1 - (initial second).1 +
      (time : ℝ) • ((initial first).2 - (initial second).2)‖ = epsilon) :
    velocityDiscontinuityTimes
      (definition73PairCollisionTrajectory epsilon initial first second time) = {time} := by
  ext query
  constructor
  · rintro ⟨particle, hdiscontinuous⟩
    by_contra hne
    exact hdiscontinuous (velocityContinuousAt_definition73PairCollisionTrajectory_of_ne
      epsilon initial first second time particle (by simpa only [mem_singleton_iff] using hne))
  · intro hquery
    have htime : query = time := mem_singleton_iff.mp hquery
    subst query
    exact ⟨first, (collisionAtPair_definition73PairCollisionTrajectory
      hepsilon initial first second hdistinct time hstrict hradius).discontinuities.first⟩

/-- All original admissibility fields hold for the actual selected-pair
splice under only its positive-diameter strict-contact data. No condition
on the other particles' geometric contacts is imposed. -/
theorem admissibleTrajectory_definition73PairCollisionTrajectory
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (initial : Configuration d N)
    (first second : Fin N) (hdistinct : first ≠ second) (time : ℝ≥0)
    (hstrict : (time : ℝ) ∈ definition73IncomingTimes
      ((initial first).1 - (initial second).1) ((initial first).2 - (initial second).2))
    (hradius : ‖(initial first).1 - (initial second).1 +
      (time : ℝ) • ((initial first).2 - (initial second).2)‖ = epsilon) :
    AdmissibleTrajectory epsilon
      (definition73PairCollisionTrajectory epsilon initial first second time) := by
  have htimes := velocityDiscontinuityTimes_definition73PairCollisionTrajectory
    hepsilon initial first second hdistinct time hstrict hradius
  refine
    { piecewiseAffine := piecewiseAffineParticle_definition73PairCollisionTrajectory
        epsilon initial first second time
      positionContinuous := continuous_trajectoryPosition_definition73PairCollisionTrajectory
        epsilon initial first second time
      velocityLeftContinuous := velocityLeftContinuousAt_definition73PairCollisionTrajectory
        epsilon initial first second time
      discontinuityTimesDiscrete := ?_
      collisionLaw := ?_ }
  · rw [htimes]
    exact (Set.finite_singleton time).isDiscrete
  · intro query hquery
    rw [htimes, mem_singleton_iff] at hquery
    subst query
    exact ⟨first, second,
      definition73ContactNormal epsilon ((time : ℝ), (initial first, initial second)),
      collisionAtPair_definition73PairCollisionTrajectory
        hepsilon initial first second hdistinct time hstrict hradius⟩

end

end Boltzmann.Molecule
