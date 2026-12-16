module

public import Boltzmann.HardSphere.TruncatedDynamics
public import Boltzmann.HardSphere.AlexanderFiniteTrajectory
public import Boltzmann.HardSphere.BFKBoundaryStrictnessCounterexample

/-!
# Positive first-layer indices and independent strict-history geometry

The author-corrected band assigns one layer, not zero, to positive times
through tau. The old first-band semantic-oracle impossibility corollaries
are retired. The genuine interior-germ, collision-exclusion and physical
two-particle constructions remain, with their original proofs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Filter Set
open scoped NNReal Topology

/-- A positive query through tau has exactly one physical prefix layer. -/
theorem prescribedLayerIndex_eq_one_of_firstBand
    {tau terminal : ℝ≥0} (index : PrescribedPrefixLayerIndex tau terminal)
    (positive : 0 < terminal) (bounded : terminal ≤ tau) : index.1 = 1 :=
  index.2.index_eq_one positive bounded

/-- Equal closed prefixes have equal full germs at strictly interior times. -/
theorem TrajectoryPrefixEquivalent.eventuallyEq_of_lt
    {d N : ℕ} {terminal a : ℝ≥0} {gamma delta : RawTrajectory d N}
    (same : TrajectoryPrefixEquivalent terminal gamma delta) (inside : a < terminal) :
    gamma =ᶠ[𝓝 a] delta := by
  filter_upwards [Iio_mem_nhds inside] with s hs
  exact trajectoryPrefixEquivalent_iff.mp same s hs.le

/-- Interior velocity continuity is determined by the actual closed history. -/
theorem TrajectoryPrefixEquivalent.velocityContinuousAt_iff_of_lt
    {d N : ℕ} {terminal a : ℝ≥0} {gamma delta : RawTrajectory d N}
    (same : TrajectoryPrefixEquivalent terminal gamma delta) (inside : a < terminal)
    (i : Fin N) : VelocityContinuousAt gamma i a ↔ VelocityContinuousAt delta i a := by
  have germs : trajectoryVelocity gamma i =ᶠ[𝓝 a] trajectoryVelocity delta i := by
    filter_upwards [same.eventuallyEq_of_lt inside] with s hs
    exact congrArg (fun Z : Boltzmann.Configuration d N => Boltzmann.velocity (Z i)) hs
  exact ⟨fun h => h.congr_of_eventuallyEq germs.symm,
    fun h => h.congr_of_eventuallyEq germs⟩

/-- An actual interior collision rules out EVERY globally admissible
extension offered as a zero-layer semantic witness for the same history. -/
theorem not_zeroLayer_historyReductionWitness_of_interior_collision
    {d N : ℕ} {epsilon : ℝ} {tau terminal a : ℝ≥0}
    {gamma : RawTrajectory d N} (admissible : AdmissibleTrajectory epsilon gamma)
    (inside : a < terminal) (collision : CollisionAt epsilon gamma a) :
    ¬ Nonempty (Definition43HistoryReductionWitness (tau := tau)
      (admissibleHistoryOfTrajectory gamma admissible terminal) .zeroLayer) := by
  rintro ⟨witness⟩
  cases witness with
  | zeroLayer delta deltaAdmissible history_eq reduction =>
      have same : TrajectoryPrefixEquivalent terminal gamma delta := history_eq.symm
      obtain ⟨i, j, omega, event⟩ := collision
      have discontinuous : VelocityDiscontinuousAt delta i a := by
        intro continuous
        exact event.discontinuities.first
          ((same.velocityContinuousAt_iff_of_lt inside i).mpr continuous)
      exact reduction.not_collisionOccurrence
        ⟨a, ⟨zero_le, inside.le⟩, deltaAdmissible.collisionLaw ⟨i, discontinuous⟩⟩

/-- The normalized radial one-reflection path is literal unit-diameter
physical data, with its positive flight lengths used as physical durations. -/
def BFK.FiniteTrajectory.unitDiameterPhysical {d N : ℕ} (path : BFK.FiniteTrajectory N d) :
    BFK.PhysicalFiniteTrajectory N d 1 where
  collisionCount := path.collisionCount
  position := path.position
  velocity := path.velocity
  flightDuration := path.flightLength
  first := path.first
  second := path.second
  normal := path.normal
  flightDuration_pos := path.flightLength_pos
  flight := path.flight
  distinct := path.distinct
  normal_unit := path.normal_unit
  contact k hk := by simpa only [one_smul] using path.contact k hk
  incoming := path.incoming
  collision := path.collision
  collision_changes := path.collision_changes

/-- A minimal physical witness: in every source dimension, two particles
have one actual incoming-value collision at time one in an admissible
global trajectory. No multiple pair or zero-deflection tag is used. -/
theorem exists_twoParticle_admissible_collision_at_one
    {d : ℕ} (hd : 2 ≤ d) :
    ∃ gamma : RawTrajectory d 2, AdmissibleTrajectory 1 gamma ∧ CollisionAt 1 gamma 1 := by
  let omega : Boltzmann.Velocity d := PiLp.single 2 (⟨0, by omega⟩ : Fin d) (1 : ℝ)
  have unit : ‖omega‖ = 1 := by simp [omega]
  let position : BFK.Configuration 2 d := PiLp.single 2 (0 : Fin 2) omega
  have contact : position 0 - position 1 = omega := by simp [position]
  let path := (BFK.radialSingleReflectionTrajectory position 0 1 (by decide)
    omega unit contact).unitDiameterPhysical
  let k : Fin path.collisionCount := ⟨0, by change 0 < 1; decide⟩
  have eventTime : path.eventTime k = 1 := by
    apply Subtype.ext
    change path.knotTime 1 = (1 : ℝ)
    simp [BFK.PhysicalFiniteTrajectory.knotTime, path,
      BFK.FiniteTrajectory.unitDiameterPhysical, BFK.radialSingleReflectionTrajectory]
  refine ⟨path.rawTrajectory, path.rawTrajectory_admissible, ?_⟩
  have event := path.rawTrajectory_collisionAtPair k
  rw [eventTime] at event
  exact ⟨path.first k, path.second k, path.normal k, event⟩


end Boltzmann.HardSphere
