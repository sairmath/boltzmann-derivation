import Boltzmann.HardSphere.TruncatedDynamics
import Boltzmann.HardSphere.AlexanderFiniteTrajectory
import Boltzmann.HardSphere.BFKBoundaryStrictnessCounterexample

/-!
# The first-band obstruction in the existing history-reduction interface

The current prefix oracle forces its zero-layer view whenever the terminal
time is strictly before tau. Its semantic witness then requires no collision
on the whole closed prefix. Actual admissible trajectories can collide in
that band. The contradiction below uses an interior event, so it is NOT the
separate ambiguity of an outgoing germ at the terminal endpoint.

No governing rule or source convention is silently repaired here. The
existing interface and the locked paper remain unchanged.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Filter Set
open scoped NNReal Topology

/-- A closed Footnote-6 band index must be zero strictly before tau. -/
theorem prescribedLayerIndex_eq_zero_of_lt_tau
    {tau terminal : ℝ≥0} (index : PrescribedPrefixLayerIndex tau terminal)
    (before : terminal < tau) : index.1 = 0 := by
  by_contra nonzero
  have positive : 1 ≤ index.1 := Nat.one_le_iff_ne_zero.mpr nonzero
  have castPositive : (1 : ℝ≥0) ≤ (index.1 : ℝ≥0) := by exact_mod_cast positive
  have lower : tau ≤ (index.1 : ℝ≥0) * tau := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right castPositive (zero_le : (0 : ℝ≥0) ≤ tau)
  exact (not_le_of_gt before) (lower.trans index.2.1)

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

/-- An actual first-band interior collision contradicts semantic soundness
of the existing oracle. This is a dependency obstruction, not a new premise
accepted for the truncated dynamics theorem. -/
theorem not_semanticallySound_prefixOracle_of_firstBand_collision
    {d N : ℕ} {epsilon : ℝ} {tau terminal a : ℝ≥0}
    {gamma : RawTrajectory d N} (admissible : AdmissibleTrajectory epsilon gamma)
    (inside : a < terminal) (before : terminal < tau)
    (collision : CollisionAt epsilon gamma a)
    (oracle : SemanticallyUnresolvedUniqueCMoleculePrefixReductionOracle d N epsilon tau) :
    ¬ Definition43ReductionRelationSemanticallySound oracle := by
  intro sound
  let history := admissibleHistoryOfTrajectory gamma admissible terminal
  have selected : oracle.selected terminal history = .zeroLayer :=
    (oracle.selected_zeroLayer_iff terminal history).mpr
      (prescribedLayerIndex_eq_zero_of_lt_tau (oracle.layerIndex terminal history) before)
  have witness := sound terminal history (oracle.selected terminal history)
    (oracle.selected_reduces terminal history)
  rw [selected] at witness
  exact not_zeroLayer_historyReductionWitness_of_interior_collision admissible inside collision witness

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

/-- No semantically sound oracle of the CURRENT type exists even for two
unit-diameter particles and tau = 3. The event at 1 is strictly inside the
prefix ending at 2, not an endpoint-convention counterexample. -/
theorem not_semanticallySound_twoParticle_prefixOracle
    {d : ℕ} (hd : 2 ≤ d)
    (oracle : SemanticallyUnresolvedUniqueCMoleculePrefixReductionOracle d 2 1 3) :
    ¬ Definition43ReductionRelationSemanticallySound oracle := by
  obtain ⟨gamma, admissible, collision⟩ := exists_twoParticle_admissible_collision_at_one hd
  exact not_semanticallySound_prefixOracle_of_firstBand_collision
    (terminal := 2) admissible (by norm_num) (by norm_num) collision oracle

/-- Consequently the existing semantically certified truncation context
is uninhabited at these ordinary physical parameters, for EVERY pair of
cluster thresholds. Supplying that context cannot close the source theorem. -/
theorem not_nonempty_semanticallyCertified_twoParticle_truncationContext
    {d : ℕ} (hd : 2 ≤ d) (Lambda Gamma : ℕ) :
    ¬ Nonempty (SemanticallyCertifiedDefinition43TruncationContext d 2 1 3 Lambda Gamma) := by
  rintro ⟨context⟩
  exact not_semanticallySound_twoParticle_prefixOracle hd context.reductionOracle
    context.reduction_semantically_sound

end Boltzmann.HardSphere
