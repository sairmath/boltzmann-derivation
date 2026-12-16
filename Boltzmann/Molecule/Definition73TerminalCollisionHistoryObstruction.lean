module

public import Boltzmann.Molecule.Definition73OneCollisionAdmissibility
public import Boltzmann.HardSphere.ModifiedDynamics

/-!
# The global terminal collision is not a closed-history observable

Locked source: arXiv:2408.07818v3, Definitions 3.7 and 3.15--3.17,
including Footnote 6, printed pages 27 and 29--30. The current
`TrajectoryHistory` records exactly the incoming path values on the closed
prefix. In contrast, the current global `CollisionAt` also reads velocity
discontinuities and an outgoing right germ at the terminal time.

The actual one-collision splice and uninterrupted free transport from the
same input phases are both globally admissible. They agree on the entire
closed prefix, including its terminal value, but only the splice has the
terminal collision. Thus no predicate of the existing `AdmissibleHistory`
alone can recover this global terminal-event predicate for every admissible
extension. All witnesses are constructed from the actual strict contact
data; no history-locality assumption or hypothetical reduction is used.

This is an exact obstruction to directly identifying these two existing
interfaces. It is not a contradiction in the paper, a nonexistence theorem
for prescribed dynamics, or an obstruction to a corrected strict-prefix,
prospective-event or additional-germ formulation. The time may be zero.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

private theorem admissible_freeTransport {d N : ℕ} (epsilon : ℝ)
    (initial : Configuration d N) :
    AdmissibleTrajectory epsilon
      (fun s particle ↦ Kinetic.freeTransport (s : ℝ) (initial particle)) := by
  have hvelocity : ∀ particle : Fin N,
      Continuous (trajectoryVelocity
        (fun s particle ↦ Kinetic.freeTransport (s : ℝ) (initial particle)) particle) := by
    intro particle
    change Continuous (fun _ : ℝ≥0 ↦ (initial particle).2)
    exact continuous_const
  have hempty : velocityDiscontinuityTimes
      (fun s particle ↦ Kinetic.freeTransport (s : ℝ) (initial particle)) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro query ⟨particle, hdiscontinuous⟩
    exact hdiscontinuous (hvelocity particle).continuousAt
  refine
    { piecewiseAffine := ?_
      positionContinuous := ?_
      velocityLeftContinuous := fun particle _ ↦
        (hvelocity particle).continuousAt.continuousWithinAt
      discontinuityTimesDiscrete := ?_
      collisionLaw := ?_ }
  · intro particle
    refine ⟨∅, Set.finite_empty.isDiscrete, ?_⟩
    intro firstTime secondTime _ _
    exact ⟨(initial particle).1, (initial particle).2,
      fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  · intro particle
    change Continuous (fun s : ℝ≥0 ↦
      (initial particle).1 + (s : ℝ) • (initial particle).2)
    fun_prop
  · rw [hempty]
    exact Set.finite_empty.isDiscrete
  · intro query hquery
    rw [hempty] at hquery
    exact False.elim hquery

/-- Two actual admissible extensions of one closed prefix disagree on the
terminal collision. The comparison extension is literal uninterrupted free
transport of the same ordered input phases, not an existential placeholder. -/
theorem definition73OneCollisionTrajectory_closedPrefixCollisionObstruction
    {d : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (incoming : PhasePoint d × PhasePoint d) (time : ℝ≥0)
    (hstrict : (time : ℝ) ∈ definition73IncomingTimes
      (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2))
    (hradius : ‖incoming.1.1 - incoming.2.1 +
      (time : ℝ) • (incoming.1.2 - incoming.2.2)‖ = epsilon) :
    let gamma := definition73OneCollisionTrajectory epsilon incoming time
    let delta : RawTrajectory d 2 := fun s particle ↦
      Kinetic.freeTransport (s : ℝ) (if particle = 0 then incoming.1 else incoming.2)
    AdmissibleTrajectory epsilon gamma ∧ AdmissibleTrajectory epsilon delta ∧
      TrajectoryPrefixEquivalent time gamma delta ∧
        CollisionAt epsilon gamma time ∧ ¬ CollisionAt epsilon delta time := by
  refine ⟨admissibleTrajectory_definition73OneCollisionTrajectory
    hepsilon incoming time hstrict hradius,
    admissible_freeTransport epsilon
      (fun particle : Fin 2 ↦ if particle = 0 then incoming.1 else incoming.2), ?_, ?_, ?_⟩
  · apply trajectoryPrefixEquivalent_iff.mpr
    intro query hquery
    funext particle
    simp only [definition73OneCollisionTrajectory, ite_eq_left hquery]
  · exact ⟨0, 1, definition73ContactNormal epsilon ((time : ℝ), incoming),
      collisionAtPair_definition73OneCollisionTrajectory
        hepsilon incoming time hstrict hradius⟩
  · rintro ⟨first, second, normal, hcollision⟩
    apply hcollision.discontinuities.first
    change ContinuousAt
      (fun _ : ℝ≥0 ↦ (if first = 0 then incoming.1 else incoming.2).2) time
    exact continuousAt_const

/-- The present closed admissible-history argument cannot determine the
present global terminal-collision predicate for all admissible extensions.
This does not constrain an alternative strict-prefix or prospective gate. -/
theorem not_definition73TerminalCollisionAdmissibleHistoryDetector
    {d : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (incoming : PhasePoint d × PhasePoint d) (time : ℝ≥0)
    (hstrict : (time : ℝ) ∈ definition73IncomingTimes
      (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2))
    (hradius : ‖incoming.1.1 - incoming.2.1 +
      (time : ℝ) • (incoming.1.2 - incoming.2.2)‖ = epsilon) :
    ¬ ∃ detector : AdmissibleHistory d 2 epsilon time → Prop,
      ∀ (gamma : RawTrajectory d 2) (hgamma : AdmissibleTrajectory epsilon gamma),
        detector (admissibleHistoryOfTrajectory gamma hgamma time) ↔
          CollisionAt epsilon gamma time := by
  rintro ⟨detector, hdetector⟩
  rcases definition73OneCollisionTrajectory_closedPrefixCollisionObstruction
    hepsilon incoming time hstrict hradius with
      ⟨hgamma, hdelta, hprefix, hcollision, hnot⟩
  have hhistory := admissibleHistoryOfTrajectory_eq_of_prefixEquivalent
    hgamma hdelta hprefix
  have hyes := (hdetector _ hgamma).mpr hcollision
  rw [hhistory] at hyes
  exact hnot ((hdetector _ hdelta).mp hyes)

end

end Boltzmann.Molecule
