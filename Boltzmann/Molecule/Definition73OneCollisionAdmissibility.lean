module

public import Boltzmann.Molecule.Definition73OneCollisionTrajectory

/-!
# Global admissibility of the actual one-collision trajectory

Locked source: arXiv:2408.07818v3, Definition 3.7, equations (1.2)--(1.3),
and Proposition 7.5, equation (7.15), printed pages 27 and 66--67.
The literal incoming/serial-output splice has a singleton break set and
left-continuous velocities. Under the actual positive-diameter, strict
incoming and radius-contact conditions, its velocity discontinuity set is
exactly the singleton event time. The already constructed physical collision
therefore supplies every collision law in `AdmissibleTrajectory`.

No admissibility, phase alignment, right limit, jump, finite-collision bound,
or absence of other geometric contacts is assumed. The time may be zero;
left continuity then uses the actual nonnegative-time left neighborhood.
This constructs a two-particle trajectory, not a prescribed governing flow,
a maximal-piece/topological reduction, a physical indicator or an
exceptional-set theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical Set Boltzmann.HardSphere
open scoped NNReal

noncomputable section

private theorem particleFreeFlightOn_of_eq_freeTransport
    {d N : ℕ} (gamma : RawTrajectory d N) (particle : Fin N)
    (times : Set ℝ≥0) (phase : PhasePoint d)
    (hphase : ∀ s ∈ times, gamma s particle = Kinetic.freeTransport (s : ℝ) phase) :
    ParticleFreeFlightOn gamma particle times := by
  refine ⟨phase.1, phase.2, ?_, ?_⟩
  · intro s hs
    change (gamma s particle).1 = phase.1 + (s : ℝ) • phase.2
    rw [hphase s hs]
    rfl
  · intro s hs
    change (gamma s particle).2 = phase.2
    rw [hphase s hs]
    rfl

/-- The actual splice is piecewise free flight with the singleton event
as its break set. No contact or strict-sign assumption is needed here. -/
theorem piecewiseAffineParticle_definition73OneCollisionTrajectory
    {d : ℕ} (epsilon : ℝ) (incoming : PhasePoint d × PhasePoint d)
    (time : ℝ≥0) (particle : Fin 2) :
    PiecewiseAffineParticle
      (definition73OneCollisionTrajectory epsilon incoming time) particle := by
  refine ⟨{time}, (Set.finite_singleton time).isDiscrete, ?_⟩
  intro a b _hab hbreak
  have hnot : time ∉ Ioo a b := Set.disjoint_singleton_right.mp hbreak
  have hside : b ≤ time ∨ time ≤ a := by
    by_cases hb : b ≤ time
    · exact Or.inl hb
    · exact Or.inr (le_of_not_gt fun ha ↦ hnot ⟨ha, lt_of_not_ge hb⟩)
  rcases hside with hbefore | hafter
  · apply particleFreeFlightOn_of_eq_freeTransport
      (definition73OneCollisionTrajectory epsilon incoming time) particle (Ioo a b)
      (if particle = 0 then incoming.1 else incoming.2)
    intro s hs
    simp only [definition73OneCollisionTrajectory, ite_eq_left (hs.2.le.trans hbefore)]
  · let outgoing := definition73SerialOutput .C epsilon ((time : ℝ), incoming)
    apply particleFreeFlightOn_of_eq_freeTransport
      (definition73OneCollisionTrajectory epsilon incoming time) particle (Ioo a b)
      (if particle = 0 then outgoing.1 else outgoing.2)
    intro s hs
    simp only [definition73OneCollisionTrajectory,
      ite_eq_right (not_le_of_gt (hafter.trans_lt hs.1)), outgoing]

/-- The incoming value at the splice gives literal left continuity at the
event; everywhere else the already proved velocity continuity suffices. -/
theorem velocityLeftContinuousAt_definition73OneCollisionTrajectory
    {d : ℕ} (epsilon : ℝ) (incoming : PhasePoint d × PhasePoint d)
    (time : ℝ≥0) (particle : Fin 2) (query : ℝ≥0) :
    VelocityLeftContinuousAt
      (definition73OneCollisionTrajectory epsilon incoming time) particle query := by
  by_cases hquery : query = time
  · subst query
    change ContinuousWithinAt
      (trajectoryVelocity (definition73OneCollisionTrajectory epsilon incoming time) particle)
      (Iic time) time
    apply (continuousWithinAt_const : ContinuousWithinAt
      (fun _ : ℝ≥0 ↦ (if particle = 0 then incoming.1 else incoming.2).2)
      (Iic time) time).congr
    · intro s hs
      change s ≤ time at hs
      simp only [trajectoryVelocity, definition73OneCollisionTrajectory,
        ite_eq_left hs, Boltzmann.velocity, Kinetic.freeTransport]
    · simp only [trajectoryVelocity, definition73OneCollisionTrajectory,
        ite_eq_left le_rfl, Boltzmann.velocity, Kinetic.freeTransport]
  · exact (velocityContinuousAt_definition73OneCollisionTrajectory_of_ne
      epsilon incoming time particle hquery).continuousWithinAt

/-- Strict incoming contact creates exactly one velocity-discontinuity
time, including when the event is the initial time zero. -/
theorem velocityDiscontinuityTimes_definition73OneCollisionTrajectory
    {d : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (incoming : PhasePoint d × PhasePoint d) (time : ℝ≥0)
    (hstrict : (time : ℝ) ∈ definition73IncomingTimes
      (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2))
    (hradius : ‖incoming.1.1 - incoming.2.1 +
      (time : ℝ) • (incoming.1.2 - incoming.2.2)‖ = epsilon) :
    velocityDiscontinuityTimes (definition73OneCollisionTrajectory epsilon incoming time) =
      {time} := by
  ext query
  constructor
  · rintro ⟨particle, hdiscontinuous⟩
    by_contra hne
    exact hdiscontinuous (velocityContinuousAt_definition73OneCollisionTrajectory_of_ne
      epsilon incoming time particle (by simpa only [mem_singleton_iff] using hne))
  · intro hquery
    have htime : query = time := mem_singleton_iff.mp hquery
    subst query
    exact ⟨0, (collisionAtPair_definition73OneCollisionTrajectory
      hepsilon incoming time hstrict hradius).discontinuities.first⟩

/-- The literal two-particle trajectory is globally admissible under only
its actual strict incoming contact data. Every field is derived from the
constructed splice and physical collision, not supplied as a certificate. -/
theorem admissibleTrajectory_definition73OneCollisionTrajectory
    {d : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (incoming : PhasePoint d × PhasePoint d) (time : ℝ≥0)
    (hstrict : (time : ℝ) ∈ definition73IncomingTimes
      (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2))
    (hradius : ‖incoming.1.1 - incoming.2.1 +
      (time : ℝ) • (incoming.1.2 - incoming.2.2)‖ = epsilon) :
    AdmissibleTrajectory epsilon (definition73OneCollisionTrajectory epsilon incoming time) := by
  have htimes := velocityDiscontinuityTimes_definition73OneCollisionTrajectory
    hepsilon incoming time hstrict hradius
  refine
    { piecewiseAffine := piecewiseAffineParticle_definition73OneCollisionTrajectory
        epsilon incoming time
      positionContinuous := continuous_trajectoryPosition_definition73OneCollisionTrajectory
        epsilon incoming time
      velocityLeftContinuous := velocityLeftContinuousAt_definition73OneCollisionTrajectory
        epsilon incoming time
      discontinuityTimesDiscrete := ?_
      collisionLaw := ?_ }
  · rw [htimes]
    exact (Set.finite_singleton time).isDiscrete
  · intro query hquery
    rw [htimes, mem_singleton_iff] at hquery
    subst query
    exact ⟨0, 1, definition73ContactNormal epsilon ((time : ℝ), incoming),
      collisionAtPair_definition73OneCollisionTrajectory
        hepsilon incoming time hstrict hradius⟩

end

end Boltzmann.Molecule
