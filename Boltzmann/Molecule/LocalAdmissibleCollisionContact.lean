module

public import Boltzmann.Molecule.TrajectoryPieceOutgoingVirtualPhase

/-!
# Actual collision contact from local admissibility

Definitions 3.7--3.8 use a closed reduction window. A realized C-event
already supplies the genuine outgoing phase limit and a velocity jump.
Only incoming left continuity is needed to rule out a zero collision
coefficient; global admissibility is not necessary. This remains true at
zero and at the terminal reduction time, since the outgoing limit belongs
to the actual collision predicate on the complete trajectory time axis.

The actual incoming and outgoing pieces then satisfy the existing contact
bridge and exact C serial output using local admissibility only. No phase
alignment, strict-interior event time, or prescribed-dynamics realization
is assumed or concluded. Particle identity equalities between incoming and
outgoing strands remain explicit; actual reduction consumers discharge
them separately.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Filter Set
open scoped NNReal Topology

/-- The actual jump and outgoing limit need only incoming left continuity
to make the non-strict pre-collisional coefficient strictly negative. -/
theorem collisionCoefficient_lt_zero_of_collisionAtPair_of_leftContinuous
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    {time : ℝ≥0} {first second : Fin N} {omega : Velocity d}
    (hleft : VelocityLeftContinuousAt gamma first time)
    (collision : CollisionAtPair epsilon gamma time first second omega) :
    collisionCoefficient (velocity (gamma time first))
      (velocity (gamma time second)) omega < 0 := by
  apply lt_of_le_of_ne collision.precollisional.2.2
  intro hzero
  have hright : ContinuousWithinAt (trajectoryVelocity gamma first)
      (Ioi time) time := by
    have hout := collision.hasOutgoingVelocity_first
    change Tendsto (trajectoryVelocity gamma first) (𝓝[Ioi time] time)
      (𝓝 (trajectoryVelocity gamma first time))
    simpa [HasOutgoingVelocityAt, postVelocity, hzero, trajectoryVelocity]
      using hout
  apply collision.discontinuities.first
  exact continuousAt_iff_continuous_left_right.2
    ⟨hleft, continuousWithinAt_Ioi_iff_Ici.1 hright⟩

end Boltzmann.HardSphere

namespace Boltzmann.Molecule

open Boltzmann.HardSphere Filter Set
open scoped NNReal Topology

noncomputable section

/-- Local admissibility on the actual closed horizon supplies the exact
left continuity needed for every realized collision in that horizon. -/
theorem collisionCoefficient_lt_zero_of_collisionAtPair_of_admissibleOn
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    {horizon time : ℝ≥0} {first second : Fin N} {omega : Velocity d}
    (admissible : AdmissibleTrajectoryOn epsilon gamma (Icc 0 horizon))
    (htime : time ≤ horizon)
    (collision : CollisionAtPair epsilon gamma time first second omega) :
    collisionCoefficient (velocity (gamma time first))
      (velocity (gamma time second)) omega < 0 := by
  apply collisionCoefficient_lt_zero_of_collisionAtPair_of_leftContinuous
    (collision := collision)
  apply (admissible.velocityLeftContinuous first time ⟨zero_le, htime⟩).mono
  intro s hs
  exact ⟨⟨zero_le, le_trans hs htime⟩, hs⟩

namespace Definition715PhysicalAffineContactBridge

/-- Actual incoming pieces and local admissibility construct the C bridge
without global admissibility or any supplied phase-alignment equation. -/
theorem ofCollisionAtPair_of_incomingPieces_of_admissibleOn
    {d N : ℕ} {gamma : RawTrajectory d N} {horizon time : ℝ≥0}
    {epsilon : ℝ} {omega : Velocity d}
    (firstPiece secondPiece : TrajectoryLinearPiece gamma horizon)
    (diameter_positive : 0 < epsilon)
    (admissible : AdmissibleTrajectoryOn epsilon gamma (Icc 0 horizon))
    (htime : time ≤ horizon)
    (collision : CollisionAtPair epsilon gamma time
      firstPiece.particle secondPiece.particle omega)
    (hfirst : firstPiece.ApproachesTimeFromSide .bottom time)
    (hsecond : secondPiece.ApproachesTimeFromSide .bottom time) :
    Definition715PhysicalAffineContactBridge epsilon gamma time
      firstPiece.particle secondPiece.particle omega
      (firstPiece.virtualPhase, secondPiece.virtualPhase) :=
  ofCollisionAtPair_of_strict diameter_positive collision
    (collisionCoefficient_lt_zero_of_collisionAtPair_of_admissibleOn
      admissible htime collision)
    (firstPiece.eq_freeTransport_virtualPhase_of_bottomGerm_of_admissibleOn
      admissible htime hfirst)
    (secondPiece.eq_freeTransport_virtualPhase_of_bottomGerm_of_admissibleOn
      admissible htime hsecond)

/-- The four actual incoming/outgoing pieces at a realized C-event satisfy
the exact Definition-7.3 serial output equation. The incoming bridge and
both outgoing phase limits are derived from the actual path data; only
local closed-window admissibility is required. -/
theorem incomingOutgoingPieces_collisionSerialOutput_of_admissibleOn
    {d N : ℕ} {gamma : RawTrajectory d N} {horizon time : ℝ≥0}
    {epsilon : ℝ} {omega : Velocity d}
    (firstIncoming secondIncoming firstOutgoing secondOutgoing :
      TrajectoryLinearPiece gamma horizon)
    (hfirstParticle : firstOutgoing.particle = firstIncoming.particle)
    (hsecondParticle : secondOutgoing.particle = secondIncoming.particle)
    (diameter_positive : 0 < epsilon)
    (admissible : AdmissibleTrajectoryOn epsilon gamma (Icc 0 horizon))
    (htime : time ≤ horizon)
    (collision : CollisionAtPair epsilon gamma time
      firstIncoming.particle secondIncoming.particle omega)
    (hfirstBottom : firstIncoming.ApproachesTimeFromSide .bottom time)
    (hsecondBottom : secondIncoming.ApproachesTimeFromSide .bottom time)
    (hfirstTop : firstOutgoing.ApproachesTimeFromSide .top time)
    (hsecondTop : secondOutgoing.ApproachesTimeFromSide .top time) :
    (firstOutgoing.virtualPhase, secondOutgoing.virtualPhase) =
      definition73SerialOutput .C epsilon
        ((time : ℝ), (firstIncoming.virtualPhase, secondIncoming.virtualPhase)) := by
  let output := definition73SerialOutput .C epsilon
    ((time : ℝ), (firstIncoming.virtualPhase, secondIncoming.virtualPhase))
  have bridge := ofCollisionAtPair_of_incomingPieces_of_admissibleOn
    firstIncoming secondIncoming diameter_positive admissible htime
    collision hfirstBottom hsecondBottom
  have hright : Tendsto
      (fun s ↦ (gamma s firstIncoming.particle, gamma s secondIncoming.particle))
      (𝓝[Ioi time] time)
      (𝓝 (Kinetic.freeTransport (time : ℝ) output.1,
        Kinetic.freeTransport (time : ℝ) output.2)) :=
    bridge.collisionOutput_hasOutgoingPhasePairAt collision
  change (firstOutgoing.virtualPhase, secondOutgoing.virtualPhase) = output
  apply Prod.ext
  · apply (Kinetic.freeTransportEquiv (time : ℝ)).injective
    change Kinetic.freeTransport (time : ℝ) firstOutgoing.virtualPhase =
      Kinetic.freeTransport (time : ℝ) output.1
    apply firstOutgoing.freeTransport_virtualPhase_eq_of_topGerm _ hfirstTop
    simpa only [hfirstParticle] using hright.fst_nhds
  · apply (Kinetic.freeTransportEquiv (time : ℝ)).injective
    change Kinetic.freeTransport (time : ℝ) secondOutgoing.virtualPhase =
      Kinetic.freeTransport (time : ℝ) output.2
    apply secondOutgoing.freeTransport_virtualPhase_eq_of_topGerm _ hsecondTop
    simpa only [hsecondParticle] using hright.snd_nhds


end Definition715PhysicalAffineContactBridge

end

end Boltzmann.Molecule
