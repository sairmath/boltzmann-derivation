module

public import Boltzmann.Molecule.TrajectoryPieceVirtualPhaseContact

/-!
# Actual outgoing trajectory pieces and the C-atom serial output

The incoming path value at a collision is not the outgoing phase: the
paper keeps velocities left continuous and specifies the outgoing phase by
a right limit. This file identifies the exact virtual phase of an actual
upper-germ trajectory piece with that genuine right limit.

The complete global time carrier of the piece is retained. Its top-germ
condition makes the restricted right-neighborhood filter nontrivial, also
at time zero and for an outgoing germ at the terminal reduction time.
The velocity-only version explicitly needs actual position continuity at
the event; local continuity on a closed window alone is not substituted
for right continuity beyond its terminal endpoint.

For an actual C-event the existing `CollisionAtPair.outgoing` already
provides the full outgoing phase-pair limit. Together with the incoming
piece bridge, this proves that the two actual outgoing virtual phases are
exactly the original C-atom `definition73SerialOutput`. Only the literal
physical particle identities align the four pieces; no phase-alignment
equations or extra outgoing-limit hypotheses occur in that conclusion.

This is a pointwise physical-to-kernel representation theorem, not a
physical-indicator recursion, reverse realization, measurable selection of
trajectory pieces, global Delta identity, or Proposition 7.5 conclusion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere Filter Set
open scoped NNReal Topology

noncomputable section

namespace TrajectoryLinearPiece

variable {d N : ℕ} {gamma : RawTrajectory d N} {horizon : ℝ≥0}

/-- A genuine right phase limit is the event-time value of the exact free
transport represented by an actual top-germ piece. No incoming path value
is substituted for that right limit. -/
theorem freeTransport_virtualPhase_eq_of_topGerm
    (piece : TrajectoryLinearPiece gamma horizon) {time : ℝ≥0}
    {outgoing : PhasePoint d}
    (hlimit : Tendsto (fun s ↦ gamma s piece.particle)
      (𝓝[Ioi time] time) (𝓝 outgoing))
    (htop : piece.ApproachesTimeFromSide .top time) :
    Kinetic.freeTransport (time : ℝ) piece.virtualPhase = outgoing := by
  change time ∈ closure (piece.times ∩ Ioi time) at htop
  let outgoingTimes : Set ℝ≥0 := piece.times ∩ Ioi time
  haveI : NeBot (𝓝[outgoingTimes] time) :=
    mem_closure_iff_nhdsWithin_neBot.mp htop
  have hsubset : outgoingTimes ⊆ Ioi time := Set.inter_subset_right
  have haffine : Continuous
      (fun s : ℝ≥0 ↦ Kinetic.freeTransport (s : ℝ) piece.virtualPhase) := by
    unfold Kinetic.freeTransport
    fun_prop
  have heq : Set.EqOn (fun s ↦ gamma s piece.particle)
      (fun s ↦ Kinetic.freeTransport (s : ℝ) piece.virtualPhase)
      outgoingTimes := by
    intro s hs
    exact piece.eq_freeTransport_virtualPhase hs.1
  exact (tendsto_nhds_unique_of_eventuallyEq
    (hlimit.mono_left (nhdsWithin_mono _ hsubset))
    haffine.continuousAt.continuousWithinAt.tendsto
    (heq.eventuallyEq_of_mem self_mem_nhdsWithin)).symm

/-- Actual position continuity and a genuine outgoing velocity limit give
the same phase identification. Position continuity is at the event on the
original nonnegative-time axis, not merely relative to a closed window. -/
theorem freeTransport_virtualPhase_eq_of_topGerm_of_outgoingVelocity
    (piece : TrajectoryLinearPiece gamma horizon) {time : ℝ≥0}
    {outgoingVelocity : Velocity d}
    (hposition : PositionContinuousAt gamma piece.particle time)
    (hvelocity : HasOutgoingVelocityAt gamma piece.particle time outgoingVelocity)
    (htop : piece.ApproachesTimeFromSide .top time) :
    Kinetic.freeTransport (time : ℝ) piece.virtualPhase =
      (trajectoryPosition gamma piece.particle time, outgoingVelocity) := by
  have hpositionLimit : Tendsto (trajectoryPosition gamma piece.particle)
      (𝓝[Ioi time] time) (𝓝 (trajectoryPosition gamma piece.particle time)) :=
    hposition.continuousWithinAt.tendsto
  have hvelocityLimit : Tendsto (trajectoryVelocity gamma piece.particle)
      (𝓝[Ioi time] time) (𝓝 outgoingVelocity) := hvelocity
  apply piece.freeTransport_virtualPhase_eq_of_topGerm _ htop
  simpa only [trajectoryPosition, trajectoryVelocity, Boltzmann.position,
    Boltzmann.velocity, Prod.mk.eta] using
      hpositionLimit.prodMk_nhds hvelocityLimit

end TrajectoryLinearPiece

namespace Definition715PhysicalAffineContactBridge

/-- The four actual incoming/outgoing pieces at a realized C-event satisfy
the exact Definition-7.3 serial output equation. The incoming bridge and
both outgoing phase limits are derived from the actual path data. -/
theorem incomingOutgoingPieces_collisionSerialOutput
    {d N : ℕ} {gamma : RawTrajectory d N} {horizon time : ℝ≥0}
    {epsilon : ℝ} {omega : Velocity d}
    (firstIncoming secondIncoming firstOutgoing secondOutgoing :
      TrajectoryLinearPiece gamma horizon)
    (hfirstParticle : firstOutgoing.particle = firstIncoming.particle)
    (hsecondParticle : secondOutgoing.particle = secondIncoming.particle)
    (diameter_positive : 0 < epsilon)
    (admissible : AdmissibleTrajectory epsilon gamma)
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
  have bridge := ofCollisionAtPair_of_incomingPieces firstIncoming secondIncoming
    diameter_positive admissible collision hfirstBottom hsecondBottom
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
