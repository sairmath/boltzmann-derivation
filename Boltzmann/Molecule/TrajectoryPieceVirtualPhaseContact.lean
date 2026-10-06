module

public import Boltzmann.HardSphere.FreeFlightVirtualPhase
public import Boltzmann.Molecule.TopologicalReduction
public import Boltzmann.Molecule.Definition715PhysicalAffineContactBridge

/-!
# Actual trajectory-piece phases at incoming event germs

The associated variables in Definition 7.3 are the virtual time-zero
phases of the actual linear pieces in Definitions 3.7--3.8. This file uses
the exact free-flight witness of an existing `TrajectoryLinearPiece`,
without choosing a smaller carrier or changing its physical particle.

At a bottom event germ, local position continuity and left continuity of
velocity identify the actual incoming path value with free transport of
that virtual phase. The closure branch uses a nontrivial neighborhood
filter. At time zero, the separate membership branch in
`ApproachesTimeFromSide` supplies the literal path value instead: no limit
from an empty negative-time carrier is used. The local result includes the
terminal time of the closed reduction window.

The final constructors derive the phase-alignment fields of the existing
`Definition715PhysicalAffineContactBridge` from actual incoming pieces.
Global admissibility discharges the strict sign for an actual C-event;
an actual O-event still needs the explicit strict sign because the existing
overlap predicate allows grazing. Neither constructor assumes a phase
equality. There is no measurable family of pieces, physical-indicator
factorization, reverse trajectory realization, or full Proposition 7.5
claim here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere Filter Set
open scoped NNReal InnerProductSpace Topology

noncomputable section

namespace TrajectoryLinearPiece

variable {d N : ℕ} {gamma : RawTrajectory d N} {horizon : ℝ≥0}

/-- The unique virtual time-zero phase of an actual nonempty linear piece,
chosen through its exact free-flight witness on the complete carrier. -/
def virtualPhase (piece : TrajectoryLinearPiece gamma horizon) : PhasePoint d :=
  piece.freeFlight.virtualPhase

/-- The literal piece formula at every time of its existing carrier. -/
theorem eq_freeTransport_virtualPhase
    (piece : TrajectoryLinearPiece gamma horizon)
    {time : ℝ≥0} (htime : time ∈ piece.times) :
    gamma time piece.particle = Kinetic.freeTransport (time : ℝ) piece.virtualPhase :=
  piece.freeFlight.eq_freeTransport_virtualPhase htime

private theorem eq_freeTransport_virtualPhase_of_bottom_continuity
    (piece : TrajectoryLinearPiece gamma horizon) {time : ℝ≥0}
    (hposition : ContinuousWithinAt (trajectoryPosition gamma piece.particle)
      (Iic time) time)
    (hvelocity : ContinuousWithinAt (trajectoryVelocity gamma piece.particle)
      (Iic time) time)
    (hbottom : piece.ApproachesTimeFromSide .bottom time) :
    gamma time piece.particle = Kinetic.freeTransport (time : ℝ) piece.virtualPhase := by
  change time ∈ closure (piece.times ∩ Iio time) ∨
    (time = 0 ∧ time ∈ piece.times) at hbottom
  rcases hbottom with hclosure | ⟨_, hmem⟩
  · let incomingTimes : Set ℝ≥0 := piece.times ∩ Iio time
    haveI : NeBot (𝓝[incomingTimes] time) :=
      mem_closure_iff_nhdsWithin_neBot.mp hclosure
    have hsubset : incomingTimes ⊆ Iic time := by
      intro s hs
      exact le_of_lt (show s < time from hs.2)
    have hphase : ContinuousWithinAt (fun s ↦ gamma s piece.particle)
        (Iic time) time := by
      simpa only [trajectoryPosition, trajectoryVelocity, Boltzmann.position,
        Boltzmann.velocity, Prod.mk.eta] using hposition.prodMk hvelocity
    have haffine : Continuous
        (fun s : ℝ≥0 ↦ Kinetic.freeTransport (s : ℝ) piece.virtualPhase) := by
      unfold Kinetic.freeTransport
      fun_prop
    have heq : Set.EqOn (fun s ↦ gamma s piece.particle)
        (fun s ↦ Kinetic.freeTransport (s : ℝ) piece.virtualPhase)
        incomingTimes := by
      intro s hs
      exact piece.eq_freeTransport_virtualPhase hs.1
    exact tendsto_nhds_unique_of_eventuallyEq
      (hphase.mono hsubset).tendsto
      haffine.continuousAt.continuousWithinAt.tendsto
      (heq.eventuallyEq_of_mem self_mem_nhdsWithin)
  · exact piece.eq_freeTransport_virtualPhase hmem

/-- At an incoming germ in the closed local reduction window, the actual
path value is the free-transport value of the represented piece. Both the
initial membership branch and the terminal incoming germ are retained. -/
theorem eq_freeTransport_virtualPhase_of_bottomGerm_of_admissibleOn
    (piece : TrajectoryLinearPiece gamma horizon) {epsilon : ℝ}
    (admissible : AdmissibleTrajectoryOn epsilon gamma (Icc 0 horizon))
    {time : ℝ≥0} (htime : time ≤ horizon)
    (hbottom : piece.ApproachesTimeFromSide .bottom time) :
    gamma time piece.particle = Kinetic.freeTransport (time : ℝ) piece.virtualPhase := by
  have hwindow : time ∈ Icc (0 : ℝ≥0) horizon := ⟨zero_le, htime⟩
  have hsubset : Iic time ⊆ Icc (0 : ℝ≥0) horizon := by
    intro s hs
    exact ⟨zero_le, le_trans hs htime⟩
  apply piece.eq_freeTransport_virtualPhase_of_bottom_continuity
    ((admissible.positionContinuous piece.particle time hwindow).mono hsubset)
    ((admissible.velocityLeftContinuous piece.particle time hwindow).mono ?_)
    hbottom
  intro s hs
  exact ⟨hsubset hs, hs⟩

/-- The global-admissibility specialization needs no additional
`FreeFlightTrajectory` premise: the piece already supplies exact free
flight, and only the two continuity fields are used at its bottom germ. -/
theorem eq_freeTransport_virtualPhase_of_bottomGerm
    (piece : TrajectoryLinearPiece gamma horizon) {epsilon : ℝ}
    (admissible : AdmissibleTrajectory epsilon gamma)
    {time : ℝ≥0} (hbottom : piece.ApproachesTimeFromSide .bottom time) :
    gamma time piece.particle = Kinetic.freeTransport (time : ℝ) piece.virtualPhase :=
  piece.eq_freeTransport_virtualPhase_of_bottom_continuity
    (admissible.positionContinuous piece.particle).continuousAt.continuousWithinAt
    (admissible.velocityLeftContinuous piece.particle time) hbottom

end TrajectoryLinearPiece

namespace Definition715PhysicalAffineContactBridge

variable {d N : ℕ} {gamma : RawTrajectory d N} {horizon time : ℝ≥0}
  {epsilon : ℝ} {omega : Velocity d}

/-- Actual incoming pieces construct the physical-to-affine C-event bridge.
Their physical particles are the collision labels themselves, and the two
phase equations are derived from the bottom germs, not supplied. -/
theorem ofCollisionAtPair_of_incomingPieces
    (firstPiece secondPiece : TrajectoryLinearPiece gamma horizon)
    (diameter_positive : 0 < epsilon)
    (admissible : AdmissibleTrajectory epsilon gamma)
    (collision : CollisionAtPair epsilon gamma time
      firstPiece.particle secondPiece.particle omega)
    (hfirst : firstPiece.ApproachesTimeFromSide .bottom time)
    (hsecond : secondPiece.ApproachesTimeFromSide .bottom time) :
    Definition715PhysicalAffineContactBridge epsilon gamma time
      firstPiece.particle secondPiece.particle omega
      (firstPiece.virtualPhase, secondPiece.virtualPhase) :=
  ofCollisionAtPair diameter_positive admissible collision
    (firstPiece.eq_freeTransport_virtualPhase_of_bottomGerm admissible hfirst)
    (secondPiece.eq_freeTransport_virtualPhase_of_bottomGerm admissible hsecond)

/-- The analogous actual-piece O-event construction keeps the strict
incoming coefficient explicit: a grazing overlap is not promoted to a
regular-contact kernel event. No phase-alignment premise is added. -/
theorem ofOverlapAtPair_of_incomingPieces_of_strict
    (firstPiece secondPiece : TrajectoryLinearPiece gamma horizon)
    (diameter_positive : 0 < epsilon)
    (admissible : AdmissibleTrajectory epsilon gamma)
    (overlap : OverlapAtPair epsilon gamma time
      firstPiece.particle secondPiece.particle omega)
    (coefficient_strict :
      collisionCoefficient (Boltzmann.velocity (gamma time firstPiece.particle))
        (Boltzmann.velocity (gamma time secondPiece.particle)) omega < 0)
    (hfirst : firstPiece.ApproachesTimeFromSide .bottom time)
    (hsecond : secondPiece.ApproachesTimeFromSide .bottom time) :
    Definition715PhysicalAffineContactBridge epsilon gamma time
      firstPiece.particle secondPiece.particle omega
      (firstPiece.virtualPhase, secondPiece.virtualPhase) :=
  ofOverlapAtPair_of_strict diameter_positive overlap coefficient_strict
    (firstPiece.eq_freeTransport_virtualPhase_of_bottomGerm admissible hfirst)
    (secondPiece.eq_freeTransport_virtualPhase_of_bottomGerm admissible hsecond)

end Definition715PhysicalAffineContactBridge

end

end Boltzmann.Molecule
