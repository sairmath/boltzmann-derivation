module

public import Boltzmann.Molecule.LocalAdmissibleCollisionContact
public import Boltzmann.Molecule.AssociatedReductionCollisionPair

/-!
# The exact local-clock C-contact of an actual associated reduction

This file combines the actual incidence/event correspondence, the derived
ordered collision pair, and local closed-window admissibility. Every
C-atom has an existing physical-to-affine contact bridge whose incoming
phases are the literal local-clock phases of its two displayed bottom
ports. The contact normal is witnessed by an actual collision.

The four represented incoming/outgoing pieces then satisfy the exact C
serial-output formula. Both physical particle pairing and incoming phase
alignment are derived from the same reduction. Strict incoming sign is
derived from local left continuity and the genuine collision right limit;
it is not an extra hypothesis.

The only inputs are an actual `AssociatedTopologicalReduction`, an actual
four-port branch presentation, and the original atom's C-kind equality.
No normalized labels, global admissibility, phase/particle alignment,
strict-sign premise, or endpoint deletion is added. Actual event times and
the virtual phases remain on the associated LOCAL clock, and every piece
retains its complete global time carrier. This is not a construction of
prescribed dynamics, reverse realization, a physical-indicator recursion,
or a global Definition-7.3 Delta measure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

namespace AssociatedTopologicalReduction

variable {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
  {gamma : RawTrajectory d N} {tau : ℝ≥0}
  (r : AssociatedTopologicalReduction data epsilon gamma tau)

private theorem serialAt_of_displayedSerialPair
    {M : RawIncidence} {atom : M.Atom} {bottom top : M.Port}
    (hserial : M.Definition73SerialPairAt atom bottom top) :
    M.SerialAt atom (M.portEdge bottom) (M.portEdge top) := by
  refine ⟨RawIncidence.edgeAtAtomOnBottom_portEdge hserial.1, ?_, hserial.2.2⟩
  rw [M.edgeAtAtomOnSide_iff]
  exact ⟨top, ((M.mem_topPortsAt atom top).mp hserial.2.1).1,
    ((M.mem_topPortsAt atom top).mp hserial.2.1).2, rfl⟩

private theorem eventTime_le_horizon_of_collision
    {atom : data.incidence.Atom} (hC : data.incidence.atomKind atom = .C) :
    r.events.eventTime atom ≤ associatedTransportTime data tau := by
  rw [r.events.collision_time ⟨atom, hC⟩]
  exact (r.events.collisionEquiv ⟨atom, hC⟩).time_mem_window.2

/-- The ordered actual C-event constructs the existing physical-to-affine
bridge at the literal local-clock bottom-port phases. All alignment and
strictness fields are consequences of the same reduction certificate. -/
theorem exists_collisionContactBridge_localClock
    {atom : data.incidence.Atom}
    (presentation : data.incidence.Definition73AtomBranchPresentation atom)
    (hC : data.incidence.atomKind atom = .C) :
    ∃ omega : Velocity d,
      CollisionAtPair epsilon gamma (r.events.eventTime atom)
        (r.segmentPieceEquiv
          (data.incidence.maximalOvSegmentOf
            (data.incidence.portEdge presentation.bottomFirst))).1.particle
        (r.segmentPieceEquiv
          (data.incidence.maximalOvSegmentOf
            (data.incidence.portEdge presentation.bottomSecond))).1.particle omega ∧
      Definition715PhysicalAffineContactBridge epsilon gamma (r.events.eventTime atom)
        (r.segmentPieceEquiv
          (data.incidence.maximalOvSegmentOf
            (data.incidence.portEdge presentation.bottomFirst))).1.particle
        (r.segmentPieceEquiv
          (data.incidence.maximalOvSegmentOf
            (data.incidence.portEdge presentation.bottomSecond))).1.particle omega
        (r.localClockEdgePhase (data.incidence.portEdge presentation.bottomFirst),
          r.localClockEdgePhase (data.incidence.portEdge presentation.bottomSecond)) := by
  obtain ⟨omega, hcollision⟩ :=
    r.exists_collisionAtPair_incomingPieceParticles presentation hC
  have hfirst := r.serial_lower_approaches hC
    (serialAt_of_displayedSerialPair presentation.first_serial)
  have hsecond := r.serial_lower_approaches hC
    (serialAt_of_displayedSerialPair presentation.second_serial)
  refine ⟨omega, hcollision, ?_⟩
  exact Definition715PhysicalAffineContactBridge.ofCollisionAtPair_of_incomingPieces_of_admissibleOn
    (r.segmentPieceEquiv
      (data.incidence.maximalOvSegmentOf
        (data.incidence.portEdge presentation.bottomFirst))).1
    (r.segmentPieceEquiv
      (data.incidence.maximalOvSegmentOf
        (data.incidence.portEdge presentation.bottomSecond))).1
    r.epsilon_pos r.trajectoryAdmissible (r.eventTime_le_horizon_of_collision hC)
    hcollision hfirst.1 hsecond.1

/-- The literal ordered top-port local-clock phase pair is exactly the C
serial output of the literal bottom-port pair at this atom's actual local
event time. No phase, particle, normal, or strictness identity is assumed. -/
theorem localClockEdgePhase_topPair_eq_collisionSerialOutput
    {atom : data.incidence.Atom}
    (presentation : data.incidence.Definition73AtomBranchPresentation atom)
    (hC : data.incidence.atomKind atom = .C) :
    (r.localClockEdgePhase (data.incidence.portEdge presentation.topFirst),
      r.localClockEdgePhase (data.incidence.portEdge presentation.topSecond)) =
      definition73SerialOutput .C epsilon
        ((r.events.eventTime atom : ℝ),
          (r.localClockEdgePhase (data.incidence.portEdge presentation.bottomFirst),
            r.localClockEdgePhase (data.incidence.portEdge presentation.bottomSecond))) := by
  obtain ⟨omega, hcollision⟩ :=
    r.exists_collisionAtPair_incomingPieceParticles presentation hC
  have hfirstSerial := serialAt_of_displayedSerialPair presentation.first_serial
  have hsecondSerial := serialAt_of_displayedSerialPair presentation.second_serial
  have hfirstBottom := r.serial_lower_approaches hC hfirstSerial
  have hsecondBottom := r.serial_lower_approaches hC hsecondSerial
  have hfirstTop := r.serial_upper_approaches hC hfirstSerial
  have hsecondTop := r.serial_upper_approaches hC hsecondSerial
  have hparticles := r.serialPieceParticles_eq presentation
  exact Definition715PhysicalAffineContactBridge.incomingOutgoingPieces_collisionSerialOutput_of_admissibleOn
    (r.segmentPieceEquiv
      (data.incidence.maximalOvSegmentOf
        (data.incidence.portEdge presentation.bottomFirst))).1
    (r.segmentPieceEquiv
      (data.incidence.maximalOvSegmentOf
        (data.incidence.portEdge presentation.bottomSecond))).1
    (r.segmentPieceEquiv
      (data.incidence.maximalOvSegmentOf
        (data.incidence.portEdge presentation.topFirst))).1
    (r.segmentPieceEquiv
      (data.incidence.maximalOvSegmentOf
        (data.incidence.portEdge presentation.topSecond))).1
    hparticles.1.symm hparticles.2.symm r.epsilon_pos r.trajectoryAdmissible
    (r.eventTime_le_horizon_of_collision hC) hcollision
    hfirstBottom.1 hsecondBottom.1 hfirstTop.1 hsecondTop.1

end AssociatedTopologicalReduction

end

end Boltzmann.Molecule
