module

public import Boltzmann.Molecule.TrajectoryPieceVirtualPhaseContact
public import Boltzmann.Molecule.AssociatedTopologicalReduction

/-!
# Local-clock edge phases of an actual associated reduction

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8, equation (3.10),
Remark 3.24, and the trajectory-piece phases used in Definition 7.3.

Each actual molecule edge selects its canonical maximal ov-segment, then
the existing associated reduction selects that segment's actual maximal
trajectory piece. Its virtual time-zero phase gives a canonical edge phase
relative to the LOCAL clock of the associated trajectory. Every carrier-time
reader uses the physical particle of that exact represented piece, not an
arbitrarily chosen or normalized molecule-line label.

Edges in one maximal ov-segment have identical phases, in particular across
an O-serial passage. At every actual bottom incidence, the collision or
overlap incidence field supplies the incoming germ and the event supplies
its local horizon bound. Local admissibility then identifies the incoming
path value with free transport of this same edge phase. No affine-alignment,
continuity, or particle-matching premise is added.

The clock distinction is essential. The reduction uses layer bands
[(layer-ellLo)*tau,(layer-ellLo+1)*tau], whereas Definition 7.3 uses absolute
paper bands [(layer-1)*tau,layer*tau]. For ellLo greater than one, identifying
the two requires the simultaneous transport tPaper=tLocal+c and
zPaper=freeTransport(-c) zLocal, with c=(ellLo-1)*tau. This module does not
assert that separate transport bridge or call its local data an absolute
Definition-7.3 configuration. No outgoing germ, strict contact coefficient,
physical-indicator factorization, or reverse trajectory construction is
claimed.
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

/-- The virtual time-zero phase of the actual piece represented by an edge's
canonical maximal ov-segment, measured on the associated LOCAL clock. -/
def localClockEdgePhase (edge : data.incidence.Edge) : PhasePoint d :=
  (r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf edge)).1.virtualPhase

/-- At any time in the complete represented piece carrier, the actual
physical particle follows free transport of the edge's local-clock phase. -/
theorem eq_freeTransport_localClockEdgePhase_of_mem
    (edge : data.incidence.Edge) {time : ℝ≥0}
    (htime : time ∈
      (r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf edge)).1.times) :
    gamma time (r.segmentPieceEquiv
        (data.incidence.maximalOvSegmentOf edge)).1.particle =
      Kinetic.freeTransport (time : ℝ) (r.localClockEdgePhase edge) :=
  (r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf edge)).1.eq_freeTransport_virtualPhase
    htime

/-- The exact segment partition makes the local-clock edge phase constant
on each maximal ov-segment, without comparing unrelated physical pieces. -/
theorem localClockEdgePhase_eq_of_sameMaximalOvSegment
    {first second : data.incidence.Edge}
    (hsame : data.incidence.SameMaximalOvSegment first second) :
    r.localClockEdgePhase first = r.localClockEdgePhase second := by
  have hsegment : data.incidence.maximalOvSegmentOf first =
      data.incidence.maximalOvSegmentOf second := by
    apply Subtype.ext
    exact (data.incidence.maximalOvSegmentEdges_eq_iff first second).mpr hsame
  exact congrArg (fun segment ↦ (r.segmentPieceEquiv segment).1.virtualPhase) hsegment

/-- An actual O-serial passage leaves the represented local-clock phase
unchanged, since both edges generate the same maximal ov-segment. -/
theorem localClockEdgePhase_eq_of_oSerial
    {atom : data.incidence.Atom}
    (hkind : data.incidence.atomKind atom = .O)
    {lower upper : data.incidence.Edge}
    (hserial : data.incidence.SerialAt atom lower upper) :
    r.localClockEdgePhase lower = r.localClockEdgePhase upper :=
  r.localClockEdgePhase_eq_of_sameMaximalOvSegment
    (data.incidence.sameMaximalOvSegment_of_oSerialNext ⟨atom, hkind, hserial⟩)

/-- At an actual bottom incidence, either kind's event correspondence and
the reduction's LOCAL admissibility derive the incoming physical phase
formula. The label is exactly the represented piece's physical particle;
no normalized-label agreement or assumed phase formula is used. -/
theorem eq_freeTransport_localClockEdgePhase_of_bottom_incidence
    {atom : data.incidence.Atom} {edge : data.incidence.Edge}
    (hincident : data.incidence.EdgeAtAtomOnSide atom .bottom edge) :
    gamma (r.events.eventTime atom)
        (r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf edge)).1.particle =
      Kinetic.freeTransport (r.events.eventTime atom : ℝ) (r.localClockEdgePhase edge) := by
  have hlocal :
      (r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf edge)).1.ApproachesTimeFromSide
          .bottom (r.events.eventTime atom) ∧
        r.events.eventTime atom ≤ associatedTransportTime data tau := by
    cases hkind : data.incidence.atomKind atom with
    | C =>
        have htouch := r.collision_incidence ⟨atom, hkind⟩
          (data.incidence.maximalOvSegmentOf edge) .bottom
          ⟨edge, data.incidence.mem_maximalOvSegmentOf edge, hincident⟩
        rw [r.events.collision_time ⟨atom, hkind⟩]
        exact ⟨htouch.1, (r.events.collisionEquiv ⟨atom, hkind⟩).time_mem_window.2⟩
    | O =>
        have htouch := r.overlap_incidence ⟨atom, hkind⟩
          (data.incidence.maximalOvSegmentOf edge) .bottom
          ⟨edge, data.incidence.mem_maximalOvSegmentOf edge, hincident⟩
        rw [r.events.overlap_time ⟨atom, hkind⟩]
        exact ⟨htouch.1, (r.events.overlapEmbedding ⟨atom, hkind⟩).time_mem_window.2⟩
  exact (r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf edge)).1.eq_freeTransport_virtualPhase_of_bottomGerm_of_admissibleOn
    r.trajectoryAdmissible hlocal.2 hlocal.1

end AssociatedTopologicalReduction

end

end Boltzmann.Molecule
