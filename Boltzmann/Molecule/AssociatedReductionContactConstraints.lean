module

public import Boltzmann.Molecule.AssociatedReductionOverlapPair
public import Boltzmann.Molecule.AssociatedReductionSerialOutput
public import Boltzmann.Molecule.Definition73AllEdgePhaseAttachment

/-!
# Actual associated-reduction contact and serial constraints

Locked source: arXiv:2408.07818v3, Definition 3.7(2)--(3), Definition 3.8,
and the local constraints (7.3)--(7.4) in Definition 7.3.

Every actual atom has an ordered pre-collisional pair on the two physical
particles represented at its literal bottom ports. This holds for both
original C- and O-atoms, including the non-strict overlap case. The exact
incoming reader and simultaneous clock-origin change identify those LOCAL
trajectory values with free transport of the constructed absolute phases
at the constructed absolute event time. Positive diameter then identifies
the actual oriented normal with the explicit Definition-7.3 normal.

The conclusions use the existing non-strict `PrecollisionalAtNormal`
predicate and literal all-edge phase readers. They retain shared bond
coordinates and each presentation's original first/second serial order.
The serial-output equality is the already proved exact solution of the
four vector constraints, via `definition73_collision_constraints_iff` or
`definition73_overlap_constraints_iff` according to the original kind.

No extra contact, sign, phase-alignment, physical-particle pairing, or
global-admissibility assumption is introduced. In particular, the O-case
does not assert a strict sign or a mass-one regular-contact kernel. These
are necessary geometric constraints of an actual reduction, not a reverse
realization theorem, strict chronological domain membership, a physical
indicator equivalence, or construction of the global associated Delta.
The trajectory itself is evaluated only at its original LOCAL time.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

private theorem freeTransport_relativePosition {d : ℕ}
    (p : ℝ × (PhasePoint d × PhasePoint d)) :
    Boltzmann.position (Kinetic.freeTransport p.1 p.2.1) -
        Boltzmann.position (Kinetic.freeTransport p.1 p.2.2) =
      p.2.1.1 - p.2.2.1 + p.1 • (p.2.1.2 - p.2.2.2) := by
  dsimp [Boltzmann.position, Kinetic.freeTransport]
  module

/-- Positive-diameter non-strict pre-collisional contact identifies the
explicit affine normal with the existing physical normal. No strict sign,
time-window condition, trajectory, or nonzero relative velocity is needed. -/
theorem definition73ContactNormal_eq_of_precollisionalAtNormal {d : ℕ}
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (p : ℝ × (PhasePoint d × PhasePoint d)) {omega : Velocity d}
    (hcontact : PrecollisionalAtNormal epsilon
      (Kinetic.freeTransport p.1 p.2.1)
      (Kinetic.freeTransport p.1 p.2.2) omega) :
    definition73ContactNormal epsilon p = omega := by
  have hseparation :
      p.2.1.1 - p.2.2.1 + p.1 • (p.2.1.2 - p.2.2.2) =
        epsilon • omega := by
    rw [← freeTransport_relativePosition p]
    exact hcontact.1.1
  rw [definition73ContactNormal, hseparation,
    inv_smul_smul₀ hepsilon.ne' omega]

namespace AssociatedTopologicalReduction

variable {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
  {gamma : RawTrajectory d N} {tau : ℝ≥0}
  (r : AssociatedTopologicalReduction data epsilon gamma tau)

/-- At every actual original C/O atom, the absolute incoming readers obey
the existing non-strict pre-collisional predicate with the canonical
Definition-7.3 normal. The actual physical pair and its order are derived
from the reduction, rather than supplied as additional hypotheses. -/
theorem precollisionalAtNormal_absoluteClock
    {atom : data.incidence.Atom}
    (presentation : data.incidence.Definition73AtomBranchPresentation atom) :
    let p := (r.absoluteClockAtomTimes atom,
      presentation.incomingPhasePair r.absoluteClockEdgePhase)
    PrecollisionalAtNormal epsilon
      (Kinetic.freeTransport p.1 p.2.1)
      (Kinetic.freeTransport p.1 p.2.2)
      (definition73ContactNormal epsilon p) := by
  have hexists : ∃ omega : Velocity d,
      PrecollisionalAtNormal epsilon
        (gamma (r.events.eventTime atom)
          (r.segmentPieceEquiv
            (data.incidence.maximalOvSegmentOf
              (data.incidence.portEdge presentation.bottomFirst))).1.particle)
        (gamma (r.events.eventTime atom)
          (r.segmentPieceEquiv
            (data.incidence.maximalOvSegmentOf
              (data.incidence.portEdge presentation.bottomSecond))).1.particle)
        omega := by
    cases hkind : data.incidence.atomKind atom with
    | C =>
        obtain ⟨omega, hcollision⟩ :=
          r.exists_collisionAtPair_incomingPieceParticles presentation hkind
        exact ⟨omega, hcollision.precollisional.2⟩
    | O =>
        obtain ⟨omega, hoverlap⟩ :=
          r.exists_overlapAtPair_incomingPieceParticles presentation hkind
        exact ⟨omega, hoverlap.precollisional.2⟩
  obtain ⟨omega, hactual⟩ := hexists
  have hfirst := r.eq_freeTransport_absoluteClockEdgePhase_of_bottom_incidence
    (RawIncidence.edgeAtAtomOnBottom_portEdge presentation.bottomFirst_mem)
  have hsecond := r.eq_freeTransport_absoluteClockEdgePhase_of_bottom_incidence
    (RawIncidence.edgeAtAtomOnBottom_portEdge presentation.bottomSecond_mem)
  have hphase : PrecollisionalAtNormal epsilon
      (Kinetic.freeTransport (r.absoluteClockAtomTimes atom)
        (presentation.incomingPhasePair r.absoluteClockEdgePhase).1)
      (Kinetic.freeTransport (r.absoluteClockAtomTimes atom)
        (presentation.incomingPhasePair r.absoluteClockEdgePhase).2) omega :=
    (congrArg₂ (fun first second : PhasePoint d ↦
      PrecollisionalAtNormal epsilon first second omega) hfirst hsecond).mp hactual
  let p : ℝ × (PhasePoint d × PhasePoint d) :=
    (r.absoluteClockAtomTimes atom,
      presentation.incomingPhasePair r.absoluteClockEdgePhase)
  have hnormal : definition73ContactNormal epsilon p = omega :=
    definition73ContactNormal_eq_of_precollisionalAtNormal r.epsilon_pos p hphase
  exact (congrArg
    (PrecollisionalAtNormal epsilon (Kinetic.freeTransport p.1 p.2.1)
      (Kinetic.freeTransport p.1 p.2.2)) hnormal.symm).mp hphase

/-- The actual absolute-clock incoming readers satisfy the scalar radius
equation and the original nonpositive incoming coefficient. Equality in the
coefficient is retained, especially for O-events. -/
theorem absoluteClock_separationNorm_and_incomingCoefficient
    {atom : data.incidence.Atom}
    (presentation : data.incidence.Definition73AtomBranchPresentation atom) :
    let p := (r.absoluteClockAtomTimes atom,
      presentation.incomingPhasePair r.absoluteClockEdgePhase)
    ‖p.2.1.1 - p.2.2.1 + p.1 • (p.2.1.2 - p.2.2.2)‖ = epsilon ∧
      collisionCoefficient p.2.1.2 p.2.2.2
        (definition73ContactNormal epsilon p) ≤ 0 := by
  let p := (r.absoluteClockAtomTimes atom,
    presentation.incomingPhasePair r.absoluteClockEdgePhase)
  have hcontact : PrecollisionalAtNormal epsilon
      (Kinetic.freeTransport p.1 p.2.1)
      (Kinetic.freeTransport p.1 p.2.2)
      (definition73ContactNormal epsilon p) :=
    r.precollisionalAtNormal_absoluteClock presentation
  change ‖p.2.1.1 - p.2.2.1 + p.1 • (p.2.1.2 - p.2.2.2)‖ = epsilon ∧
    collisionCoefficient p.2.1.2 p.2.2.2 (definition73ContactNormal epsilon p) ≤ 0
  constructor
  · rw [← freeTransport_relativePosition p, hcontact.1.1, norm_smul,
      hcontact.1.2, mul_one, Real.norm_eq_abs, abs_of_pos r.epsilon_pos]
  · exact hcontact.2

/-- Every actual atom simultaneously satisfies the existing canonical
pre-collisional contact predicate and its original C/O serial-output
equation on the same full all-edge phase configuration. The latter is
equivalent to the four local vector constraints, not a replacement for the
scalar contact condition or the global physical indicator. -/
theorem absoluteClock_contact_and_serial_constraints
    {atom : data.incidence.Atom}
    (presentation : data.incidence.Definition73AtomBranchPresentation atom) :
    let p := (r.absoluteClockAtomTimes atom,
      presentation.incomingPhasePair r.absoluteClockEdgePhase)
    PrecollisionalAtNormal epsilon
      (Kinetic.freeTransport p.1 p.2.1)
      (Kinetic.freeTransport p.1 p.2.2)
      (definition73ContactNormal epsilon p) ∧
    presentation.outgoingPhasePair r.absoluteClockEdgePhase =
      definition73SerialOutput (data.incidence.atomKind atom) epsilon p := by
  constructor
  · exact r.precollisionalAtNormal_absoluteClock presentation
  · exact r.absoluteClockEdgePhase_topPair_eq_serialOutput presentation

end AssociatedTopologicalReduction

end

end Boltzmann.Molecule
