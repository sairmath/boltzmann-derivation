module

public import Boltzmann.Molecule.Definition715LocalContactIdentity
public import Boltzmann.HardSphere.ModifiedDynamics

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/-!
# Equation (7.15): explicit physical-to-affine contact boundary

The local kernel in `Definition715LocalContactIdentity` is parametrized by
two virtual time-zero phases and is concentrated at a supplied strict
incoming affine contact.  A trajectory collision or overlap, on the other
hand, is stated using the phases of two labeled particles at a nonnegative
physical time.  This production module isolates the exact pointwise data
needed to pass from the latter representation to the former.

The bridge deliberately records the two phase-alignment equalities.  The
existing labeled associated topological reduction identifies molecule lines
with physical particle labels, but it does not identify an associated edge
phase with the affine coefficients of the represented trajectory piece.
That missing identification is therefore not inferred here.

For a C-event, global `AdmissibleTrajectory` and `CollisionAtPair` discharge
the strict-sign field: a realized collision cannot be grazing because its
velocity is discontinuous.  A constructor with the strict sign left explicit
is retained for locally admissible trajectories, for which the corresponding
strictness adapter has not yet been proved.  For an O-event the strict sign
is always explicit, since `OverlapAtPair` permits the non-strict grazing
boundary.  The global `CollisionAtPair` interface also carries the full
N-particle Definition-3.7 event data and is stronger than the paper's local
two-body indicator.  The generic local identity below accepts either atom
kind but does not infer that kind from the physical event; only the two
specialized consequences bind C and O respectively.  No grazing-null,
endpoint-null, measurable event-time selector,
physical-indicator equivalence, reverse realizability, full equation (7.15),
or Proposition 7.5 statement is made here.
-/

namespace Boltzmann.Molecule

open Boltzmann.HardSphere MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal

noncomputable section

/-- The virtual time-zero phase pair obtained by transporting the
collision-law output pair back from the event time.  This is the exact
`(x_out - t * v_out, v_out)` pair printed on the right of (7.15). -/
def definition715CollisionOutgoingVirtualPair
    {d N : ℕ} (gamma : RawTrajectory d N) (time : ℝ≥0)
    (first second : Fin N) (omega : Velocity d) :
    PhasePoint d × PhasePoint d :=
  let output := phaseCollisionMap (gamma time first) (gamma time second) omega
  (Kinetic.freeTransport (-(time : ℝ)) output.1,
    Kinetic.freeTransport (-(time : ℝ)) output.2)

/-- Exact pointwise boundary between a physical pair event and the strict
incoming affine contact used by the Definition-7.3 local kernel.

The structure is a certificate, not an existence assertion.  In particular,
the phase-alignment fields are the missing representation bridge between
associated edge phases and physical trajectory pieces. -/
structure Definition715PhysicalAffineContactBridge
    {d N : ℕ} (epsilon : ℝ) (gamma : RawTrajectory d N)
    (time : ℝ≥0) (first second : Fin N) (omega : Velocity d)
    (z : PhasePoint d × PhasePoint d) : Prop where
  diameter_positive : 0 < epsilon
  precollisional : PrecollisionalAt epsilon gamma time first second omega
  coefficient_strict :
    collisionCoefficient (Boltzmann.velocity (gamma time first))
      (Boltzmann.velocity (gamma time second)) omega < 0
  first_phase_at_event :
    gamma time first = Kinetic.freeTransport (time : ℝ) z.1
  second_phase_at_event :
    gamma time second = Kinetic.freeTransport (time : ℝ) z.2

namespace Definition715PhysicalAffineContactBridge

variable {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
  {time : ℝ≥0} {first second : Fin N} {omega : Velocity d}
  {z : PhasePoint d × PhasePoint d}

/-- The physical oriented-contact equation becomes the affine relative
position equation on the supplied virtual phases. -/
theorem relativePosition_eq_smul_normal
    (bridge : Definition715PhysicalAffineContactBridge epsilon gamma time
      first second omega z) :
    z.1.1 - z.2.1 + (time : ℝ) • (z.1.2 - z.2.2) = epsilon • omega := by
  calc
    z.1.1 - z.2.1 + (time : ℝ) • (z.1.2 - z.2.2) =
        Boltzmann.position (Kinetic.freeTransport (time : ℝ) z.1) -
          Boltzmann.position (Kinetic.freeTransport (time : ℝ) z.2) := by
      simp only [Kinetic.freeTransport_position, Boltzmann.position]
      module
    _ = Boltzmann.position (gamma time first) -
        Boltzmann.position (gamma time second) := by
      rw [bridge.first_phase_at_event, bridge.second_phase_at_event]
    _ = epsilon • omega := bridge.precollisional.2.1.1

/-- The stored physical strict sign is the same velocity-normal coefficient
computed from the two virtual incoming phases. -/
theorem incomingCoefficient_lt_zero
    (bridge : Definition715PhysicalAffineContactBridge epsilon gamma time
      first second omega z) :
    collisionCoefficient z.1.2 z.2.2 omega < 0 := by
  have hstrict := bridge.coefficient_strict
  rw [bridge.first_phase_at_event, bridge.second_phase_at_event] at hstrict
  simpa only [Boltzmann.velocity, Kinetic.freeTransport_velocity] using hstrict

/-- Positive diameter turns strict physical pre-collision into the exact
strict incoming-time predicate used by the radial-time kernel. -/
theorem time_mem_definition73IncomingTimes
    (bridge : Definition715PhysicalAffineContactBridge epsilon gamma time
      first second omega z) :
    (time : ℝ) ∈ definition73IncomingTimes
      (z.1.1 - z.2.1) (z.1.2 - z.2.2) := by
  change ⟪z.1.2 - z.2.2,
      z.1.1 - z.2.1 + (time : ℝ) • (z.1.2 - z.2.2)⟫_ℝ < 0
  rw [bridge.relativePosition_eq_smul_normal, real_inner_smul_right]
  simpa only [collisionCoefficient] using
    mul_neg_of_pos_of_neg bridge.diameter_positive
      bridge.incomingCoefficient_lt_zero

/-- The physical oriented contact gives the scalar radius equation expected
by the local radial-time kernel. -/
theorem separationNorm_eq_diameter
    (bridge : Definition715PhysicalAffineContactBridge epsilon gamma time
      first second omega z) :
    ‖z.1.1 - z.2.1 + (time : ℝ) • (z.1.2 - z.2.2)‖ = epsilon := by
  rw [bridge.relativePosition_eq_smul_normal, norm_smul,
    bridge.precollisional.2.1.2, mul_one, Real.norm_eq_abs,
    abs_of_pos bridge.diameter_positive]

/-- The normal reconstructed by Definition 7.3 is literally the physical
oriented collision normal. -/
theorem definition73ContactNormal_eq
    (bridge : Definition715PhysicalAffineContactBridge epsilon gamma time
      first second omega z) :
    definition73ContactNormal epsilon ((time : ℝ), z) = omega := by
  rw [definition73ContactNormal, bridge.relativePosition_eq_smul_normal,
    inv_smul_smul₀ bridge.diameter_positive.ne' omega]

/-- A physical-to-affine bridge whose time lies in the printed window
supplies C667's local strict-contact event. -/
theorem closedStrictIncomingContact
    {M : RawIncidence} (layers : LayerData M) (tau : PositiveLayerWidth)
    (atom : M.Atom) (tMin : ℝ)
    (bridge : Definition715PhysicalAffineContactBridge epsilon gamma time
      first second omega z)
    (hwindow : (time : ℝ) ∈
      definition75ClosedInductionTimeWindow layers tau atom tMin) :
    definition715ClosedStrictIncomingContact
      layers tau atom tMin epsilon z :=
  ⟨(time : ℝ), hwindow, bridge.time_mem_definition73IncomingTimes,
    bridge.separationNorm_eq_diameter⟩

/-- Transporting the C-atom serial output to the event time recovers exactly
the physical post-collisional phase pair. -/
theorem collisionOutput_at_event
    (bridge : Definition715PhysicalAffineContactBridge epsilon gamma time
      first second omega z) :
    (Kinetic.freeTransport (time : ℝ)
        (definition73SerialOutput .C epsilon ((time : ℝ), z)).1,
      Kinetic.freeTransport (time : ℝ)
        (definition73SerialOutput .C epsilon ((time : ℝ), z)).2) =
      phaseCollisionMap (gamma time first) (gamma time second) omega := by
  have hgeometry :=
    definition73SerialOutput_collision_geometry epsilon ((time : ℝ), z)
  dsimp only at hgeometry
  apply Prod.ext
  · rw [hgeometry.1, bridge.definition73ContactNormal_eq,
      bridge.first_phase_at_event, bridge.second_phase_at_event]
    rfl
  · rw [hgeometry.2, bridge.definition73ContactNormal_eq,
      bridge.first_phase_at_event, bridge.second_phase_at_event]
    rfl

/-- Equivalently, the local C serial output is the collision-law output pair
transported back to virtual time zero, exactly as on the right of
(7.15). -/
theorem collisionSerialOutput_eq_outgoingVirtualPair
    (bridge : Definition715PhysicalAffineContactBridge epsilon gamma time
      first second omega z) :
    definition73SerialOutput .C epsilon ((time : ℝ), z) =
      definition715CollisionOutgoingVirtualPair gamma time first second
        omega := by
  have htransport := congrArg
    (fun output : PhasePoint d × PhasePoint d ↦
      (Kinetic.freeTransport (-(time : ℝ)) output.1,
        Kinetic.freeTransport (-(time : ℝ)) output.2))
    bridge.collisionOutput_at_event
  simpa only [definition715CollisionOutgoingVirtualPair,
    ← Kinetic.freeTransport_add, neg_add_cancel, Kinetic.freeTransport_zero]
      using htransport

/-- A collision witness certifies that the event-time version of the local C
output is the actual outgoing right limit of the physical pair. -/
theorem collisionOutput_hasOutgoingPhasePairAt
    (bridge : Definition715PhysicalAffineContactBridge epsilon gamma time
      first second omega z)
    (collision : CollisionAtPair epsilon gamma time first second omega) :
    HasOutgoingPhasePairAt gamma first second time
      (Kinetic.freeTransport (time : ℝ)
          (definition73SerialOutput .C epsilon ((time : ℝ), z)).1,
        Kinetic.freeTransport (time : ℝ)
          (definition73SerialOutput .C epsilon ((time : ℝ), z)).2) := by
  rw [bridge.collisionOutput_at_event]
  exact collision.outgoing

/-- On the O branch, the serial kernel leaves both virtual incoming phases
unchanged, so their event-time transports recover the supplied physical
event phases.  This statement does not remove the bridge's explicit strict
sign requirement. -/
theorem overlapOutput_at_event
    (bridge : Definition715PhysicalAffineContactBridge epsilon gamma time
      first second omega z) :
    (Kinetic.freeTransport (time : ℝ)
        (definition73SerialOutput .O epsilon ((time : ℝ), z)).1,
      Kinetic.freeTransport (time : ℝ)
        (definition73SerialOutput .O epsilon ((time : ℝ), z)).2) =
      (gamma time first, gamma time second) := by
  simp only [definition73SerialOutput, bridge.first_phase_at_event,
    bridge.second_phase_at_event]

/-! ## Honest constructors at the trajectory boundary -/

/-- A C-event constructor with strictness left explicit.  This is the
boundary form available for a bare or only locally admissible trajectory. -/
theorem ofCollisionAtPair_of_strict
    (diameter_positive : 0 < epsilon)
    (collision : CollisionAtPair epsilon gamma time first second omega)
    (coefficient_strict :
      collisionCoefficient (Boltzmann.velocity (gamma time first))
        (Boltzmann.velocity (gamma time second)) omega < 0)
    (first_phase_at_event :
      gamma time first = Kinetic.freeTransport (time : ℝ) z.1)
    (second_phase_at_event :
      gamma time second = Kinetic.freeTransport (time : ℝ) z.2) :
    Definition715PhysicalAffineContactBridge epsilon gamma time first second
      omega z where
  diameter_positive := diameter_positive
  precollisional := collision.precollisional
  coefficient_strict := coefficient_strict
  first_phase_at_event := first_phase_at_event
  second_phase_at_event := second_phase_at_event

/-- Global admissibility discharges the strict C-event sign using the
existing non-grazing theorem for realized Definition-3.7 collisions. -/
theorem ofCollisionAtPair
    (diameter_positive : 0 < epsilon)
    (admissible : AdmissibleTrajectory epsilon gamma)
    (collision : CollisionAtPair epsilon gamma time first second omega)
    (first_phase_at_event :
      gamma time first = Kinetic.freeTransport (time : ℝ) z.1)
    (second_phase_at_event :
      gamma time second = Kinetic.freeTransport (time : ℝ) z.2) :
    Definition715PhysicalAffineContactBridge epsilon gamma time first second
      omega z :=
  ofCollisionAtPair_of_strict diameter_positive collision
    (collisionCoefficient_lt_zero_of_collisionAtPair admissible collision)
    first_phase_at_event second_phase_at_event

/-- An O-event supplies the same bridge only after strict incoming sign is
given explicitly.  Raw `OverlapAtPair` intentionally permits grazing, so no
unconditional constructor exists. -/
theorem ofOverlapAtPair_of_strict
    (diameter_positive : 0 < epsilon)
    (overlap : OverlapAtPair epsilon gamma time first second omega)
    (coefficient_strict :
      collisionCoefficient (Boltzmann.velocity (gamma time first))
        (Boltzmann.velocity (gamma time second)) omega < 0)
    (first_phase_at_event :
      gamma time first = Kinetic.freeTransport (time : ℝ) z.1)
    (second_phase_at_event :
      gamma time second = Kinetic.freeTransport (time : ℝ) z.2) :
    Definition715PhysicalAffineContactBridge epsilon gamma time first second
      omega z where
  diameter_positive := diameter_positive
  precollisional := overlap.precollisional
  coefficient_strict := coefficient_strict
  first_phase_at_event := first_phase_at_event
  second_phase_at_event := second_phase_at_event

/-! ## Conditional local-kernel consequences -/

/-- The bridge feeds directly into C667's exact closed-window local kernel
identity.  It remains conditional on the physical time-window and phase
alignment data stored above. -/
theorem closedWindowLocalContactIdentity
    {M : RawIncidence} (layers : LayerData M) (tau : PositiveLayerWidth)
    (atom : M.Atom) (tMin : ℝ) (kind : AtomKind)
    (bridge : Definition715PhysicalAffineContactBridge epsilon gamma time
      first second omega z)
    (hwindow : (time : ℝ) ∈
      definition75ClosedInductionTimeWindow layers tau atom tMin)
    (Q : ((PhasePoint d × PhasePoint d) × ℝ) → ℝ≥0∞) :
    ∫⁻ output in Prod.snd ⁻¹'
          definition75ClosedInductionTimeWindow layers tau atom tMin,
        Q output
        ∂definition73PhaseTimeRegularContactKernel d kind (epsilon, z) =
      Q (definition73SerialOutput kind epsilon ((time : ℝ), z),
        (time : ℝ)) := by
  exact definition715ClosedWindowLocalContactIdentity layers tau atom tMin
    kind z hwindow bridge.time_mem_definition73IncomingTimes
      bridge.separationNorm_eq_diameter Q

/-- Exact C-event form of the local calculation, with the output written as
the physical post-collisional pair transported back to virtual time zero.
This is only the realized forward branch of (7.15), not the `1_col`
indicator equivalence or its complementary branch. -/
theorem collisionAtPair_closedWindowLocalContactIdentity
    {M : RawIncidence} (layers : LayerData M) (tau : PositiveLayerWidth)
    (atom : M.Atom) (tMin : ℝ)
    (diameter_positive : 0 < epsilon)
    (admissible : AdmissibleTrajectory epsilon gamma)
    (collision : CollisionAtPair epsilon gamma time first second omega)
    (first_phase_at_event :
      gamma time first = Kinetic.freeTransport (time : ℝ) z.1)
    (second_phase_at_event :
      gamma time second = Kinetic.freeTransport (time : ℝ) z.2)
    (hwindow : (time : ℝ) ∈
      definition75ClosedInductionTimeWindow layers tau atom tMin)
    (Q : ((PhasePoint d × PhasePoint d) × ℝ) → ℝ≥0∞) :
    ∫⁻ output in Prod.snd ⁻¹'
          definition75ClosedInductionTimeWindow layers tau atom tMin,
        Q output
        ∂definition73PhaseTimeRegularContactKernel d .C (epsilon, z) =
      Q (definition715CollisionOutgoingVirtualPair gamma time first second
          omega,
        (time : ℝ)) := by
  let bridge := ofCollisionAtPair diameter_positive admissible collision
    first_phase_at_event second_phase_at_event
  rw [closedWindowLocalContactIdentity layers tau atom tMin .C bridge hwindow Q,
    bridge.collisionSerialOutput_eq_outgoingVirtualPair]

/-- Exact strict O-event form of the same local calculation.  The strict
coefficient is an explicit premise; the theorem makes no claim on a grazing
`OverlapAtPair`. -/
theorem overlapAtPair_closedWindowLocalContactIdentity_of_strict
    {M : RawIncidence} (layers : LayerData M) (tau : PositiveLayerWidth)
    (atom : M.Atom) (tMin : ℝ)
    (diameter_positive : 0 < epsilon)
    (overlap : OverlapAtPair epsilon gamma time first second omega)
    (coefficient_strict :
      collisionCoefficient (Boltzmann.velocity (gamma time first))
        (Boltzmann.velocity (gamma time second)) omega < 0)
    (first_phase_at_event :
      gamma time first = Kinetic.freeTransport (time : ℝ) z.1)
    (second_phase_at_event :
      gamma time second = Kinetic.freeTransport (time : ℝ) z.2)
    (hwindow : (time : ℝ) ∈
      definition75ClosedInductionTimeWindow layers tau atom tMin)
    (Q : ((PhasePoint d × PhasePoint d) × ℝ) → ℝ≥0∞) :
    ∫⁻ output in Prod.snd ⁻¹'
          definition75ClosedInductionTimeWindow layers tau atom tMin,
        Q output
        ∂definition73PhaseTimeRegularContactKernel d .O (epsilon, z) =
      Q (z, (time : ℝ)) := by
  let bridge := ofOverlapAtPair_of_strict diameter_positive overlap
    coefficient_strict first_phase_at_event second_phase_at_event
  simpa only [definition73SerialOutput] using
    closedWindowLocalContactIdentity layers tau atom tMin .O bridge hwindow Q

end Definition715PhysicalAffineContactBridge

end

end Boltzmann.Molecule
