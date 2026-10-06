module

public import Boltzmann.Molecule.Definition93OpposedCCJointPairSource
public import Boltzmann.Molecule.Definition93IncomingOMixedFixedPairVolume
public import Boltzmann.Molecule.NativeTerminalPositionMap
public import Boltzmann.Molecule.NativeTwoPartnerFixedFrameSource

/-!
# The original raw boundary test in actual terminal-position coordinates


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3, printed
pages 78--82, (9.23), (9.42)--(9.45), and Definition 7.3, printed64--65.
The complete original raw test is not a function of terminal position
alone. Its actual unit bound implies domination of its boundary pairing
by the genuine terminal-position boundary test.
The original fixed reader is derived at the SAME decoded state using
actual output joints, with the second anchor first.bottomSecond.

The real original clocks, both native sphere vectors, both scalar fluxes,
and both relative velocities remain inside the raw decoder. Only the
boundary coordinate loses its scalar-flux dependence, by the proved
actual readback. This reader identity holds before any support restriction,
also for zero raw tests and infinite boundary tests. No source identity,
support, positive epsilon, hemisphere, supplied readback or integrability
premise is assumed. Support remains necessary for the later integral gain.
This pointwise majorant is not a whole-source or physical-fiber assertion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalNonserialCCBoundaryTestReadback

open HardSphere FixedTopContactSurface SlotZeroOutputJoint OpposedCCJointPairSource
open NativeTwoPartnerFixedFrameSource NativeTerminalPositionMap
open IncomingOMixedRawReadback
open scoped ENNReal

noncomputable section

/-- The SAME original bounded raw test, paired with any nonnegative
boundary test, is dominated by the actual terminal-position test.
Neither test is required to be measurable or finite. -/
theorem decoded_boundary_test_le_terminal_position_test
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (epsilon : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (bound : ∀ originalState, Q originalState ≤ 1)
    (H : Definition73FixedPhaseConfiguration d data.incidence → ℝ≥0∞)
    (n0 refF refG : CollisionNormal d) (initial : PhasePoint d)
    (timeF timeG : ℝ) (shared terminalVelocity : Velocity d)
    (thetaF : Metric.sphere (0 : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) 1)
    (thetaG : Metric.sphere (0 : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) 1)
    (a b : ℝ) :
    let chart := IncomingOMixedFixedPairVolume.fixedPairChart
      data wellFormed F G presentations fixed_shape d
    let joints := fixedFrameJoints epsilon n0 refF refG
      (initial, (timeF, timeG), (shared - initial.2, terminalVelocity - shared),
        (thetaF, thetaG), (a, b))
    let state := terminalPairDecoder data wellFormed F G different exhaustive
      presentations bond bondForm uniqueBond secondBond noEmpty schedule joints
    Q state * H (definition73RestrictFixedPhase d data.incidence state.1) ≤
      H (chart.symm (initial,
        (terminalPositionMap n0 refF refG epsilon timeF timeG initial terminalVelocity
          ((thetaF : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) : Velocity d)
          ((thetaG : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) : Velocity d) shared,
          terminalVelocity))) := by
  let chart := IncomingOMixedFixedPairVolume.fixedPairChart
    data wellFormed F G presentations fixed_shape d
  let joints := fixedFrameJoints epsilon n0 refF refG
    (initial, (timeF, timeG), (shared - initial.2, terminalVelocity - shared),
      (thetaF, thetaG), (a, b))
  let state := terminalPairDecoder data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond secondBond noEmpty schedule joints
  let terminal :=
    (terminalPositionMap n0 refF refG epsilon timeF timeG initial terminalVelocity
      ((thetaF : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) : Velocity d)
      ((thetaG : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) : Velocity d) shared,
      terminalVelocity)
  change Q state * H (definition73RestrictFixedPhase d data.incidence state.1) ≤
    H (chart.symm (initial, terminal))
  have reads := terminalRawChart_two_contact_readbacks data wellFormed F G different
    exhaustive presentations 1 bond bondForm uniqueBond firstBond secondBond noEmpty schedule
    (initial, (joints.1.2.2.2, joints.2.2.2.2))
    joints.1.2.1 joints.2.2.1 timeF timeG
  simp only [definition73PhasePairAtSlot_one] at reads
  change (presentations F).incomingPhasePair state.1 = joints.1.2.1 ∧
    (presentations F).outgoingPhasePair state.1 = joints.1.2.2 ∧
    state.2 F = timeF ∧
    (presentations G).incomingPhasePair state.1 = joints.2.2.1 ∧
    (presentations G).outgoingPhasePair state.1 = joints.2.2.2 ∧
    state.2 G = timeG at reads
  have firstPhase := congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1)
    reads.2.1
  change state.1 ((presentations F).topEdgeAtSlot 0) = initial at firstPhase
  have lastPhase := congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2)
    reads.2.2.2.1
  change state.1 ((presentations G).bottomEdgeAtSlot 1) = joints.2.2.1.2 at lastPhase
  have fixedRead : definition73RestrictFixedPhase d data.incidence state.1 =
      chart.symm (initial, joints.2.2.1.2) := by
    apply chart.injective
    calc
      chart (definition73RestrictFixedPhase d data.incidence state.1) =
          (state.1 ((presentations F).topEdgeAtSlot 0),
            state.1 ((presentations G).bottomEdgeAtSlot 1)) :=
        IncomingOMixedFixedPairVolume.fixedPairChart_restrict
          data wellFormed F G presentations fixed_shape d state.1
      _ = (initial, joints.2.2.1.2) := Prod.ext firstPhase lastPhase
      _ = chart (chart.symm (initial, joints.2.2.1.2)) :=
        (chart.apply_symm_apply _).symm
  have actualTerminal : joints.2.2.1.2 = terminal :=
    (two_outputJoint_partner_boundary_readback n0 refF refG epsilon timeF timeG
      initial shared terminalVelocity thetaF thetaG a b).2
  rw [fixedRead, actualTerminal]
  calc
    Q state * H (chart.symm (initial, terminal)) ≤
        1 * H (chart.symm (initial, terminal)) :=
      mul_le_mul_left (bound state) _
    _ = H (chart.symm (initial, terminal)) := one_mul _

end

end Boltzmann.Molecule.OriginalNonserialCCBoundaryTestReadback
