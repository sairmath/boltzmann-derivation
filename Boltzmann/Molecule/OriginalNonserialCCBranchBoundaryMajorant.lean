module

public import Boltzmann.Molecule.OriginalNonserialCCActualSupport
public import Boltzmann.Molecule.OriginalNonserialCCRawHemispherePartition
public import Boltzmann.Molecule.OriginalNonserialCCBoundaryTestReadback

/-!
# The SAME original branch test on the closed native velocity branch


Locked arXiv:2408.07818v3, Proposition 9.3(2), printed pages 78--82,
(9.23) and Case 3, (9.43)--(9.45). The original fixed labels remain
F.top0 and G.bottom1, and the bond is F.bottom1 = G.top0. The two raw
sign choices select the actual fixed references n0 or -n0. The false
choice owns the zero inner product; the true choice remains strictly
positive in the original raw partition and is only enlarged to the
closed opposite hemisphere for the inequality.

At the SAME full decoded state, original nonzero-Q support supplies both
relative-velocity separations and the signed clock separation. The actual
boundary reader then bounds the original raw Q times an arbitrary
nonnegative boundary test by its terminal-position test on precisely the
closed shared-velocity branch used by the native weighted pullback bound.
Zero Q and infinite boundary tests are included pointwise. Neither test
needs measurability or finiteness here.

The clock gap is a conclusion conditional on the SAME nonzero raw test,
not an added transformed-support premise. The original time windows,
scalar-flux cutoffs and subsequent source integration remain separate.
No source law, physical fixed-fiber identity or AE restriction is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalNonserialCCBranchBoundaryMajorant

open Set HardSphere NativeEquatorHemispherePartition
open NativePositionResidualReadback NativeTerminalPositionMap
open NativeTwoPartnerFixedFrameSource OpposedCCJointPairSource
open OriginalNonserialCCRawHemispherePartition
open scoped ENNReal

noncomputable section

private theorem chosen_reference_nonpos {d : ℕ} (n0 : CollisionNormal d)
    (choice : Bool) (velocity : Velocity d)
    (sign : if choice then 0 < inner ℝ (n0 : Velocity d) velocity
      else inner ℝ (n0 : Velocity d) velocity ≤ 0) :
    inner ℝ ((if choice then collisionNormalNeg n0 else n0 : CollisionNormal d) :
      Velocity d) velocity ≤ 0 := by
  cases choice
  · exact sign
  · exact inner_negReference_nonpos_of_not_nonpos n0 velocity (not_le_of_gt sign)

set_option maxHeartbeats 800000 in
/-- The actual raw sign branch is dominated by the literal closed native
shared-velocity branch, and the original nonzero test also forces the
clock gap. All complete-joint parameters and the original boundary test
are retained; neither a transformed support nor a gap is assumed. -/
theorem decoded_branch_boundary_test_le_closed_branch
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
    {epsilon : ℝ} (he : 0 < epsilon) (upsilon : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (bound : ∀ originalState, Q originalState ≤ 1)
    (support : ∀ originalState, Q originalState ≠ 0 →
      epsilon ^ upsilon ≤ |originalState.2 F - originalState.2 G| ∧
      (∀ (atom : data.incidence.Atom) (edge edge' : data.incidence.Edge),
        edge ≠ edge' →
        (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge) →
        (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge') →
        epsilon ^ upsilon ≤
          ‖(originalState.1 edge).2 - (originalState.1 edge').2‖))
    (H : Definition73FixedPhaseConfiguration d data.incidence → ℝ≥0∞)
    (n0 : CollisionNormal d) (choice : Bool × Bool)
    (initial : PhasePoint d) (timeF timeG : ℝ) (shared terminalVelocity : Velocity d)
    (thetaF : Metric.sphere (0 : (Submodule.span ℝ
      {((if choice.1 then collisionNormalNeg n0 else n0 : CollisionNormal d) :
        Velocity d)})ᗮ) 1)
    (thetaG : Metric.sphere (0 : (Submodule.span ℝ
      {((if choice.2 then collisionNormalNeg n0 else n0 : CollisionNormal d) :
        Velocity d)})ᗮ) 1)
    (a b : ℝ) :
    let refF := if choice.1 then collisionNormalNeg n0 else n0
    let refG := if choice.2 then collisionNormalNeg n0 else n0
    let chart := IncomingOMixedFixedPairVolume.fixedPairChart
      data wellFormed F G presentations fixed_shape d
    let joints := fixedFrameJoints epsilon n0 refF refG
      (initial, (timeF, timeG), (shared - initial.2, terminalVelocity - shared),
        (thetaF, thetaG), (a, b))
    let state := terminalPairDecoder data wellFormed F G different exhaustive
      presentations bond bondForm uniqueBond secondBond noEmpty schedule joints
    let s := {v : Velocity d |
      epsilon ^ upsilon ≤ ‖v - initial.2‖ ∧
      epsilon ^ upsilon ≤ ‖terminalVelocity - v‖ ∧
      inner ℝ (refF : Velocity d) (v - initial.2) ≤ 0 ∧
      inner ℝ (refG : Velocity d) (terminalVelocity - v) ≤ 0}
    (Q state ≠ 0 → epsilon ^ upsilon ≤ |timeG - timeF|) ∧
      (rawHemisphereBranch data F G presentations bond n0 choice).indicator
        (fun raw => Q raw * H (definition73RestrictFixedPhase d data.incidence raw.1))
        state ≤
      s.indicator (fun v => H (chart.symm (initial,
        (terminalPositionMap n0 refF refG epsilon timeF timeG initial terminalVelocity
          ((thetaF : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) : Velocity d)
          ((thetaG : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) : Velocity d) v,
          terminalVelocity)))) shared := by
  classical
  let refF := if choice.1 then collisionNormalNeg n0 else n0
  let refG := if choice.2 then collisionNormalNeg n0 else n0
  let chart := IncomingOMixedFixedPairVolume.fixedPairChart
    data wellFormed F G presentations fixed_shape d
  let joints := fixedFrameJoints epsilon n0 refF refG
    (initial, (timeF, timeG), (shared - initial.2, terminalVelocity - shared),
      (thetaF, thetaG), (a, b))
  let state := terminalPairDecoder data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond secondBond noEmpty schedule joints
  let gamma := epsilon ^ upsilon
  let s := {v : Velocity d | gamma ≤ ‖v - initial.2‖ ∧
    gamma ≤ ‖terminalVelocity - v‖ ∧
    inner ℝ (refF : Velocity d) (v - initial.2) ≤ 0 ∧
    inner ℝ (refG : Velocity d) (terminalVelocity - v) ≤ 0}
  let positionTest := fun v : Velocity d => H (chart.symm (initial,
    (terminalPositionMap n0 refF refG epsilon timeF timeG initial terminalVelocity
      ((thetaF : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) : Velocity d)
      ((thetaG : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) : Velocity d) v,
      terminalVelocity)))
  let rawTest := fun raw : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
    Q raw * H (definition73RestrictFixedPhase d data.incidence raw.1)
  let branch := rawHemisphereBranch data F G presentations bond n0 choice
  let omegaF := frameNormal n0 refF (shared - initial.2) thetaF
  let omegaG := frameNormal n0 refG (terminalVelocity - shared) thetaG
  change (Q state ≠ 0 → gamma ≤ |timeG - timeF|) ∧
    branch.indicator rawTest state ≤ s.indicator positionTest shared
  have actualBoundary := two_outputJoint_partner_boundary_readback n0 refF refG
    epsilon timeF timeG initial shared terminalVelocity thetaF thetaG a b
  have firstVelocity : joints.1.2.1.2.2 = shared := actualBoundary.1
  have lastVelocity : joints.2.2.1.2.2 = terminalVelocity :=
    congrArg (fun phase : PhasePoint d => phase.2) actualBoundary.2
  have supported (nonzero : Q state ≠ 0) :
      gamma ≤ |timeG - timeF| ∧ gamma ≤ ‖shared - initial.2‖ ∧
        gamma ≤ ‖terminalVelocity - shared‖ := by
    have actual :=
      OriginalNonserialCCActualSupport.original_support_implies_clock_and_partner_velocity_gaps
        data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
        firstBond secondBond fixed_shape noEmpty schedule he upsilon Q support
        initial timeF timeG omegaF omegaG a b (shared - initial.2)
        (terminalVelocity - shared)
    have actualSupport := actual nonzero
    have firstGap : gamma ≤ ‖joints.1.2.1.2.2 - initial.2‖ := actualSupport.2.1
    have lastGap : gamma ≤ ‖joints.2.2.1.2.2 - joints.1.2.1.2.2‖ :=
      actualSupport.2.2.1
    rw [firstVelocity] at firstGap
    rw [firstVelocity, lastVelocity] at lastGap
    exact ⟨actualSupport.1, firstGap, lastGap⟩
  refine ⟨fun nonzero => (supported nonzero).1, ?_⟩
  by_cases member : state ∈ branch
  · rw [Set.indicator_of_mem member]
    by_cases zero : Q state = 0
    · simp only [rawTest, zero, zero_mul]
      exact bot_le
    · have separation := supported zero
      have rawReads := raw_relative_velocities_two_partner_readback
        data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
        firstBond secondBond noEmpty schedule epsilon initial timeF timeG
        omegaF omegaG a b (shared - initial.2) (terminalVelocity - shared)
      have firstRaw : (state.1 bond).2 -
          (state.1 ((presentations F).topEdgeAtSlot 0)).2 = shared - initial.2 := rawReads.1
      have lastRaw : (state.1 ((presentations G).bottomEdgeAtSlot 1)).2 -
          (state.1 bond).2 = terminalVelocity - shared := rawReads.2.1
      have signs :
          (if choice.1 then 0 < inner ℝ (n0 : Velocity d) (shared - initial.2)
            else inner ℝ (n0 : Velocity d) (shared - initial.2) ≤ 0) ∧
          (if choice.2 then 0 < inner ℝ (n0 : Velocity d) (terminalVelocity - shared)
            else inner ℝ (n0 : Velocity d) (terminalVelocity - shared) ≤ 0) := by
        simpa only [branch, rawHemisphereBranch, Set.mem_ofPred_eq, firstRaw, lastRaw]
          using member
      have closedMember : shared ∈ s :=
        ⟨separation.2.1, separation.2.2,
          chosen_reference_nonpos n0 choice.1 (shared - initial.2) signs.1,
          chosen_reference_nonpos n0 choice.2 (terminalVelocity - shared) signs.2⟩
      rw [Set.indicator_of_mem closedMember]
      exact OriginalNonserialCCBoundaryTestReadback.decoded_boundary_test_le_terminal_position_test
        data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
        firstBond secondBond fixed_shape noEmpty schedule epsilon Q bound H n0 refF refG
        initial timeF timeG shared terminalVelocity thetaF thetaG a b
  · rw [Set.indicator_of_notMem member]
    exact bot_le

end

end Boltzmann.Molecule.OriginalNonserialCCBranchBoundaryMajorant
