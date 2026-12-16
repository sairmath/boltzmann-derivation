module

public import Boltzmann.Molecule.NativeTerminalPositionJointInverse
public import Boltzmann.Molecule.OriginalNonserialCCActualSupport
public import Boltzmann.Molecule.OriginalNonserialCCRawHemispherePartition
public import Boltzmann.Molecule.NativeTwoPartnerFixedFrameSource
public import Boltzmann.Molecule.Cutting.Good
public import Boltzmann.HardSphere.NativeResidualRealPowerSmallness

/-!
# Original nonserial branch support lies in the actual joint inverse domain


Locked arXiv:2408.07818v3, Proposition 9.3(2), printed pages 81--82,
(9.42)--(9.45), with the original lower gaps in (9.23). For any positive
requested tolerance, the epsilon threshold is fixed before the molecule,
test, clocks, velocities, native sphere vectors and scalar fluxes. It uses
the existing actual exponent RawIncidence.upsilon d, not another chosen
exponent or an unrelated existential Jacobian threshold.

Nonzero membership of the SAME original raw-branch indicator supplies
both the original test support and its strict-positive/nonpositive raw
signs. Actual decoder readbacks then give the clock and two speed gaps,
and the selected reference normals give the two closed hemispheres.
The branch indicator is not replaced by overlapping closed branches.
Both scalar fluxes and signed clocks remain in the complete decoded state.

Only the original lower-gap portion of support is needed here. No raw
unit bound, measurability, upper speed, time window, scalar cutoff, source
law or physical conditional premise is added. The pointwise result holds
in every dimension, in particular the genuine native dimension-two case;
empty native-sphere parameter carriers need no exceptional convention.
This supplies a domain restriction, not a density or pushforward law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalNonserialCCJointDomainSupport

open HardSphere NativeEquatorHemispherePartition NativePositionResidualReadback
open NativeTerminalPositionMap NativeTerminalPositionJointInverse
open NativeTwoPartnerFixedFrameSource OpposedCCJointPairSource
open OriginalNonserialCCRawHemispherePartition
open scoped ENNReal

noncomputable section

private theorem paper_upsilon_lt_half (d : ℕ) :
    RawIncidence.upsilon d < (1 / 2 : ℝ) := by
  have powerLower : (3 : ℝ) ≤ (3 : ℝ) ^ (d + 1) := by
    have atLeastOne : (1 : ℝ) ≤ (3 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    nlinarith
  have third : RawIncidence.upsilon d ≤ (1 / 3 : ℝ) := by
    rw [RawIncidence.upsilon_eq]
    simpa only [one_div] using
      (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)
        (by norm_num : (0 : ℝ) < 3) powerLower)
  exact third.trans_lt (by norm_num)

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
/-- At any prescribed positive tolerance, one dimension-dependent positive
scale puts every nonzero actual original branch test in the literal joint
separated domain. The same test and both complete scalar-flux parameters
are retained; all transformed gaps and hemispheres are derived. -/
theorem exists_positive_scale_raw_branch_mem_separatedDomain
    (d : ℕ) (delta : ℝ) (hdelta : 0 < delta) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ epsilon0 ≤ 1 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilon0 →
      ∀ (data : MoleculeData) (wellFormed : data.WellFormed)
        (F G : data.incidence.Atom) (different : F ≠ G)
        (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
        (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
        (bond : data.incidence.Edge)
        (bondForm : data.incidence.edgeForm bond = .bond)
        (uniqueBond : ∀ edge : data.incidence.Edge,
          data.incidence.edgeForm edge = .bond → edge = bond)
        (_firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
        (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
        (_fixed_shape : ∀ edge : data.incidence.Edge,
          edge ∈ data.incidence.fixedEndEdges ↔
            edge = (presentations F).topEdgeAtSlot 0 ∨
            edge = (presentations G).bottomEdgeAtSlot 1)
        (noEmpty : ∀ edge : data.incidence.Edge,
          data.incidence.edgeForm edge ≠ .emptyEnd)
        (schedule : data.incidence.Definition73AtomLinearization)
        (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
        (_support : ∀ originalState, Q originalState ≠ 0 →
          epsilon ^ RawIncidence.upsilon d ≤ |originalState.2 F - originalState.2 G| ∧
          (∀ (atom : data.incidence.Atom) (edge edge' : data.incidence.Edge),
            edge ≠ edge' →
            (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge) →
            (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge') →
            epsilon ^ RawIncidence.upsilon d ≤
              ‖(originalState.1 edge).2 - (originalState.1 edge').2‖))
        (n0 : CollisionNormal d) (choice : Bool × Bool)
        (initial : PhasePoint d) (timeF timeG : ℝ) (shared terminalVelocity : Velocity d)
        (thetaF : Metric.sphere (0 : (Submodule.span ℝ
          {((if choice.1 then collisionNormalNeg n0 else n0 : CollisionNormal d) :
            Velocity d)})ᗮ) 1)
        (thetaG : Metric.sphere (0 : (Submodule.span ℝ
          {((if choice.2 then collisionNormalNeg n0 else n0 : CollisionNormal d) :
            Velocity d)})ᗮ) 1)
        (a b : ℝ),
        let refF := if choice.1 then collisionNormalNeg n0 else n0
        let refG := if choice.2 then collisionNormalNeg n0 else n0
        let p : Parameters refF refG :=
          (initial, (timeF, timeG), terminalVelocity, (thetaF, thetaG))
        let joints := fixedFrameJoints epsilon n0 refF refG
          (initial, (timeF, timeG), (shared - initial.2, terminalVelocity - shared),
            (thetaF, thetaG), (a, b))
        let state := terminalPairDecoder data wellFormed F G different exhaustive
          presentations bond bondForm uniqueBond secondBond noEmpty schedule joints
        (rawHemisphereBranch data F G presentations bond n0 choice).indicator Q state ≠ 0 →
          (p, shared) ∈ separatedDomain epsilon (epsilon ^ RawIncidence.upsilon d)
            delta refF refG := by
  classical
  obtain ⟨epsilon0, positive, atMostOne, coefficientBound⟩ :=
    HardSphere.NativeResidualRealPowerSmallness.exists_positive_threshold_clock_speed_coefficient_le
      (RawIncidence.upsilon d) (paper_upsilon_lt_half d) delta hdelta
  refine ⟨epsilon0, positive, atMostOne, ?_⟩
  intro epsilon he small data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond firstBond secondBond fixed_shape noEmpty schedule Q support
    n0 choice initial timeF timeG shared terminalVelocity thetaF thetaG a b
  let refF := if choice.1 then collisionNormalNeg n0 else n0
  let refG := if choice.2 then collisionNormalNeg n0 else n0
  let p : Parameters refF refG :=
    (initial, (timeF, timeG), terminalVelocity, (thetaF, thetaG))
  let joints := fixedFrameJoints epsilon n0 refF refG
    (initial, (timeF, timeG), (shared - initial.2, terminalVelocity - shared),
      (thetaF, thetaG), (a, b))
  let state := terminalPairDecoder data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond secondBond noEmpty schedule joints
  let branch := rawHemisphereBranch data F G presentations bond n0 choice
  let gamma := epsilon ^ RawIncidence.upsilon d
  let omegaF := frameNormal n0 refF (shared - initial.2) thetaF
  let omegaG := frameNormal n0 refG (terminalVelocity - shared) thetaG
  change branch.indicator Q state ≠ 0 →
    (p, shared) ∈ separatedDomain epsilon gamma delta refF refG
  intro nonzero
  have member : state ∈ branch := by
    by_contra outside
    exact nonzero (Set.indicator_of_notMem outside Q)
  have nonzeroQ : Q state ≠ 0 := by
    simpa only [Set.indicator_of_mem member] using nonzero
  have actualSupport :=
    OriginalNonserialCCActualSupport.original_support_implies_clock_and_partner_velocity_gaps
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule he (RawIncidence.upsilon d) Q support
      initial timeF timeG omegaF omegaG a b (shared - initial.2)
      (terminalVelocity - shared) nonzeroQ
  have actualBoundary := two_outputJoint_partner_boundary_readback n0 refF refG
    epsilon timeF timeG initial shared terminalVelocity thetaF thetaG a b
  have firstVelocity : joints.1.2.1.2.2 = shared := actualBoundary.1
  have lastVelocity : joints.2.2.1.2.2 = terminalVelocity :=
    congrArg (fun phase : PhasePoint d => phase.2) actualBoundary.2
  have firstGap : gamma ≤ ‖joints.1.2.1.2.2 - initial.2‖ := actualSupport.2.1
  have lastGap : gamma ≤ ‖joints.2.2.1.2.2 - joints.1.2.1.2.2‖ := actualSupport.2.2.1
  rw [firstVelocity] at firstGap
  rw [firstVelocity, lastVelocity] at lastGap
  have coefficient : |epsilon / (timeG - timeF)| * (16 / gamma + 16 / gamma) ≤ delta :=
    coefficientBound epsilon he small (timeG - timeF) gamma gamma
      actualSupport.1 le_rfl le_rfl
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
  change timeG - timeF ≠ 0 ∧
    |epsilon / (timeG - timeF)| * (16 / gamma + 16 / gamma) ≤ delta ∧
    gamma ≤ ‖shared - initial.2‖ ∧ gamma ≤ ‖terminalVelocity - shared‖ ∧
    inner ℝ (refF : Velocity d) (shared - initial.2) ≤ 0 ∧
    inner ℝ (refG : Velocity d) (terminalVelocity - shared) ≤ 0
  exact ⟨actualSupport.2.2.2.1, coefficient, firstGap, lastGap,
    chosen_reference_nonpos n0 choice.1 (shared - initial.2) signs.1,
    chosen_reference_nonpos n0 choice.2 (terminalVelocity - shared) signs.2⟩

end

end Boltzmann.Molecule.OriginalNonserialCCJointDomainSupport
