module

public import Boltzmann.Molecule.Definition93OpposedCCJointPairSource
public import Boltzmann.Molecule.Definition73SerialOutputBoundaryChart
public import Boltzmann.Molecule.Definition93OrientedOriginalFixedPairVolume

/-!
# Literal original boundary readback after the serial output chart



Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 1, printed pages
79--80, (9.30)--(9.34). The complete original terminal decoder used in
the native boundary formula reads F.top0 as the supplied first anchor
and G.bottom0 as the supplied final position/velocity. Both original
signed clocks are read from that SAME reconstructed state.

The statement allows arbitrary normals and partner velocities: the
actual native perpendicular parameters are a direct specialization.
Only the two clocks must differ for the inverse boundary chart. No
contact, positivity, atom-kind, source-law or AE premise is used.

The fixed-tuple conclusion uses the existing scalar-one boundary chart
with atom arguments G,F and top slot zero, followed by product swap.
Neither the presentations nor the original fixed flags are changed.
These are pointwise coordinate identities, not a disintegration or a
claim about every prescribed physical fiber.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OpposedCCBoundaryReadback

open FixedTopContactSurface SlotZeroOutputJoint SerialOutputBoundaryChart
open OpposedCCJointPairSource IncomingOMixedRawReadback

noncomputable section

/-- The SAME complete original state has the two literal boundary phases
and both original signed clocks, for arbitrary proposed output partners. -/
theorem terminalPairDecoder_output_boundary_readbacks
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 0 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (epsilon timeF timeG : ℝ) (differentTimes : timeF ≠ timeG)
    (anchor : PhasePoint d) (yG : Velocity d) (xG : Position d)
    (omegaF omegaG : HardSphere.CollisionNormal d) (uF uG : Velocity d) :
    let yF := recoverFirstOutput timeF timeG anchor yG xG
    let jointF := outputJoint epsilon anchor timeF omegaF uF yF
    let jointG := outputJoint epsilon jointF.2.1.1 timeG omegaG uG yG
    let state := terminalPairDecoder data wellFormed F G different exhaustive
      presentations bond bondForm uniqueBond secondBond noEmpty schedule (jointF, jointG)
    state.1 ((presentations F).topEdgeAtSlot 0) = anchor ∧
      state.1 ((presentations G).bottomEdgeAtSlot 0) = (xG, yG) ∧
      state.2 F = timeF ∧ state.2 G = timeG := by
  let yF := recoverFirstOutput timeF timeG anchor yG xG
  let jointF := outputJoint epsilon anchor timeF omegaF uF yF
  let jointG := outputJoint epsilon jointF.2.1.1 timeG omegaG uG yG
  let state := terminalPairDecoder data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond secondBond noEmpty schedule (jointF, jointG)
  change state.1 ((presentations F).topEdgeAtSlot 0) = anchor ∧
    state.1 ((presentations G).bottomEdgeAtSlot 0) = (xG, yG) ∧
    state.2 F = timeF ∧ state.2 G = timeG
  have reads := terminalRawChart_two_contact_readbacks data wellFormed F G different
    exhaustive presentations 0 bond bondForm uniqueBond firstBond secondBond noEmpty schedule
    (anchor, (jointF.2.2.2, jointG.2.2.2)) jointF.2.1 jointG.2.1 timeF timeG
  change (presentations F).incomingPhasePair state.1 = jointF.2.1 ∧
    (presentations F).outgoingPhasePair state.1 = jointF.2.2 ∧
    state.2 F = timeF ∧
    (presentations G).incomingPhasePair state.1 = jointG.2.1 ∧
    (presentations G).outgoingPhasePair state.1 = jointG.2.2 ∧
    state.2 G = timeG at reads
  have firstPhase := congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1) reads.2.1
  change state.1 ((presentations F).topEdgeAtSlot 0) = anchor at firstPhase
  have secondPhase := congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1)
    reads.2.2.2.1
  change state.1 ((presentations G).bottomEdgeAtSlot 0) = jointG.2.1.1 at secondPhase
  have recovered : secondBottomPosition timeF timeG anchor yG yF = xG :=
    (outputBoundaryChart timeF timeG differentTimes anchor yG).apply_symm_apply xG
  have finalPhase : jointG.2.1.1 = (xG, yG) := by
    change (secondBottomPosition timeF timeG anchor yG yF, yG) = (xG, yG)
    exact Prod.ext recovered rfl
  exact ⟨firstPhase, secondPhase.trans finalPhase, reads.2.2.1, reads.2.2.2.2.2⟩

/-- With the literal fixed designation F.top0/G.bottom0, restriction of
the same original state is exactly the inverse existing boundary chart.
The chart is only reordered, not a change of the original fixed flags. -/
theorem terminalPairDecoder_restrictFixed_eq_boundary
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 0 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 0)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (epsilon timeF timeG : ℝ) (differentTimes : timeF ≠ timeG)
    (anchor : PhasePoint d) (yG : Velocity d) (xG : Position d)
    (omegaF omegaG : HardSphere.CollisionNormal d) (uF uG : Velocity d) :
    let reversedShape := fun edge => (fixed_shape edge).trans or_comm
    let chart := (OrientedOriginalFixedPairVolume.fixedPairChart
      data wellFormed G F presentations 0 reversedShape d).trans
        (MeasurableEquiv.prodComm :
          (PhasePoint d × PhasePoint d) ≃ᵐ (PhasePoint d × PhasePoint d))
    let yF := recoverFirstOutput timeF timeG anchor yG xG
    let jointF := outputJoint epsilon anchor timeF omegaF uF yF
    let jointG := outputJoint epsilon jointF.2.1.1 timeG omegaG uG yG
    let state := terminalPairDecoder data wellFormed F G different exhaustive
      presentations bond bondForm uniqueBond secondBond noEmpty schedule (jointF, jointG)
    chart (definition73RestrictFixedPhase d data.incidence state.1) = (anchor, (xG, yG)) ∧
      definition73RestrictFixedPhase d data.incidence state.1 = chart.symm (anchor, (xG, yG)) := by
  let reversedShape := fun edge => (fixed_shape edge).trans or_comm
  let chart := (OrientedOriginalFixedPairVolume.fixedPairChart
    data wellFormed G F presentations 0 reversedShape d).trans
      (MeasurableEquiv.prodComm :
        (PhasePoint d × PhasePoint d) ≃ᵐ (PhasePoint d × PhasePoint d))
  let yF := recoverFirstOutput timeF timeG anchor yG xG
  let jointF := outputJoint epsilon anchor timeF omegaF uF yF
  let jointG := outputJoint epsilon jointF.2.1.1 timeG omegaG uG yG
  let state := terminalPairDecoder data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond secondBond noEmpty schedule (jointF, jointG)
  change chart (definition73RestrictFixedPhase d data.incidence state.1) =
      (anchor, (xG, yG)) ∧
    definition73RestrictFixedPhase d data.incidence state.1 = chart.symm (anchor, (xG, yG))
  have reads := terminalPairDecoder_output_boundary_readbacks data wellFormed F G different
    exhaustive presentations bond bondForm uniqueBond firstBond secondBond noEmpty schedule
    epsilon timeF timeG differentTimes anchor yG xG omegaF omegaG uF uG
  have chartRead : chart (definition73RestrictFixedPhase d data.incidence state.1) =
      (anchor, (xG, yG)) := by
    change (state.1 ((presentations F).topEdgeAtSlot 0),
      state.1 ((presentations G).bottomEdgeAtSlot 0)) = (anchor, (xG, yG))
    exact Prod.ext reads.1 reads.2.1
  refine ⟨chartRead, ?_⟩
  calc
    definition73RestrictFixedPhase d data.incidence state.1 =
        chart.symm (chart (definition73RestrictFixedPhase d data.incidence state.1)) :=
      (chart.symm_apply_apply _).symm
    _ = chart.symm (anchor, (xG, yG)) := congrArg chart.symm chartRead

end

end Boltzmann.Molecule.OpposedCCBoundaryReadback
