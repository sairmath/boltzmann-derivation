module

public import Boltzmann.Molecule.Definition93OpposedCCJointPairSource
public import Boltzmann.Molecule.Definition93OpposedCCCrossBottomResidual
public import Boltzmann.Molecule.Definition93IncomingOMixedFixedPairVolume

/-!
# Literal original cross-bottom fixed phases and clocks



Locked arXiv:2408.07818v3, P9.3(2), Case 2, printed pages 80--81,
(9.35)--(9.37). The complete original decoder from the cross-bottom
source reads F.top0 as the actual recovered first anchor and G.bottom1
as the supplied second bottom phase. Both original signed clocks are
retained. The first bottom equals the actual second top-first phase by
the recovered-anchor shear, not by an alignment assumption.

With the literal fixed designation F.top0/G.bottom1, restriction of the
SAME original raw state is the inverse existing native fixed-pair chart.
No fixed flags are retagged; G.bottom1 is never identified with G.top1.
These are pointwise coordinate identities, requiring neither different
clocks, radius positivity, atom-kind hypotheses nor a source/AE/contact
premise. They do not assert a conditional law at a prescribed boundary.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OpposedCCCrossBottomFixedReadback

open FixedTopContactSurface SlotZeroOutputJoint OpposedCCCrossBottomResidual
open OpposedCCJointPairSource IncomingOMixedRawReadback HardSphere.ActualOutputNormal

noncomputable section

/-- The complete actual cross-bottom decoder retains both literal fixed
phases and both signed clocks, without any clock-separation premise. -/
theorem terminalPairDecoder_cross_bottom_readbacks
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
    (epsilon timeF timeG : ℝ) (z7 : PhasePoint d) (velocity v6 : Velocity d)
    (eta omega0 : HardSphere.CollisionNormal d) :
    let jointG := forwardJoint epsilon z7 timeG eta v6
    let shared := jointG.2.2.1
    let anchor : PhasePoint d := (shared.1 + timeF • (shared.2 - velocity), velocity)
    ∀ w : (Submodule.span ℝ {(outputNormal omega0 velocity shared.2 : Velocity d)})ᗮ,
      let jointF := outputJoint epsilon anchor timeF
        (outputNormal omega0 velocity shared.2) (shared.2 + (w : Velocity d)) shared.2
      let state := terminalPairDecoder data wellFormed F G different exhaustive
        presentations bond bondForm uniqueBond secondBond noEmpty schedule (jointF, jointG)
      state.1 ((presentations F).topEdgeAtSlot 0) = anchor ∧
        state.1 ((presentations G).bottomEdgeAtSlot 1) = z7 ∧
        state.2 F = timeF ∧ state.2 G = timeG := by
  let jointG := forwardJoint epsilon z7 timeG eta v6
  let shared := jointG.2.2.1
  let anchor : PhasePoint d := (shared.1 + timeF • (shared.2 - velocity), velocity)
  dsimp only
  intro w
  let jointF := outputJoint epsilon anchor timeF
    (outputNormal omega0 velocity shared.2) (shared.2 + (w : Velocity d)) shared.2
  let state := terminalPairDecoder data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond secondBond noEmpty schedule (jointF, jointG)
  change state.1 ((presentations F).topEdgeAtSlot 0) = anchor ∧
    state.1 ((presentations G).bottomEdgeAtSlot 1) = z7 ∧
    state.2 F = timeF ∧ state.2 G = timeG
  have sharing : jointF.2.1.1 = jointG.2.2.1 := by
    change (anchor.1 - timeF • (shared.2 - anchor.2), shared.2) = shared
    apply Prod.ext
    · exact add_sub_cancel_right _ _
    · rfl
  have sharedTop : (jointF.2.1.1, jointG.2.2.2) = jointG.2.2 :=
    Prod.ext sharing rfl
  have reads := terminalRawChart_two_contact_readbacks data wellFormed F G different
    exhaustive presentations 0 bond bondForm uniqueBond firstBond secondBond noEmpty schedule
    (anchor, (jointF.2.2.2, jointG.2.2.2)) jointF.2.1 jointG.2.1 timeF timeG
  simp only [definition73PhasePairAtSlot_zero] at reads
  rw [sharedTop] at reads
  change (presentations F).incomingPhasePair state.1 = jointF.2.1 ∧
    (presentations F).outgoingPhasePair state.1 = jointF.2.2 ∧
    state.2 F = timeF ∧
    (presentations G).incomingPhasePair state.1 = jointG.2.1 ∧
    (presentations G).outgoingPhasePair state.1 = jointG.2.2 ∧
    state.2 G = timeG at reads
  have firstPhase := congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1) reads.2.1
  change state.1 ((presentations F).topEdgeAtSlot 0) = anchor at firstPhase
  have secondPhase := congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2)
    reads.2.2.2.1
  change state.1 ((presentations G).bottomEdgeAtSlot 1) = z7 at secondPhase
  exact ⟨firstPhase, secondPhase, reads.2.2.1, reads.2.2.2.2.2⟩

/-- The literal original ALL-fixed restriction is precisely the inverse
F.top0/G.bottom1 chart at the recovered anchor and supplied second bottom. -/
theorem terminalPairDecoder_restrictFixed_eq_cross_bottom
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
        edge = (presentations G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (epsilon timeF timeG : ℝ) (z7 : PhasePoint d) (velocity v6 : Velocity d)
    (eta omega0 : HardSphere.CollisionNormal d) :
    let chart := IncomingOMixedFixedPairVolume.fixedPairChart
      data wellFormed F G presentations fixed_shape d
    let jointG := forwardJoint epsilon z7 timeG eta v6
    let shared := jointG.2.2.1
    let anchor : PhasePoint d := (shared.1 + timeF • (shared.2 - velocity), velocity)
    ∀ w : (Submodule.span ℝ {(outputNormal omega0 velocity shared.2 : Velocity d)})ᗮ,
      let jointF := outputJoint epsilon anchor timeF
        (outputNormal omega0 velocity shared.2) (shared.2 + (w : Velocity d)) shared.2
      let state := terminalPairDecoder data wellFormed F G different exhaustive
        presentations bond bondForm uniqueBond secondBond noEmpty schedule (jointF, jointG)
      chart (definition73RestrictFixedPhase d data.incidence state.1) = (anchor, z7) ∧
        definition73RestrictFixedPhase d data.incidence state.1 = chart.symm (anchor, z7) := by
  let chart := IncomingOMixedFixedPairVolume.fixedPairChart
    data wellFormed F G presentations fixed_shape d
  let jointG := forwardJoint epsilon z7 timeG eta v6
  let shared := jointG.2.2.1
  let anchor : PhasePoint d := (shared.1 + timeF • (shared.2 - velocity), velocity)
  dsimp only
  intro w
  let jointF := outputJoint epsilon anchor timeF
    (outputNormal omega0 velocity shared.2) (shared.2 + (w : Velocity d)) shared.2
  let state := terminalPairDecoder data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond secondBond noEmpty schedule (jointF, jointG)
  change chart (definition73RestrictFixedPhase d data.incidence state.1) = (anchor, z7) ∧
    definition73RestrictFixedPhase d data.incidence state.1 = chart.symm (anchor, z7)
  have reads := terminalPairDecoder_cross_bottom_readbacks data wellFormed F G different
    exhaustive presentations bond bondForm uniqueBond firstBond secondBond noEmpty schedule
    epsilon timeF timeG z7 velocity v6 eta omega0 w
  have chartRead : chart (definition73RestrictFixedPhase d data.incidence state.1) =
      (anchor, z7) := by
    change (state.1 ((presentations F).topEdgeAtSlot 0),
      state.1 ((presentations G).bottomEdgeAtSlot 1)) = (anchor, z7)
    exact Prod.ext reads.1 reads.2.1
  refine ⟨chartRead, ?_⟩
  calc
    definition73RestrictFixedPhase d data.incidence state.1 =
        chart.symm (chart (definition73RestrictFixedPhase d data.incidence state.1)) :=
      (chart.symm_apply_apply _).symm
    _ = chart.symm (anchor, z7) := congrArg chart.symm chartRead

end

end Boltzmann.Molecule.OpposedCCCrossBottomFixedReadback
